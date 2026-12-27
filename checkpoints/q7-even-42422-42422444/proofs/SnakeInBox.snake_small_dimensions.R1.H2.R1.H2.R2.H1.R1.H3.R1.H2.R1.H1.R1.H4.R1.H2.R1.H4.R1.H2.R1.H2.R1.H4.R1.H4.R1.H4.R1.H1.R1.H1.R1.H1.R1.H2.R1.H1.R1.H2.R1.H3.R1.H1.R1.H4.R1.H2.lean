import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s23548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1138794) (lf 57349) (lf 57349)) (node (lf 10846892702916925472774) (lf 1117009263874359380) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12396644407632502259728) (lf 1044919782925189146) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195139)) (node (node (lf 7379382255801213173892) (lf 123151745187880) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 1103496268921569316) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867210) (lf 12348751942) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506491)) (node (node (lf 1543675923) (lf 11543593004) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 738665110377365512) (lf 105015911211163) (lf 105015911211163)) (lf 13134604257418583777316) (lf 3473785)) (node (node (lf 1810573) (lf 109964048269376) (lf 1810573) (lf 1810573)) (node (lf 12027736546106405347334) (lf 792710504929165324) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 958563) (lf 1116994971229945914))) (node (node (node (lf 1335429) (lf 8412490000317058220056) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 9150612004428334268512) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698586323) (lf 101166076330020) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 81000834017446539126980612) (lf 14227767336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 1103496269726875696) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101305045) (lf 127550328864838) (lf 15101305045) (lf 15101305045)) (lf 3293511)) (node (node (lf 10268876947) (lf 954875276826345524) (lf 10268876947) (lf 10268876947)) (node (lf 12819325103) (lf 828759097586614280) (lf 12819325103) (lf 12819325103)) (lf 131407277777063) (lf 900803497686532120)) (node (node (lf 12819095703) (lf 8265096218100487585864) (lf 12819095703) (lf 12819095703)) (node (lf 128107132035209) (lf 8559982885914686996500) (lf 128107132035209) (lf 128107132035209)) (lf 1859795) (lf 981896878281670732))) (node (node (node (lf 1409392645) (lf 109961363914776) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654346) (lf 1103478674856214536) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832803989) (lf 101166210547750) (lf 14832803989) (lf 14832803989)) (lf 3293463)) (node (node (lf 1187975) (lf 1026915279751774252) (lf 1187975) (lf 1187975)) (node (lf 1532083) (lf 1103509465611436106) (lf 1532083) (lf 1532083)) (lf 1827035) (lf 3391835)) (node (node (lf 1302679) (lf 1035951066443415604) (lf 1302679) (lf 1302679)) (node (lf 1153027620231119024) (lf 1044909887320539144) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136904835916005) (lf 327691)) (node (node (lf 1335331) (lf 8265096220299510841420) (lf 1335331) (lf 1335331)) (node (lf 14027432139) (lf 999880487445659668) (lf 14027432139) (lf 14027432139)) (lf 1693419988264583256) (lf 14228185172))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 1103472078591655956) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769369) (lf 1044928579018211370) (lf 66526963769369) (lf 66526963769369)) (lf 3457321)) (node (node (lf 3288473613) (lf 8265096202707324796972) (lf 3288473613) (lf 3288473613)) (node (lf 12013854871) (lf 666607517547266056) (lf 12013854871) (lf 12013854871)) (lf 1153045214564942032) (lf 3506533)) (node (node (lf 828746454143238280) (lf 8265096210403906191418) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15369674953) (lf 666609716570521612) (lf 15369674953) (lf 15369674953)) (lf 7315742821) (lf 425995)) (node (node (lf 29139809902627) (lf 1117004865827848268) (lf 29139809902627) (lf 29139809902627)) (node (lf 6375989323) (lf 8560199059796312801302) (lf 6375989323) (lf 6375989323)) (lf 2007277) (lf 1035951068926492768)))) (node (node (node (node (lf 548869) (lf 16644137080) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 123159932829786) (lf 11745419427) (lf 11745419427)) (node (lf 114912724066449) (lf 7674593222366639472676) (lf 114912724066449) (lf 114912724066449)) (lf 3350935)) (node (node (lf 1138699) (lf 1026922976333217832) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1103478676869480486) (lf 11879702695) (lf 11879702695)) (node (lf 999919527894007962) (lf 114361558040656) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309887)) (node (node (lf 10403094675) (lf 981886979388424244) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 8191093033839028895752) (lf 102816283967642) (lf 102816283967642)) (lf 15906709733) (lf 3219847)) (node (node (lf 4228112411) (lf 119859653066816) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 1044936278015803404) (lf 57729796874311) (lf 57729796874311)) (lf 974931) (lf 12886007872))) (node (node (node (lf 1597575) (lf 954846689523826712) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331913224) (lf 136354475212896) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1728707) (lf 936838888352776228) (lf 1728707) (lf 1728707)) (lf 3244303)) (node (node (lf 11610988677) (lf 1026943867054456872) (lf 11610988677) (lf 11610988677)) (node (lf 91880723694654925561987088) (lf 1103512762401538096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1810645) (lf 1044949469739286608) (lf 1810645) (lf 1810645)) (lf 3178833)) (node (node (lf 117108257235077) (lf 13690830900) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581121) (lf 792708307113869320) (lf 1581121) (lf 1581121)) (lf 130857454854310) (lf 1026904287253135384)) (node (node (lf 1581215) (lf 119860189937736) (lf 1581215) (lf 1581215)) (node (lf 58829979639883) (lf 6494001592850987663380) (lf 58829979639883) (lf 58829979639883)) (lf 991349) (lf 112159515033676))) (node (node (node (lf 10000343173) (lf 8265096191712208519192) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1103492968507588616) (lf 26941055131685) (lf 26941055131685)) (node (lf 14899888278) (lf 936839987327451174) (lf 14899888278) (lf 14899888278)) (lf 3195163)) (node (node (lf 1302667) (lf 8412553061706957799468) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 134705744511064) (lf 12550824083) (lf 12550824083)) (lf 1843297) (lf 3277151)) (node (node (lf 48929945346057) (lf 125351439925300) (lf 48929945346057) (lf 48929945346057)) (node (lf 1728707) (lf 8781695088973470040072) (lf 1728707) (lf 1728707)) (lf 1117020816129425608) (lf 1008900883859898412)) (node (node (lf 2886000675) (lf 8265123241897275113548) (lf 2886000675) (lf 2886000675)) (node (lf 14832771277) (lf 738672806958759958) (lf 14832771277) (lf 14832771277)) (lf 140754200461496) (lf 1117009265149542484))) (node (node (node (lf 1368199) (lf 9150611964845915668504) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 1103509461987557396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1794139) (lf 101166881636400) (lf 1794139) (lf 1794139)) (lf 3457325)) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (node (lf 101167016493206) (lf 6493929528659879837704) (lf 101167016493206) (lf 101167016493206)) (lf 7181492323) (lf 3441003)) (node (node (lf 12550660251) (lf 8265123232001670463546) (lf 12550660251) (lf 12550660251)) (node (lf 14295867525) (lf 675616914617319436) (lf 14295867525) (lf 14295867525)) (lf 7315693613) (lf 918836583665713163)) (node (node (lf 55528894308389) (lf 981901274113589332) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448523) (lf 1044917583902081046) (lf 14027448523) (lf 14027448523)) (lf 17248805055) (lf 1117015861950873696)))) (node (node (node (node (lf 548875) (lf 1026904284635398168) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 125358956118106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8265082710607389065360) (lf 765702102512386084) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3178761)) (node (node (lf 614411) (lf 12885426216) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 134701315047462) (lf 12819226795) (lf 12819226795)) (node (lf 6241869901) (lf 1044939574134489150) (lf 6241869901) (lf 6241869901)) (lf 3440961)) (node (node (lf 12013723795) (lf 1026926274868150324) (lf 12013723795) (lf 12013723795)) (node (lf 1432179870104141854) (lf 828753600028393480) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 9003074085041039229092) (lf 3441021)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 999876089399001100) (lf 57729259986953) (lf 57729259986953)) (lf 1007667) (lf 1008916277022687304))) (node (node (node (lf 1335443) (lf 7822257240352062128152) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 15435907174) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 792724798580326438) (lf 1744981) (lf 1744981)) (lf 3178773)) (node (node (lf 253969) (lf 15301640232) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 1103509464806129726) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101321435) (lf 3391829)) (node (node (lf 10256524826167014998022) (lf 1035944469373550644) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691389105) (lf 936849886690279432) (lf 106115691389105) (lf 106115691389105)) (lf 57731273498697) (lf 94567328481320)) (node (node (lf 1581209) (lf 9150593976835685220424) (lf 1581209) (lf 1581209)) (node (lf 8043708269824413548682) (lf 792714904183635988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2040053) (lf 1117004866834595916))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 1103509461182251016) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287332425) (lf 1044926379995103270) (lf 53332287332425) (lf 53332287332425)) (lf 3309861)) (node (node (lf 1433735) (lf 7822320301741961707564) (lf 1433735) (lf 1433735)) (node (lf 1387172460461588500) (lf 6124949611188743929864) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1585320401457315920) (lf 3440993)) (node (node (lf 10268893333) (lf 868404) (lf 10268893333) (lf 10268893333)) (node (lf 14295834819) (lf 6124985642184786214924) (lf 14295834819) (lf 14295834819)) (lf 136355080077512) (lf 1116987274916986924)) (node (node (lf 15235063971) (lf 9150566957436944203852) (lf 15235063971) (lf 15235063971)) (node (lf 15906480269) (lf 747680007421476886) (lf 15906480269) (lf 15906480269)) (lf 1007707) (lf 119856096428122))) (node (node (node (lf 79790579942186610048679940) (lf 136349643374616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 1103475377529241626) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961290) (lf 1044931877553094704) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375413)) (node (node (lf 14026940557) (lf 9150566939844758159404) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 6051225685288554807304) (lf 16711688377) (lf 16711688377)) (lf 15504007363) (lf 3285391)) (node (node (lf 8043618172539877081226) (lf 123157785346106) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 954875284611940484) (lf 738667310608580620) (lf 954875284611940484) (lf 954875284611940484)) (lf 15906480301) (lf 981886979388424203)) (node (node (lf 125905692565637) (lf 8486511196778003169364) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 7453232287984164061210) (lf 16040714443) (lf 16040714443)) (lf 17181687998) (lf 15301959780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379472332187444281368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 136354072559706) (lf 26940786663433) (lf 26940786663433)) (node (lf 1008921229187940496) (lf 7453277329477995986980) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3326217)) (node (node (lf 1663115) (lf 1008918473160097832) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 134702523875376) (lf 16040583343) (lf 16040583343)) (node (lf 15101305051) (lf 114355115524166) (lf 15101305051) (lf 15101305051)) (lf 3162439)) (node (node (lf 1220629) (lf 1008916274136809524) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 8191102041038283653128) (lf 12953575599) (lf 12953575599)) (lf 57731273252903) (lf 3383707)) (node (node (lf 1826975) (lf 7822338331533634011208) (lf 1826975) (lf 1826975)) (node (lf 57730333745161) (lf 6051207677487115059220) (lf 57730333745161) (lf 57730333745161)) (lf 111830139851395718072385586) (lf 13422911560))) (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 1103458883646619656) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308436063486623764) (lf 855785095410728998) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162391)) (node (node (lf 647179) (lf 16643981352) (lf 647179) (lf 647179)) (node (lf 105564995960976) (lf 134705744511046) (lf 105564995960976) (lf 105564995960976)) (lf 1843423) (lf 3539285)) (node (node (lf 1252017190627065862) (lf 1008926169741606964) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953526449) (lf 855758701897170952) (lf 12953526449) (lf 12953526449)) (lf 66527500738633) (lf 125351036780555)) (node (node (lf 1843393) (lf 126457259802696) (lf 1843393) (lf 1843393)) (node (lf 981897982089117834) (lf 999880487445512212) (lf 981897982089117834) (lf 981897982089117834)) (lf 2039929) (lf 1008922873824018516))) (node (node (node (lf 1351813) (lf 119856968712216) (lf 1351813) (lf 1351813)) (node (lf 130304007577771) (lf 1103478675124649996) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972287513) (lf 8560081977201117233194) (lf 48933972287513) (lf 48933972287513)) (lf 3260711)) (node (node (lf 1695919) (lf 8043699245025388494892) (lf 1695919) (lf 1695919)) (node (lf 12819308711) (lf 6124985639985762959368) (lf 12819308711) (lf 12819308711)) (lf 15101321425) (lf 3375461)) (node (node (lf 101715094462601) (lf 8043699252721969889338) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369674947) (lf 7010429357724455305228) (lf 15369674947) (lf 15369674947)) (lf 109412288176133265261609002) (lf 123154362794036)) (node (node (lf 12013887651) (lf 9150593979034708475980) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 1044936278686892054) (lf 5436465223) (lf 5436465223)) (lf 1711434936395595868) (lf 1117012563415990362))) (node (node (node (lf 79791760605869320014209030) (lf 94565113888808) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449485359) (lf 134702523777060) (lf 7449485359) (lf 7449485359)) (node (lf 104576584825607806998102042) (lf 8781695110963702595632) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3506485)) (node (node (lf 1450129) (lf 123156845821996) (lf 1450129) (lf 1450129)) (node (lf 32439015923739) (lf 693629115311538184) (lf 32439015923739) (lf 32439015923739)) (lf 13134604257418583777378) (lf 3252619)) (node (node (lf 10403094669) (lf 126456320278586) (lf 10403094669) (lf 10403094669)) (node (lf 1026937276964864132) (lf 828755799320117260) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 1648378493358686254) (lf 102263910383674)) (node (node (lf 125355399856260) (lf 125358553464916) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388905489) (lf 101165405241370) (lf 44535388905489) (lf 44535388905489)) (lf 2105537) (lf 15436144742))))) (node (node (node (node (node (lf 90117) (lf 136348770959466) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 136353669906516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858317001) (lf 6494001601647080685604) (lf 114912858317001) (lf 114912858317001)) (lf 3252619)) (node (node (lf 900799099506311300) (lf 426024) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 134701180977188) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253867162) (lf 127555697705030) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522875)) (node (node (lf 1812111379) (lf 1116987273641803820) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454634) (lf 7453223270889304653832) (lf 104466155454634) (lf 104466155454634)) (lf 15638241507) (lf 3506553)) (node (node (lf 120956615032972) (lf 9150503900445091135552) (lf 120956615032972) (lf 120956615032972)) (node (lf 12027736546106338197510) (lf 792710506137124876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 958547) (lf 1116994971498381370))) (node (node (node (lf 1597573) (lf 94568200896536) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 126458870415456) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916739) (lf 1044936279626416164) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 9887797121270128132100) (lf 1117009263874179112) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416605737) (lf 134701986283568) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101305037) (lf 1044957166320730182) (lf 15101305037) (lf 15101305037)) (lf 3342663)) (node (node (lf 117108257235091) (lf 981896874993221684) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819325087) (lf 792708305905909768) (lf 12819325087) (lf 12819325087)) (lf 131407143526567) (lf 954846692946640920)) (node (node (lf 14966579351) (lf 8412670170690432434248) (lf 14966579351) (lf 14966579351)) (node (lf 127557309112456) (lf 6125057704176870785044) (lf 127557309112456) (lf 127557309112456)) (lf 1859763) (lf 1008918475777507404))) (node (node (node (lf 2483134469) (lf 9150485864056349065240) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 134702523547656) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1098999269653364884) (lf 999900283486847014) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326231)) (node (node (lf 1302673) (lf 94565113954348) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 1103512764146368586) (lf 1466531) (lf 1466531)) (lf 14967070879) (lf 3473755)) (node (node (lf 1253401) (lf 123152416636980) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 936823495189987336) (lf 1597507) (lf 1597507)) (lf 128108608659657) (lf 1138728)) (node (node (lf 2617548835) (lf 954875278302806092) (lf 2617548835) (lf 2617548835)) (node (lf 15906480331) (lf 1044916484390453268) (lf 15906480331) (lf 15906480331)) (lf 1693419988130267224) (lf 14227767307))) (node (node (node (lf 581639) (lf 9150593950447406153752) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1103478675661520916) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426767385) (lf 8560199070791429079082) (lf 66526426767385) (lf 66526426767385)) (lf 3195179)) (node (node (lf 5435957261) (lf 8412670155297269645356) (lf 5435957261) (lf 5435957261)) (node (lf 12819161239) (lf 8191020976244990836744) (lf 12819161239) (lf 12819161239)) (lf 1859683) (lf 3539301)) (node (node (lf 1269787) (lf 954865382698156090) (lf 1269787) (lf 1269787)) (node (lf 14295834757) (lf 8191020978444014092300) (lf 14295834757) (lf 14295834757)) (lf 7315742797) (lf 1138740)) (node (node (lf 29140078338083) (lf 136353133035596) (lf 29140078338083) (lf 29140078338083)) (node (lf 6375989319) (lf 936831191771381782) (lf 6375989319) (lf 6375989319)) (lf 2007261) (lf 15033491552)))) (node (node (node (node (lf 155655) (lf 774702701744554008) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 9150593986731289870426) (lf 127005338427555) (lf 127005338427555)) (node (lf 123709085556881) (lf 747687704002871332) (lf 123709085556881) (lf 123709085556881)) (lf 3449251)) (node (node (lf 106507) (lf 102261695397928) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 101166210785318) (lf 12819243183) (lf 12819243183)) (node (lf 1810525) (lf 1044949475108126800) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 12013707411) (lf 1008908577555300404) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 8560027915313891016712) (lf 855786745484361882) (lf 855786745484361882)) (lf 130307766132901) (lf 3375485)) (node (node (lf 6375596059) (lf 9150566950839874437184) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 909804095509413900) (lf 44535120453641) (lf 44535120453641)) (lf 974899) (lf 12885426187))) (node (node (node (lf 1204363) (lf 1008889885857579032) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 8781695104366632828964) (lf 1728659) (lf 1728659)) (lf 3260687)) (node (node (lf 13758734477) (lf 15033172008) (lf 13758734477) (lf 13758734477)) (node (lf 11215841098488869093392) (lf 16443179096) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1810637) (lf 3211601)) (node (node (lf 14295408773) (lf 981901273039798324) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028272) (lf 8560081958509419560968) (lf 175926223028272) (lf 175926223028272)) (lf 130857387704486) (lf 10201653272)) (node (node (lf 1843359) (lf 8412724213885960978504) (lf 1843359) (lf 1843359)) (node (lf 99739700883462732043010058) (lf 828753600833699860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958565) (lf 13691314252))) (node (node (node (lf 11074084997) (lf 8412670144302153367576) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 134699301928968) (lf 26941055131661) (lf 26941055131661)) (node (lf 1720470) (lf 91265371258918) (lf 1720470) (lf 1720470)) (lf 3277083)) (node (node (lf 1433739) (lf 837764095804915756) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 1103509466953613406) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 53332690018385) (lf 3318163)) (node (node (lf 48929945329673) (lf 15301640244) (lf 48929945329673) (lf 48929945329673)) (node (lf 1859779) (lf 5534689831825006821388) (lf 1859779) (lf 1859779)) (lf 136355080093924) (lf 94567328989228)) (node (node (lf 11208532131) (lf 8412697194487219961932) (lf 11208532131) (lf 11208532131)) (node (lf 15906513101) (lf 6494001593950499291158) (lf 15906513101) (lf 15906513101)) (lf 136905574121656) (lf 1008926172627337306))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907596) (lf 1103472078725873686) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133398212635) (lf 1044936280431722544) (lf 51133398212635) (lf 51133398212635)) (lf 3522861)) (node (node (lf 9731940489) (lf 9150539918246993887276) (lf 9731940489) (lf 9731940489)) (node (lf 104465954029718) (lf 675614715594063880) (lf 104465954029718) (lf 104465954029718)) (lf 15504023779) (lf 3457387)) (node (node (lf 12550627475) (lf 981886980462428218) (lf 12550627475) (lf 12550627475)) (node (lf 15369609349) (lf 8559964867118130970636) (lf 15369609349) (lf 15369609349)) (lf 7315497005) (lf 918836587893719098)) (node (node (lf 55528894341157) (lf 119860995244116) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 8560289131788860375062) (lf 14966989007) (lf 14966989007)) (lf 16040845503) (lf 125353654567012)))) (node (node (node (node (lf 286739) (lf 10200875032) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 126458467762266) (lf 26940786663461) (lf 26940786663461)) (node (lf 941365585509941392) (lf 8560054952304818077732) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211529)) (node (node (lf 1155211) (lf 109958276907048) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 91267720216614) (lf 16040452267) (lf 16040452267)) (node (lf 6510321749) (lf 8560199081786545356862) (lf 6510321749) (lf 6510321749)) (lf 3506497)) (node (node (lf 12013756563) (lf 12885426228) (lf 12013756563) (lf 12013756563)) (node (lf 12953575611) (lf 747672309632122888) (lf 12953575611) (lf 12953575611)) (lf 1892455) (lf 3473789)) (node (node (lf 1302683) (lf 12885770304) (lf 1302683) (lf 1302683)) (node (lf 57730333810761) (lf 1044912086343794700) (lf 57730333810761) (lf 57730333810761)) (lf 811091) (lf 1026930675532202056))) (node (node (node (lf 1597587) (lf 8264979098121896673304) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 136354877866086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076821) (lf 7674638259462424887334) (lf 51133264076821) (lf 51133264076821)) (lf 3195157)) (node (node (lf 647185) (lf 1117018059967332392) (lf 647185) (lf 647185)) (node (lf 105564995961004) (lf 134703730999366) (lf 105564995961004) (lf 105564995961004)) (lf 123710025195727) (lf 3424597)) (node (node (lf 10256524826167014998022) (lf 116555346772020) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575609) (lf 101164197281800) (lf 12953575609) (lf 12953575609)) (lf 57731273498665) (lf 112159246352424)) (node (node (lf 1843353) (lf 8486529204579442917448) (lf 1843353) (lf 1843353)) (node (lf 927853687049044106) (lf 101165002588180) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007269) (lf 1117004867103031372))) (node (node (node (lf 1155205) (lf 9150539907251877609496) (lf 1155205) (lf 1155205)) (node (lf 11068532857727317475340) (lf 1103512759717183496) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769429) (lf 8781695105466144456742) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 1695879) (lf 109962706092076) (lf 1695879) (lf 1695879)) (node (lf 12819308723) (lf 630578719320277000) (lf 12819308723) (lf 12819308723)) (lf 1585320401323098192) (lf 3490145)) (node (node (lf 84122774184073) (lf 16643981364) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369576643) (lf 6272559594774731063308) (lf 15369576643) (lf 15369576643)) (lf 61030211084363) (lf 112155286732811)) (node (node (lf 11476983971) (lf 8412724216084984234060) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 8560054944608236683286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007675) (lf 14630838362))) (node (node (node (lf 79791760533807327459983364) (lf 864785690750451752) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 1103473179177041956) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357961242) (lf 8560199074089963962416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391797)) (node (node (lf 1187977) (lf 8412724198492798189612) (lf 1187977) (lf 1187977)) (node (lf 16711622809) (lf 6125012661583527231496) (lf 16711622809) (lf 16711622809)) (lf 15504007331) (lf 3309935)) (node (node (lf 1269909) (lf 9150593969139103825978) (lf 1269909) (lf 1269909)) (node (lf 1026932878649868420) (lf 8560027917512914272268) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 130307430383788) (lf 981886982677020730)) (node (node (lf 94569074278532) (lf 123159530176596) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 828755800259641370) (lf 16040845519) (lf 16040845519)) (lf 15973728446) (lf 1117018060974129252)))) (node (node (node (node (lf 1106053) (lf 7822194189957278826520) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 8486529217773582450784) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 792723700276658212) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 1155085) (lf 13690830888) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1103486374122078256) (lf 1450033) (lf 1450033)) (node (lf 14832853205) (lf 999913472794427462) (lf 14832853205) (lf 14832853205)) (lf 3211591)) (node (node (lf 46732801155093) (lf 1035937872303685684) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575583) (lf 8560036922513145774088) (lf 12953575583) (lf 12953575583)) (lf 65428391780423) (lf 83571943604235)) (node (node (lf 10671579287) (lf 8265060189303468556360) (lf 10671579287) (lf 10671579287)) (node (lf 15638077641) (lf 6124994653782087483412) (lf 15638077641) (lf 15638077641)) (lf 2007267) (lf 954875276826345483))) (node (node (node (lf 872488965) (lf 7822320290746845429784) (lf 872488965) (lf 872488965)) (node (lf 102816082649251) (lf 1103464381204840456) (lf 102816082649251) (lf 102816082649251)) (node (lf 12544308438262509879316) (lf 101166210400294) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3211543)) (node (node (lf 647199) (lf 864785690750517292) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 134706147213382) (lf 105564995944592) (lf 105564995944592)) (lf 15101321375) (lf 3227993)) (node (node (lf 10268893331) (lf 119853881704500) (lf 10268893331) (lf 10268893331)) (node (lf 141300197695665) (lf 936823494653034504) (lf 141300197695665) (lf 141300197695665)) (lf 66527500738601) (lf 126453166161960)) (node (node (lf 15100747921) (lf 13422641224) (lf 15100747921) (lf 15100747921)) (node (lf 1679437) (lf 1044916484390305812) (lf 1679437) (lf 1679437)) (lf 66528440295513) (lf 1026937269984591879))) (node (node (node (lf 1105927) (lf 8412724187497681911832) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 134699570216972) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426865689) (lf 101166478835754) (lf 66526426865689) (lf 66526426865689)) (lf 3309863)) (node (node (lf 7600842271574581133446) (lf 8265060173910305767468) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308695) (lf 6493920521460625080328) (lf 12819308695) (lf 12819308695)) (lf 17248821471) (lf 3391845)) (node (node (lf 10268876937) (lf 8265060181606887161914) (lf 10268876937) (lf 10268876937)) (node (lf 14295867593) (lf 666609715362562060) (lf 14295867593) (lf 14295867593)) (lf 109412288176133265261412394) (lf 125351036878859)) (node (node (lf 15235113123) (lf 125358016593996) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 936831191234428950) (lf 6376005711) (lf 6376005711)) (lf 2105589) (lf 1117012563684425818))) (node (node (node (lf 110511187370117) (lf 11543085096) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154468903) (lf 1103486373316771876) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 104465953390654) (lf 122610245066907) (lf 122610245066907)) (lf 3522869)) (node (node (lf 1712273) (lf 9150593961442522431532) (lf 1712273) (lf 1712273)) (node (lf 11585104751532957909034) (lf 6125057697579801018376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 107598678076773038304280612) (lf 3408249)) (node (node (lf 14832328845) (lf 12483117114) (lf 14832328845) (lf 14832328845)) (node (lf 12027628456416746422278) (lf 7453250294686092181516) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16040911055) (lf 12483354682)) (node (node (lf 1026915284114751620) (lf 9150611997831264501844) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750363153) (lf 1044936278955327514) (lf 53331750363153) (lf 53331750363153)) (lf 17249018081) (lf 15435874315))))) (node (node (node (node (node (lf 155653) (lf 16644104312) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 8412724223781565628506) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 123709085573321) (lf 828753601907441700) (lf 123709085573321) (lf 123709085573321)) (lf 3260675)) (node (node (lf 900803497552822404) (lf 136347495333928) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449600047) (lf 1103509463061299236) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253801626) (lf 130854232637510) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244351)) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (node (lf 104466155454618) (lf 7674584199774221926408) (lf 104466155454618) (lf 104466155454618)) (lf 15906676963) (lf 3539321)) (node (node (lf 1302559) (lf 8412670166292385923136) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 8560081960708442816524) (lf 1646665) (lf 1646665)) (lf 1007735) (lf 900825487650652224))) (node (node (node (lf 1204359) (lf 9150359763266782461976) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 15033253984) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916691) (lf 936838887815823396) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 11611021453) (lf 1008926169741606952) (lf 11611021453) (lf 11611021453)) (node (lf 35737416605713) (lf 96765278355504) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843421) (lf 1071984262045827142) (lf 1843421) (lf 1843421)) (lf 3195211)) (node (node (lf 14295408787) (lf 1008918473160097844) (lf 14295408787) (lf 14295408787)) (node (lf 1564847) (lf 7453277314084833198088) (lf 1564847) (lf 1564847)) (lf 130857454854370) (lf 1008889888743620632)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 6493992585651732906004) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 1008918476045942860))) (node (node (node (lf 2483200005) (lf 112160387203096) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 1103486371437723656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14967005335) (lf 1044936279760633894) (lf 14967005335) (lf 14967005335)) (lf 3490073)) (node (node (lf 1433745) (lf 11543150636) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 134704133767248) (lf 1466515) (lf 1466515)) (lf 1827023) (lf 3490139)) (node (node (lf 13745439023113) (lf 15033172020) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 8560226073697495678984) (lf 5033746499) (lf 5033746499)) (lf 136904835915977) (lf 136348502523944)) (node (node (lf 2885984291) (lf 116561923440716) (lf 2885984291) (lf 2885984291)) (node (lf 13758980237) (lf 6125057705276382412822) (lf 13758980237) (lf 13758980237)) (lf 141303956185273) (lf 14228217940))) (node (node (node (lf 1122439) (lf 1026904285038542872) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 134702523645972) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691792317210304249880) (lf 1044928579018358826) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3309867)) (node (node (lf 3288473609) (lf 8486457131592242069548) (lf 3288473609) (lf 3288473609)) (node (lf 104465954128038) (lf 6051207670890045292552) (lf 104465954128038) (lf 104465954128038)) (lf 6913040483) (lf 3359083)) (node (node (lf 10404224882845061103626) (lf 116560715481146) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15369576581) (lf 8559955859918876213260) (lf 15369576581) (lf 15369576581)) (lf 7315742765) (lf 136348502523956)) (node (node (lf 29140078370853) (lf 8265123246295321624660) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 8560226081394077073430) (lf 7449731143) (lf 7449731143)) (lf 1941725) (lf 15033171979)))) (node (node (node (node (lf 155659) (lf 83566373699608) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 8486529214475047567450) (lf 15503515811) (lf 15503515811)) (node (lf 123709085524113) (lf 8560036937906308562980) (lf 123709085524113) (lf 123709085524113)) (lf 3514795)) (node (node (lf 221195) (lf 12482723880) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 134702523793446) (lf 16040468655) (lf 16040468655)) (node (lf 6510321755) (lf 127555697705048) (lf 6510321755) (lf 6510321755)) (lf 3375425)) (node (node (lf 14161191059) (lf 102261695397940) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 8781388844198808289288) (lf 1564735) (lf 1564735)) (lf 15638241445) (lf 3391869)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 936825693676290060) (lf 57730333745223) (lf 57730333745223)) (lf 1007715) (lf 1116998269764829248))) (node (node (node (lf 1335435) (lf 1026904284635496472) (lf 1335435) (lf 1335435)) (node (lf 58826892337187) (lf 15301689444) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698569923) (lf 828755801064947750) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 7527046280383705464964) (lf 1117015860944044072) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 134705745166440) (lf 106114751783085) (lf 106114751783085)) (lf 1826911) (lf 3244369)) (node (node (lf 954846693886673028) (lf 1008922871206674484) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 21475369022) (lf 8781442887394336833544) (lf 21475369022) (lf 21475369022)) (lf 1908841) (lf 10201686040)) (node (node (lf 15100797081) (lf 8486511190180933402696) (lf 15100797081) (lf 15100797081)) (node (lf 99740291179273090748661770) (lf 7674593213570546450452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958549) (lf 13690830859))) (node (node (node (lf 1122437) (lf 8486457120597125791768) (lf 1122437) (lf 1122437)) (node (lf 24741897609229) (lf 74775045799944) (lf 24741897609229) (lf 24741897609229)) (node (lf 1818774) (lf 1044926379994955814) (lf 1818774) (lf 1818774)) (lf 3293467)) (node (node (lf 1695883) (lf 8412580083304722071596) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 1103512766159634536) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 12986944728738600517712) (lf 3342687)) (node (node (lf 1261056275853262868) (lf 1117018059967332404) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 14161633475) (lf 5682263784414951669772) (lf 14161633475) (lf 14161633475)) (lf 128108541542600) (lf 11543085067)) (node (node (lf 11476967587) (lf 981896876067078220) (lf 11476967587) (lf 11476967587)) (node (lf 14027432077) (lf 828753600967917590) (lf 14027432077) (lf 14027432077)) (lf 1153058410180968632) (lf 1026940568519524363))) (node (node (node (lf 40134926016521) (lf 10201415704) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 1103478675795738646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909840411) (lf 936845484885590064) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 1187981) (lf 8265123224305089069100) (lf 1187981) (lf 1187981)) (node (lf 104465551376534) (lf 7674521149379438624776) (lf 104465551376534) (lf 104465551376534)) (lf 15369789635) (lf 3162479)) (node (node (lf 14698111123) (lf 119859250413626) (lf 14698111123) (lf 14698111123)) (node (lf 15369674885) (lf 6272586616372495335436) (lf 15369674885) (lf 15369674885)) (lf 15906676941) (lf 954865384644313146)) (node (node (lf 88255274378863047984037892) (lf 9150566961834990714964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040730831) (lf 7453223280784909303834) (lf 16040730831) (lf 16040730831)) (lf 17181819102) (lf 15301927012)))) (node (node (node (node (lf 548883) (lf 774702702281457688) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 14630600794) (lf 22542605918217) (lf 22542605918217)) (node (lf 1008921229322190992) (lf 828759099465662500) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227913)) (node (node (lf 1269899) (lf 13422362664) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 134701583482922) (lf 12819226791) (lf 12819226791)) (node (lf 6510321741) (lf 111056580591686) (lf 6510321741) (lf 6510321741)) (lf 3522881)) (node (node (lf 14161240211) (lf 918844280247222324) (lf 14161240211) (lf 14161240211)) (node (lf 12953575611) (lf 7674593206973476683784) (lf 12953575611) (lf 12953575611)) (lf 61029942616135) (lf 3506557)) (node (node (lf 1302679) (lf 1116998268758081600) (lf 1302679) (lf 1302679)) (node (lf 48933703852041) (lf 909804096448970764) (lf 48933703852041) (lf 48933703852041)) (lf 811059) (lf 109960491778120))) (node (node (node (lf 1597603) (lf 837753100688637976) (lf 1597603) (lf 1597603)) (node (lf 96218878664867) (lf 16643981418) (lf 96218878664867) (lf 96218878664867)) (node (lf 12544308438262711230546) (lf 792724799788285990) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3227925)) (node (node (lf 253963) (lf 15435874344) (lf 253963) (lf 253963)) (node (lf 97318457409680) (lf 16442392646) (lf 97318457409680) (lf 97318457409680)) (lf 15101321435) (lf 3473749)) (node (node (lf 1252013892092182534) (lf 14227767348) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12953575601) (lf 1044936277747367944) (lf 12953575601) (lf 12953575601)) (lf 66527500755017) (lf 116557292929064)) (node (node (lf 1581201) (lf 125357748158536) (lf 1581201) (lf 1581201)) (node (lf 981897982156300426) (lf 936830091722801172) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007253) (lf 981901276059746388))) (node (node (node (lf 11074183301) (lf 8265123213309972791320) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1103463281961631756) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332377) (lf 7453277332776530870314) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 1433759) (lf 9150485875051465343020) (lf 1433759) (lf 1433759)) (node (lf 12416606375) (lf 630578720528236552) (lf 12416606375) (lf 12416606375)) (lf 123710025212113) (lf 3514795)) (node (node (lf 10268893321) (lf 9150449853951027707962) (lf 10268893321) (lf 10268893321)) (node (lf 14295867587) (lf 6493920523659648335884) (lf 14295867587) (lf 14295867587)) (lf 61030076604459) (lf 116553870114827)) (node (node (lf 12013854883) (lf 1008918473831350348) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 792716003695263766) (lf 1695823) (lf 1695823)) (lf 1007725) (lf 14630469643))) (node (node (node (lf 79791760605864921497911300) (lf 900814488306286632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 1103478676735262756) (lf 3288719399) (lf 3288719399)) (node (lf 104576584825608357357895706) (lf 936845485422542896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424565)) (node (node (lf 11879456905) (lf 8486511174787770613804) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261784) (lf 6493947543058389352456) (lf 136352328261784) (lf 136352328261784)) (lf 1035953273856082082) (lf 3482023)) (node (node (lf 1269901) (lf 1026922976736215098) (lf 1269901) (lf 1269901)) (node (lf 1026937276696379524) (lf 828753600296828940) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 1957999) (lf 1026922976333217803)) (node (node (lf 125355869642914) (lf 9150593983432754987092) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712209) (lf 7453250302382673575962) (lf 1712209) (lf 1712209)) (lf 2105593) (lf 1117018061242564708)))) (node (node (node (node (lf 1138821) (lf 8043555118842196099096) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1026943867457142880) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 8560081973902582349860) (lf 6107603027) (lf 6107603027)) (lf 3195149)) (node (node (lf 9887652990688889487364) (lf 981901273039798312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189365801) (lf 134701986136112) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853197) (lf 1044949469739221062) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 10182836929063844724740) (lf 13422362676) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819325103) (lf 8781397851398063046664) (lf 12819325103) (lf 12819325103)) (lf 61029808136231) (lf 9060024331)) (node (node (lf 12819095707) (lf 112163608428616) (lf 12819095707) (lf 12819095707)) (node (lf 14027399305) (lf 6493929535256949604372) (lf 14027399305) (lf 14027399305)) (lf 2007251) (lf 954875280517398604))) (node (node (node (lf 1409359877) (lf 8265042148516679974936) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 1103472077786349576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308438262711230484) (lf 909828290939273254) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3227927)) (node (node (lf 81605370723245044590002182) (lf 918828887084269612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1103496271471706186) (lf 1466419) (lf 1466419)) (lf 15101321423) (lf 3342681)) (node (node (lf 1253527) (lf 14630469684) (lf 1253527) (lf 1253527)) (node (lf 17248559289) (lf 74772696842248) (lf 17248559289) (lf 17248559289)) (lf 57731139051561) (lf 9329000488)) (node (node (lf 15101075609) (lf 136352864600136) (lf 15101075609) (lf 15101075609)) (node (lf 44535388921869) (lf 936830092259754004) (lf 44535388921869) (lf 44535388921869)) (lf 13872496543863466164312) (lf 1026937269984591883))) (node (node (node (lf 73735) (lf 8486511163792654336024) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 1103492968776024076) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769417) (lf 101166478983210) (lf 66526963769417) (lf 66526963769417)) (lf 3326247)) (node (node (lf 1187857) (lf 112161729380396) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 666607516339306504) (lf 12416508055) (lf 12416508055)) (lf 15101305041) (lf 3424613)) (node (node (lf 12416393365) (lf 112162668904506) (lf 12416393365) (lf 12416393365)) (node (lf 15369609417) (lf 7453151215494289850380) (lf 15369609417) (lf 15369609417)) (lf 109412288167125515646877738) (lf 126453166161972)) (node (node (lf 8338730055520019054755) (lf 126457528238156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 82469278236694) (lf 7449747535) (lf 7449747535)) (lf 2105581) (lf 1026943867054456843))) (node (node (node (lf 110511187435657) (lf 1116987273641295912) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243499) (lf 134701180829732) (lf 4228243499) (lf 4228243499)) (node (lf 122610245001371) (lf 1044939579503476798) (lf 122610245001371) (lf 122610245001371)) (lf 3359035)) (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 6493992579054663139336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13134604255219359170596) (lf 3424633)) (node (node (lf 1220749) (lf 1116994970223198266) (lf 1220749) (lf 1220749)) (node (lf 98531217785703672605851654) (lf 765688908372852748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911023) (lf 12482723851)) (node (node (lf 125355869642884) (lf 126458065109076) (lf 125355869642884) (lf 125355869642884)) (node (lf 101553310987325458780586000) (lf 909811792090808346) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249018049) (lf 1106026))))) (node (node (node (node (node (lf 286725) (lf 16643981323) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 1008926170412744794) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085556937) (lf 747687702794911780) (lf 123709085556937) (lf 123709085556937)) (lf 3318163)) (node (node (lf 900803498022609030) (lf 1008908577555300392) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702699) (lf 1103512761596231716) (lf 11879702699) (lf 11879702699)) (node (lf 990912328639266970) (lf 1044946176573243466) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277119)) (node (node (lf 10134659219) (lf 954865381221548084) (lf 10134659219) (lf 10134659219)) (node (lf 104466155389082) (lf 738665111585325064) (lf 104466155389082) (lf 104466155389082)) (lf 15369789605) (lf 3187075)) (node (node (lf 2080595991) (lf 116561118134336) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 101164465569804) (lf 48933703852103) (lf 48933703852103)) (lf 974947) (lf 1008911878707740736))) (node (node (node (lf 1335431) (lf 900803493190074392) (lf 1335431) (lf 1335431)) (node (lf 10920940892388331929636) (lf 1117015860944126048) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1794259) (lf 90165859631140) (lf 1794259) (lf 1794259)) (lf 3162383)) (node (node (lf 13758505101) (lf 14630469672) (lf 13758505101) (lf 13758505101)) (node (lf 35737416572945) (lf 1103509463866605616) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832804045) (lf 8560226109981379395658) (lf 14832804045) (lf 14832804045)) (lf 3457357)) (node (node (lf 14295441557) (lf 112157300195380) (lf 14295441557) (lf 14295441557)) (node (lf 1564831) (lf 7674638242969750470664) (lf 1564831) (lf 1564831)) (lf 127558852821158) (lf 1026904284635267083)) (node (node (lf 1302681) (lf 9150539933640156676168) (lf 1302681) (lf 1302681)) (node (lf 58829979623499) (lf 7674584206371291693076) (lf 58829979623499) (lf 58829979623499)) (lf 134155586912434) (lf 1035940073810214988))) (node (node (node (lf 9463472261) (lf 9150503878454858579992) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 134699301781512) (lf 1417261) (lf 1417261)) (node (lf 1818834) (lf 1071957877524906022) (lf 1818834) (lf 1818834)) (lf 3162395)) (node (node (lf 1695889) (lf 1116987273641361452) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1103509466014089296) (lf 12550824099) (lf 12550824099)) (lf 1826975) (lf 3539291)) (node (node (lf 48929945346069) (lf 1117015860944044084) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663171) (lf 1044909887320686600) (lf 1663171) (lf 1663171)) (lf 136904835899593) (lf 954857684640038923)) (node (node (lf 3422855203) (lf 9150539935839179931724) (lf 3422855203) (lf 3422855203)) (node (lf 121509793849485) (lf 6493992586751244533782) (lf 121509793849485) (lf 121509793849485)) (lf 140754200461544) (lf 1117009264881107028))) (node (node (node (lf 1237127) (lf 125354526933016) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 134700107087892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12691900407449987383320) (lf 909828291610361904) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3391789)) (node (node (lf 5435957257) (lf 954857686116761644) (lf 5435957257) (lf 5435957257)) (node (lf 104465954128022) (lf 6124994647185017716744) (lf 104465954128022) (lf 104465954128022)) (lf 7181475939) (lf 3391851)) (node (node (lf 10404368998033136959498) (lf 9150539925943575281722) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369674957) (lf 8781316788803793485836) (lf 15369674957) (lf 15369674957)) (lf 7315693645) (lf 136348770959412)) (node (node (lf 55528357437477) (lf 8412697198885266473044) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 999881586957287446) (lf 7449862223) (lf 7449862223)) (lf 140753864851676) (lf 15033524320)))) (node (node (node (node (lf 286731) (lf 837753097467265048) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 1026940568922259546) (lf 15503581351) (lf 15503581351)) (node (lf 1008921229322191048) (lf 8781397866791225835556) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3383707)) (node (node (lf 352267) (lf 1026926274868150312) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 101166210834470) (lf 11745452199) (lf 11745452199)) (node (lf 6241869909) (lf 1071984267011932264) (lf 6241869909) (lf 6241869909)) (lf 3408193)) (node (node (lf 10403111059) (lf 12482723892) (lf 10403111059) (lf 10403111059)) (node (lf 11732417495893935505438) (lf 6494001586253917896712) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15906676901) (lf 3416479)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 76971720097804) (lf 48933166964745) (lf 48933166964745)) (lf 1007699) (lf 981894679258415176))) (node (node (node (lf 1597579) (lf 10200973336) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 136354743648356) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 828759099599880230) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 139275) (lf 1035953265466703912) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 134702925660222) (lf 106114751766673) (lf 106114751766673)) (lf 12913153249393756454942) (lf 3342673)) (node (node (lf 1237015) (lf 1026937269984591924) (lf 1237015) (lf 1237015)) (node (lf 21475369008) (lf 101164197134344) (lf 21475369008) (lf 21475369008)) (lf 66527500755045) (lf 1116976279532273688)) (node (node (lf 1253521) (lf 123158724870216) (lf 1253521) (lf 1253521)) (node (lf 120410416455883) (lf 747678907909849108) (lf 120410416455883) (lf 120410416455883)) (lf 958517) (lf 13691347020))) (node (node (node (lf 10000375941) (lf 954846691000483864) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1103503963624030216) (lf 26941055082509) (lf 26941055082509)) (node (lf 14899888278) (lf 936839987864404006) (lf 14899888278) (lf 14899888278)) (lf 3195173)) (node (node (lf 1302663) (lf 9150449846254446313516) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 5460866824533992112136) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1585320401457348696) (lf 3408225)) (node (node (lf 1261056275853262856) (lf 15435874356) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15235375299) (lf 6051198665889813790732) (lf 15235375299) (lf 15235375299)) (lf 136355080093896) (lf 11543863340)) (node (node (lf 12013838499) (lf 119860458373196) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323533) (lf 747680006213517334) (lf 130306155323533) (lf 130306155323533)) (lf 1007723) (lf 1035947770391609434))) (node (node (node (lf 40134926082057) (lf 1116976278525526040) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 134702523662358) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033349713947) (lf 96762929397808) (lf 50033349713947) (lf 50033349713947)) (lf 3309873)) (node (node (lf 11879456909) (lf 119858310889516) (lf 11879456909) (lf 11879456909)) (node (lf 12953526425) (lf 675614716802023432) (lf 12953526425) (lf 12953526425)) (lf 15369789603) (lf 3244399)) (node (node (lf 14698373275) (lf 9150566947541339553850) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276964864194) (lf 7453178237092054122508) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 15906676909) (lf 954865381221548043)) (node (node (lf 125905692565667) (lf 8412724220483030745172) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 828753601236353050) (lf 14966972619) (lf 14966972619)) (lf 17181819070) (lf 15301640203)))) (node (node (node (node (lf 548899) (lf 7084324427007554584600) (lf 548899) (lf 548899)) (node (lf 57727112241189) (lf 1117012562409242714) (lf 57727112241189) (lf 57727112241189)) (node (lf 1008921229322158224) (lf 792723699068698660) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293449)) (node (node (lf 1400971) (lf 981896874993221672) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 1103509463463952426) (lf 16040452263) (lf 16040452263)) (node (lf 6241820749) (lf 1044946171204288582) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 954873077803057204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 747672310840082440) (lf 1581247) (lf 1581247)) (lf 61029942616103) (lf 3539325)) (node (node (lf 1564831) (lf 136352327729216) (lf 1564831) (lf 1564831)) (node (lf 57729796874249) (lf 1044912086343942156) (lf 57729796874249) (lf 57729796874249)) (lf 679987) (lf 13422878792))) (node (node (node (lf 7158066364012550996100) (lf 102264782405656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 134705744666728) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762974726248130400632852) (lf 8560081975002093977638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326229)) (node (node (lf 385035) (lf 868392) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 134705073340486) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101321423) (lf 3490133)) (node (node (lf 1252017190694215686) (lf 1117009263874179124) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 141300197744817) (lf 855758700689211400) (lf 141300197744817) (lf 141300197744817)) (lf 66527500754985) (lf 123154362794024)) (node (node (lf 1843345) (lf 9150611991234194735176) (lf 1843345) (lf 1843345)) (node (lf 981896882577490058) (lf 81369766608916) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121147495) (lf 981901273039798283))) (node (node (node (lf 1220741) (lf 981868288764755992) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 1103472078054785036) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865737) (lf 792726998811541546) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 1695903) (lf 7822338316140471222316) (lf 1695903) (lf 1695903)) (node (lf 12416606359) (lf 6051198663690790535176) (lf 12416606359) (lf 12416606359)) (lf 141302345490641) (lf 3539297)) (node (node (lf 12416393367) (lf 109963645616186) (lf 12416393367) (lf 12416393367)) (node (lf 15369609411) (lf 828743704692031500) (lf 15369609411) (lf 15369609411)) (lf 109412288176133265261609034) (lf 119852807651339)) (node (node (lf 15235080355) (lf 123158993305676) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 8560081966206000955414) (lf 5436465227) (lf 5436465227)) (lf 893021) (lf 14630871130))) (node (node (node (lf 79791760605869319544422404) (lf 1008900880973791272) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228259887) (lf 792723702625468452) (lf 4228259887) (lf 4228259887)) (node (lf 104576584816600607743361050) (lf 1044931877553242160) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473717)) (node (node (lf 14026940553) (lf 1008900881645305900) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 693629114103578632) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 3359091)) (node (node (lf 1810587) (lf 125356808634426) (lf 1810587) (lf 1810587)) (node (lf 1026937276964814980) (lf 747674508655378444) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 1648378493627121710) (lf 1035930178205564986)) (node (node (lf 1026915284114751620) (lf 1026937270387376212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750395977) (lf 7453277323980437848090) (lf 53331750395977) (lf 53331750395977)) (lf 2105569) (lf 126453166194790)))) (node (node (node (node (lf 1204357) (lf 8264916047727113371672) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 125359358771296) (lf 26940786647049) (lf 26940786647049)) (node (lf 1745107) (lf 8781442902787499622436) (lf 1745107) (lf 1745107)) (lf 3244301)) (node (node (lf 9887797105876965343236) (lf 1008922871206674472) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622125) (lf 1103492971191943216) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810651) (lf 122052099637318) (lf 1810651) (lf 1810651)) (lf 3260743)) (node (node (lf 10182981044251920580612) (lf 1117002666804314164) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564859) (lf 765686708141637640) (lf 1564859) (lf 1564859)) (lf 131407277777123) (lf 83571943735320)) (node (node (lf 14966579355) (lf 9150503904843137646664) (lf 14966579355) (lf 14966579355)) (node (lf 15638012041) (lf 8559964871516177481748) (lf 15638012041) (lf 15638012041)) (lf 2007219) (lf 981896874993221643))) (node (node (node (lf 2483101701) (lf 8412616101106624823320) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 1103473177297993736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916693) (lf 936849888703545382) (lf 14295916693) (lf 14295916693)) (lf 3277079)) (node (node (lf 1187979) (lf 1008900880973856812) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 134703731114058) (lf 3959857203) (lf 3959857203)) (lf 14967070927) (lf 3359067)) (node (node (lf 1237139) (lf 1026943867054456884) (lf 1237139) (lf 1237139)) (node (lf 17248559281) (lf 999873890375745544) (lf 17248559281) (lf 17248559281)) (lf 66527500509225) (lf 1105960)) (node (node (lf 1008911880251703440) (lf 8043735291414593568844) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12249124504285601153036) (lf 8560226080294565445652) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1693419988264583272) (lf 116557561544788))) (node (node (node (lf 188423) (lf 1008889886529028120) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1103509461450686476) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287234073) (lf 1044936280029069354) (lf 53332287234073) (lf 53332287234073)) (lf 3424553)) (node (node (lf 1140957193) (lf 9150503889449974857772) (lf 1140957193) (lf 1140957193)) (node (lf 12819259543) (lf 7674512142180183867400) (lf 12819259543) (lf 12819259543)) (lf 17248821457) (lf 3457381)) (node (node (lf 12416393353) (lf 9150503897146556252218) (lf 12416393353) (lf 12416393353)) (node (lf 13758963845) (lf 7674512144379207122956) (lf 13758963845) (lf 13758963845)) (lf 1941613) (lf 1105972)) (node (node (lf 1351717) (lf 13691076684) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1044917583901933590) (lf 5302214727) (lf 5302214727)) (lf 2105565) (lf 1026943869671735392))) (node (node (node (lf 684626317392527492) (lf 105557411659816) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468971) (lf 1103492970386636836) (lf 7449468971) (lf 7449468971)) (node (lf 120410684874907) (lf 114361557975110) (lf 120410684874907) (lf 120410684874907)) (lf 3391803)) (node (node (lf 1204243) (lf 9150611975841031946284) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 828752500516749320) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 13134604257418382426148) (lf 3449251)) (node (node (lf 1810581) (lf 136351925076026) (lf 1810581) (lf 1810581)) (node (lf 12027736542807803314182) (lf 8560054939110678544396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 131407076245678) (lf 12483387450)) (node (node (lf 1368103) (lf 14227947604) (lf 1368103) (lf 1368103)) (node (lf 12396576851988690042896) (lf 84668301492250) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3187075) (lf 868363))))))
set_option maxRecDepth 524288 in
private def p23548 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3638685d88e231c4c2ec46058e22176200cc6050031180630080189a7701846bd4d1d820a017c68e404781d6011c68b4d378b5e34ea676c0651a6d33ae04b8cec99a7025c67545cd8b6217322e5c0fb19a50ec604c83b0815b024c05645118b6614421d9c09907650ede04c83b6842301a41084245812e091211ec097047908fe04b823e8483025c1204243812e090a2e3c5b10b8d110e2da844281030194040408780ca021a041c06501050e862d885ca81ef03dc1d04d8b8bee179a68fc067008e34da681c6770cd31bd433446f781ca1bda344c3cf19990566023806702b11a1602380eb00ca347a32bc6cb0d110c3e140806103120c3c68186570df21a1203fc04900fd191e38386468c4709d40708d030496188a6c4c08b01c2093c021809c9b0f09b407782b89b0b065406d46f1806a0dda364c1cb03f1045e09d81168c5704f422540bd817a18ac37886c9095d32fe04b8cbe99930134664446f80ca012c041446b88de11ac2cc4d338c5602f20acc1591a65360e0258cd68c130fac06d41538c12028203fc15300fd343614682b88d3b017405e805d1a1918a605e86290df21a746b44d818d3218426bfc05d0122181c6b64d7d82ae0bb2682c0991a0935ee13d8d028d4b1c243524d79812e0a1c06d43b581320ed21dcc099077135de034828901b534ae0c4808d1a5535d606380d9056935ce01d80a09ae3031c15c4d6381ca0f7c6b14d6d87ae01741a28d6c9adf01746b6c38b06f9359e6b380bc9ad71aa41ff4d6980ba0e2c1c04d678c52185403a462f8c5e02f26b2c6150d59358e11283910c0701743014d61832a066422746278c4e02f26afc247055534161a383b88cb734141014623813a188c32d4d5d80ba085401f8070861f0bdc1874d0b830a030c06a831106520ae2098c05d02621b2c32d82010026001c685413180ba185c32081308d0f1bc43434d5b8186035415c46658d96199268ac0971a2935660e6826a8d471a2c3514d5786620ae2304c609017935560e681f29aa7017406f809d00e6354630a861e84630bdc1184661811e08c2113c2270cc21c0232fc2a3065d182e305865e8cff1c3c33f4d4f85ba112a6a6c50d03f1352e19c82e48d5f03e415c46258d5e1a2c3124d498cca188e36586229a8f0a2415c4d458dfa1a426a1c051030535062df8d3f8bb21bec387870c9a7b19dc330c6f50cc117062d4841d08b6123c2e044198832133a360c70f0d811bf637f86fc8c5b18b405e46b18e1e1ac233ec5af057e0b32307c60f0cf934ee15f82ca9a7314bc65e4d3781e6055403f4d3587da036a699c0eb00fd34ae0828d248c2b1be430a46f780c2086437b413380be04ca692c05f1a49339638c867c8cdb16bc1658cfb0b7d198e331866d055533060248ce48def00f4038461d8e1218722ccc5990bb2330437b4d238e12198a329c0611a55182631387070c35181e35180bd0c1218ba2ffc6530cb617fc30386110d42348a698c6290179180e05e86270c5217fc30186110d3a348e69180749a5f1be434e4d2d8cb61b2c3504d2b8392080a098c071000a04c21d0c04b07410aa604e82a90c3a19b6384866c9a530264693c3e901b518f637c863c9a4b02f431486030c7a04e2337c6070cdd348e004837c8c731c1c31c4d2183d22312688c05f1a21347e0a1807e8c971bc43254d099a12194a68ec1870261346e14a82e89a331c1c3294d1780ca01fa324c7090c9134560e682448d331c1c34c4d13817a18a4301869d06f534460828d0f817a343631486030c7a04ca685c13100e218e4684c7070c2118ce384863283fb025c0fe4d078c0e196a373c70f0dcd341632d80bd0c0e18b20fec291048107d60fa802103f905c604a81709a0707241004171821e05c2042c06501093406011803503e5332e0268cca8e171c2c2ec4cff812a05c2338c2ef027a0b0c173460d8ce219f22e4c5b50b91075e0ea81d70b4d15162d885450b8d170621b86b70b8218343814cfd827a0ba267dc6fb0ce71c3c3394cf98b6217f417885c88d1b074401b460f8c1e1a3267bc5b5083e12a409384428c17182c34846718e3219c266dc2cd0ceb176466d867499eb16a42e046b38dfe1aca322c60d0c891afe38c86be99e70c1418382c7047d33c637f867499df00c401984f499db076c149823e99d70a3c11f46d1899a106637e86ff0da1103e20780c7083133a600f803306e1339e4ed89e30a5e277259dcb3b16860e2459e4b3b87262d141c68b3a968317e42f3439387260e1c5a04ce580ca03cc0ad808080030024002800107b20e1c1bd813319c71a7c31fc6f10c7d338606680d3006d337e2d5850119bb176436e8cdb8dfe1c420e8c1cf03a2169a66cc3f301b517362fe85cc99af03cc032815f00fd0e8603283a1010533562d885c899a713641f5841699a303e4667c3390571333626f84dd0bcd135626b84d50bcd331e04c8347198d332e03280f7073a020a664c06501ee0e740404cc787820fa41d8432b8bb20cac386870f0d1d331625585e6998712442e883a70ac611c42ec86bf19831c643854cbf8526090265ec5a90b7e13ec65dc6fb0db71c3c36d4cb984a2176433486f50e2532de2e88491074e11da65ac48d08e532ce202840d01b532c62d4853f08ba170a657c423084a00da656c5a90b82162c1654cab8aca22da2dec5a90b79) (q (ReplayFast.packedGroup 6 0x12d424247a98aca1ea2238c3a708e13ae622a8eb7883a10da2adc22f0ab53aae04c809509363aaa75ac4950c093ace1d3855c9d6310dc757c2cd1d5b19ec35c4eab8842121a754c01d1d4f00b40f94ea5807601c2751c5f90be13a8615c82668a3f147c2d34e9f8e221b7c27c4e9d8dca156274dc26b019602fc15c4ddf87be377a74cc4eb0b4d3a5e00e802d03f13a566ff85589d27026404a8489884e13042444e918ba61b52747c8010aca1d3a746c53b0e853a2e3f8856110013a2620b83d29d0f0afc66d4e858132025421384869d0700ec0398d510dd93a0606580bf056939fe71384349cfb17f466a4e7b851e074c1084e79851239c273bc053015939d620f844a85f71594117870b19ca0bea0ecc1d903b6169a739c5a703b60c22316c08f04e618b2738c1cb04210ac607c8339056139be28e83809cdb02441f086269cd708946224e6981f2399e0cb80da9ccb03e4731c19901b5398614382b4847b073411e4d8f81e6363a656c32d0d1e1a4433986fd1959397e29c89b89cbb14d429789b49cb732ec2df4e5980ce113272bc4e709fd39565b081491695394e0a2814b17a9394607d80ed16bd393e1ec838b1bb7376c1c04e4d80760ef404f466184961982725c0550259198604e8d490cc1392620e8cc29c8f354404e4e458da61c4a6dac0df007613646da84109c87025c14880da9c8304040828b4c9c7f044c67f4e3d80be343a6a6c0591a9938ee02c80369c7313c42d344cd87ca14541be42bb8926133436786b108790ace15d80c5056538de67886909c6b0c4c719c2c1060538c64a98e2f910614ec4a54e2d89ca13ea715c5fd0bcd0de636e86e8859f0b3c2ca84fe86df0dbc01183789c53014c1e2834706e1389e35b87129c4b12342674e23893610842214e218ac237ba70fc6b10db613e42c984349c3b1c44372855c9c371684288805906920dc270cc4a11c2f107c2214e15827a0b9a708c49f1c21384e09e84489c2305bc2414e0f89de00da705ce0b0599383627784ed006d382e2c58cf49c1310842404e0782de381621384829bdb123c6f64d459a8a0cb2701c1b70356036a700c127088537fe37287109bfb0c341964dfb8bb2161467a4df98e160afc67282fe9bef34fc2de4df5857e0bfa6f9c1cd047d37be048808f1bdd37c669f8cf49bdf139c2ae4ded883a11da6f5c0610d4234bc6838d31001e080a6f4c09301da036a6f3c01f03e5379602a81f89bc7187434d4de1844a377e1a283911bbb0df46edcd8100e918260cc80fb0c1137662d981f8897f12fc6ebc427090137560c681329ba7109c24c84b10901198e12486629ba3065419a81be9b9f03f415a4dcd807e01d26e5c4a90bcd372625c84e09b8f1a8c1bd4dc59aa60dc26e1c1811b860cfc2f34dc3999a0ae415d80d9015610521e7c263079d370614580f9066a0ac26c8c1c31b2235726dfc0fd0571068603381a101b536f62fb84b90be136ee6a8809e9b7312343024db7851a0ad26c2c0671b0936d61dd809e9b670cd46d8c28b0d5d36be13f8d309b5b17e42f74dab894e179a6d4c2f7031205926d3c2c1061133660d28cd89b4b354c1ba4da385be169a66cc29919b1368615f82fa9b3f34dc30682fa9b3b346469d4019826618fc00c468981da1a22132c2650bcd366e313862f0c221a8c03a800906f535ae3138d6a9b33341c10047178e2e18c26cbc50b03f50be617c85989b2b07440fd4d099a1234ea6c9c61500e936463088d190401363e0258d16879f0f3c0564d8d99ba13fa6bfc50d06e935ee35f84709ae704342d34d6f8a1a07d26b1c0f1079a02b2331c273038a198c1194d53869634ae1a485a6996b062c3134b3b8bea335238cc5f7097217b238bc63902651c5624886d48e1f03cc0ad80491a2d0aa60708043049e0aa2344c4170d12104a386c10502710aa604582a88c47022c31141538116054a32dc0610cb51c260488d628e0f0f7c6bf45ff80c617fa118c08f04611bfe1408d2a8df3022c6a946f58a5a2cea379c3d91add1bb60458d7287270e541c9407580ba01d2038c05d00e101de02e807680e70174039407980ba01e22adc5cf0ab515762e7855c8ab3173c2ac45578b9e155a23cc5d108f111d62e8847488e3174423844fd8b5613f227fc5ab09fd059604681648403018410040a181160282051c08b014508ce047823282cf02340b3437f80c60dfa1bec06306f90276045809c875b02441d6437b80c60dea1c1c06307050e060318380840f0184103420380c2080a102c061040904e602f8138826b017c09a413780be04da1d5c0910755027e045809e859f16bc16742cd8b5e0b32168c5af05a110e62d68438887b16b421e443b8b5a10ea21bc5ad086d0b2e2d782ca8b7f16a42df42fb8ba60bea23bc5d108ed11ce2e884728dd7174465a42ff8ba60bfa17ec5d305f9170e2d485c2886b16b421a45018b56140227cc5ab09f113ee2d584fa80ff019c03f46dd8dfe1b7236ac70f0e19199e38786668d771be435d46358df218d2313c7070c4d1a5e38386ec8d2b1a5c34a46838d2e1a0a33dc6970cf519ae34b866a8da71b5436946c58daa1b1235bc6d50d6d1b9637a86ea8d4f1bd435346df8dea1b7a366c7190dc91a2e34586cc8d7b1a2c35e46cb8d961bca328c6cb0ca1180638486008c9f1c2432745d98e2e1762389c7150bb1) (ReplayFast.packedGroup 6 0x3940348c0716ee00fc12786ed1aa201c264dc29b04323c625dec61d013d0f262fb838501a6030464f8ab7072a326c1e48bbc984f135c6138c491d6f05747858f08888300a400d84411933128c1b84c4980ca2cbc59983871661309e1c280d30182104c0bf8e59070a2f061e58d7f09a90f26014801b079211041b84bbd8bce2ee61e584128cc305bc3304bb7891e3ada5dac02900360dd42b6837095c72b8c614417f82fe1f8a5d6c58b05992e9e0348c4b1e2a312256fcc27072a309256ecadd072a0e5c6504add99320e6464e44d789ae019456e8adf176e2ed256fc4d7177213645ff44d795be0e441c78bc315be05fc1c284d70cca0e2c5d686b5174d2eb60348bad15c7085439b44d7870a2b7c1c7838b178238645de8d7f0052006c26b4adf80ca2b8c79183850cca2b7a791c0651e71135e26b8f23198a0dc279cc4d915bf2b841c38ade9e4f1a7c697863f1a620034099417f899205fa15dc4e70ac213ea0bfc2bb070a034c060841702fd2cae275851096371684225473396562c6a0bfc17f1e3e01947938b428da3034406085510ade0ad215dc6d10a5a05fc399838f05763cde2e187030da6134279ac28102610aee399838f0da20aec0bf83851e3e034c0608069004e105c6278f33185208543a24f338a1a3792399cf1f1e4e05fc1c287329e4f11742288f0b0f8d1cce06980c11e4d1b460bf838501a60304368873307323c9e20b8c988e670e1406980c1082e3272368c38f072205fc1c280d30182105c65442bb82fe0e1406980c105761b441c88417177d1b460bf838501a6030436842bb82fe0e1406980c105761b4620b8bb4894f129c70b42bb82fe0e141c7866505761b4478f85508da301a45d6852d1e3e0d9c2868ba7042a1d1439985c3092a1b4215dc38f070a19940348bad0e6a2e9c10a82ba9aff00a400d85b50b660dd25ffc3850cc91cd6014801b1afd0aee15d873482ff0194793817f165e0e5464046b58a1a364a0bfcf31072e0e541fb838517fe050c79a8f1f019e03040df817f067a3cdc79985b50d6a179a79bc5b30bce15b43d54f3597fe3cc41ca8f2700ce3cd40a28bdc9e6b3c9c7988bb7872a2eda35ac55f0ffa20143f684e70d6a170a799c02900360dd25ffcf311e4e0fdc1fd83850052006c7998f0b06ea0e5c1ca8ca10a1a01a40338bdd18962edc613803d0202357430886130c721874099818717fe05d404f8b8e8e3f085438f4f3382ba1caa798c3f71e3e3cc422e845108be1ec43e3872f094e057470b4f319e4e019459e4f279e3e0e1c1c488050b861c0c3698f311e4e1f02303c60707053cc61fb87ab1e623c7c1c283670aa13cc61c48387071601945a343ab868a0eaa688c1871a213cbe37d8f2d8ce60b2a795c1e91a6d3b3676685c29e5307ac2b485009e4f124c2674ddd802e001c6ee4f258c221a641bd4de39bc6027a791c029003614241ba4f218ade179a78fccf9019e3c6c78ec0c1037d3c6e1798b3a9e3301a40328b131e2f301c10f8c309e2b01a40328387072a2c4a619c067089530260348065162a302410f8c329e27084c10a8b289e233b141654f0f95ae051c5724f0d95d2051c56d4b9b80d2019c0328f0d15ce052c5cd4f0d80d201940a4814715b12f16034806700ca2bec0a48bc49e17019c73a4f09804a006c0964b2b84262caa783c5e71e0b12a425583709e07034406082b89e03127c2f34eff9d5a19f277ec06900ce0c7c16082ec9df7086410a8c149de7086438f4ef180d23b6a6c9c01b004e07e2332c0d30182105a2ffc5ff0405198616083048c9b0a0c101464b87fa364c3564621878a0ed20b2c47b19fd004e17b824b0c42059400280130cc11886326864b0cca188411880070139198613986608e1b061c3864eef88520d3c2d34d4580ae0e8c1b94979831a04e225fc49d075e12fa3bdcd450b850bee2db8dbd0e320a6417d87d312f21dfc3bd8ef08fa70c7c6de440b89c2396465942fb8b6e0bec51882fb1b7a1c6414c857b0ffa200470142fb894a1c6425c85f705f60fb427042fb9dea36f42c585a90b0a0c3477982fb1df21c642ba84b90bee102c00e802f0e9e1f5c77787af09c215c420383750b66179a205c5f71b7a12e438c82991df20c9c779840b09c236f438c82990b5215d43e980fb01b51f4e3d58eef0fa5102e270840b1cb2036a77cc71909323a1477c4ef38e3236f42db848b1dea3bcc75dcebb0e323be66e983f11b7a1c6414c8ef7897239647014ef58972107c2234ef385323bcc24787c50f823bc44fe4ef38532284c3e987d71de315ec7014eef8b0a161c1d385630dcb1c4437285568d871b943614eed80d2084401680da8d6b1bec36d84f889ff107c2d3443980920212167c2cf0872164c2cb84ff1d8a0b32167c6b50d721b7c33d82ce9dd7139c27c4eb18b12162c7584ee9862e3a8a773c427089d3b960cb8e429dc715c4055826a9dc30d4c1b280369dbf16bc7604edd8bfa171a76dc4eb0a4d3b663028cf10595166627285ab0b313b5e04c8095093e121276ace45099d3b4e35b84349da3024c015801d012a04b40c14ecf89560f4a3d4c56b0f513b3637d86730cf93b2e166867b0e0a33d23a5c5630e953b26049809704d6099c2b78e969d8f13ec762c6df0ced3b0e3a1853b0fe13b0633a8d369d7f19cc69b4ebd89ce13ea75dc099012a))) (q (ReplayFast.packedGroup 6 0x276e0b784830b4a0c224d9c08d011e37d23a0c7ff0e821d823f4c3f30526036a3dcc7b91606086460c47b98426085459247418b5e1ee42e7855f0e9a1c44045808f0cd2094c0f287408f73173c2af856f0fde37fc6f747a385820b923c6c3170bdd1e1e29981e70ad238b23acc031003e07e23a2c5a505d11cde1f88735852615fa2ffcddd0bfd1c6e21384c1088d1c5e2608e048def17dc2f846f5990e323c2aa8c5e8daf1b5c516856713bd1b5e2b1856113b51b46275852487930f2437a40f581ea0ae21c9c3c9168a0e4c5a343c987922b7235ac9b71cba26ca038c03b00e1059608a81648d13070c14082008ccb09542868653839a07da326c421090518d62d38d5309ab13cc01b44d183a6334a038c0df1c8e01c223fc11508fe33fa253cf17043218d21fcc28904210206026839f010106f62b384f882ff1474326402580ce0e140bf8025037a0fe41c7838b17c6199403381bd004a05fc1fc838f07162f8c62484d917cd0fe6033806502320e14577838715da2ee41fc8e5900ce019451d84d48883123c20e84348823123c20e82b087f7391426942b18d6210d20dec17f004a01a4158838f071605141fd84110882313c25381bd1e0631d4072821904ea1ad46c88c28894f0094158838b071e10440bf8653094e2bdc63a44a780d2313c0a28ef288232cdc1fdcc49004a0fec208838505620e3c6bf817f028a0e2c080865300d23c7c26886d70d2a2ffc2208c4f0d121e3425386d118ea1bdc30886391baa0cb2344c069189e0ce463a82190e89129e014801b1e09104678f87e887f70e1406980c1082e0ac4012839107160e3c1c28067088211342568f0b1e6e01a4627873515c50ac60bf811905620fec1fcc3850052006c1fc8f0b06e10fee15883fb02fe051c1c28c990822129c2fd8dc8894f06cc3974411856205fc0a3811908ae38640d9872287f705fc1588119166e0e1406980c108220fe62538f1f0f72114422b87e885630e141588653004a2cf42208065168605fc080868907b21c6c1fc81190e2e2b141fd8a4b00d22c5c1c2805b1a1e063c0c38f311e3e2be43c387e902ee1b443ac87371652084c65643fb80d2019458b80d104ea334459443f980ca292c1fd83f901c603a43d18ad5165212ac1e88f228e2f01945628a4b00d22c5c02d830d0502063438b8d0f07f60fe407487a3165212ac7914ac58116023456a817515f11c6e0348065162e016c19c833316522ce413a80e9031a343c177871a8d1301940bf81431496194c08c8385019e0304014801b0d1206fc19e83331e0e1c5e1c2806900ce17945da84430b4a0bb2344c385056332640bf81190562385c5da42b180ca292c15885e68ca72cf45624399820204ca012c02507320e143298b370cc90e66012817f02320e1406980c100ce00a400d8af70e2e394c6378395073231b46388b770d122e0406f806918620eec56f86131aba1ad460b4adf81be00f45de4717870a35fc0bf802501ca2cfc0a2871715d61a245d3821904ea1ad46c88ade95d70e1406980c115d62b7458f8ccd08211c5e59f814501ca04641c280d3018201a402d871715ba2e2c5c78b910732313464b82750dee1844309861d1b6a2da46514b91828a039406980c100d2016c6258c9504ea1bdc30886130c3a36d45b48c9e971f00a400d8b8d8782331c711837097172e4c1cc8b8e8e2f2cfc0a280e515ee00f41c28717174e086437b86130c3a193c35a8adf17162e341ca8b8e9717070c014801b013e093c1dd81ed09ee0dca38bc11901a60304014801b0e2e2dde2088e1906e11c5e5bb86b50e2d2dde1e083bb028a039401e80710c22184c30e86b516ee09d404f85cb00b62e445c58b69831e39b259fc0e5007a0e1403480670036009c5e78bdd04320e540a5839917b601c45ef86130c3a1a245b48c0707760284123824f1e122f22344cd7f01a61a2259ecbff166f136472c4b1f870a2ee456e4af786723c0a575c3cd15b92b4e30e809c8e2f326c78c8635842a305a012c06502fe2cbc0128b3c8563136c72c4025870a0094218802900360dc45da845708a212ac0328a470bce0cf462480cf0182019459f84db037e3c6c3f4402582323cec032806715d6051c0128ad302320ac2318c4a91c2d0ac60c08e170f810096032806715d604040128af7030e1c5c79c4025808201940338aeb02020344067802519fe047c31886350c72187c6ea8133166e02c4180809d163e091c12582b116453cee0338e23089a12c478f87b98f7211743e34f398082047a64cc0290036128464c4f3380d2149a380c24f01411a2e38085c2895f12bc34586428da31b44791cf031e2b0cec2f34f098a1a07da75bc67b05a133ee70c841698ff1694227417f82fe31262568e58984f16fc67d82cc984b039410c82750c4e38f4308800500e12b1662486538ca60e3c38fc38b1911194e64084d7872a31fa220c06507921bd4220838716890f261c783c88883019437a8b4687930e2c1c88ca882ff0e1426b817f088205fc61383c9070a35fc2fb8653070a2ee42f34653871e0e2c1c28ac50bce3c2c5da43c989ae309c033802707922b745d38653072a31fc5ed8f33029230940ae871e8ca73adc640427b84f6194a603c0d30182104a5dcc0d301822ee25e0c2151b210f26060838501a6104c0bf84d7184e2f041e44b779936) (q (ReplayFast.packedGroup 6 0x27fa4e1c4ad089926fe3c289c4924f27244df48d788ba2692461c8c30ad6158c47348c39386159446b48bd917a249c4614f9993b2214c5058cb7144d3e5e0c180ed01593e5609e82ec9f27008401a83709f2316147c24f8f8d621b547c6c58f08693e2e2e885cf140d27061d38476937f270424a848d137d27064e0849113c93e262088f4a9f0f37c47c2c5891c8d3a662d98e989333266424a89a09f0737ec33d82cb0b22162c6f84f819f02158c2b288da9f0327542b588f695df130457744d186ba13424d8c9b110853dfe229845708b620f27a1c9ff0aca23a2268cf430bf215b42558e8906d60d5c26849e98ba2173c4f444d19eae134409e82f49efb22ac29f89ae9ef7110449e49b188aa11644d842c7858e0c0a7bcc48f1411218e249848f1415214e505841d13e9210e431884308a2214a744c093013202fc0668e8889a30c7c3d1806909a23dde16483029eeb12344f64f73812a00b47824f718b521b527b7c3b51edb0fbc1f88eca927717442e7893a9ecf220c29f891c9ecb14dc4a74b818b522e02493c56b124d248e24a848d12451e167b2836d06c20d642548cf7083e3d443c28f61012a3d8c18a8f6a8f0b16cc06987850bf20c546d685e70a123d9a7b5c305060e025c1644f69812a025c1834f6781a23bc42bf4f6586520db41ac8cf71ec6107c7a88f0b1ec13d8e05f80c9037d3d86164803702d63c12164c2c7059200da7afc0950126060a7aec4ef03b933ce183809719e5330e4ca898b1986260a66dc5af19b53d6e0c180ed037d285e2e885cf142d37ee3828dfa847f0a1c11f4cf38bf20c5467983071eb30a4c2f74f5785820c7c78382ec9eab1c2c35f8cb69ea70d1c1d94f518b660b1c27785a69e9f04645ee49019202158c2b288dc9e9b28542b288ee93c328d42b2890491bf27842b1856511bd2786481856b13c13d2e4808563139d3d260f282ca9e8f159447c4f45852e149a7a1c5b31e8315b46624f3f83a207ca66fc5af19bd3cf60b18f3b85820c7c1824f3985820c7c1814e698ba239a266fc6d50d1e0cba4efc1eb19bd24064ef856b12013cde1a383b69d9717d42f64a2d945a15a44804bdd97ba16142c88eca9e5b32f437d85951e593cc62c58f109e5f159c38949cd892a12344e64f239d8a38b24e5c495091a272a43bc1eb03d221da78ccf19092212344ec4f19941612544e84f1789e6169a784c1eb03d221f249cc925092224e2783c4d1060537de2d08df69e0b0c241828291047d2f762d48bdc9de716a46f849d393a612445024df7841a14aa67ac5a91bed106620c8cf49dd70b0427f4dff80ae0dca5eecdff0c0a162c5ee48a983ca22a2727ce4f15ed3b660f388809d8f3b1c168431d85820c741814ed385460caa75cc5b10582169a72dc5611cb63baa75bc29b065d3ac676986e090e707ac0f4887299bb33747754ead823610da72fc67b1cbd3a8e2478493140d3a1e22884349cff1b743484e6f80b20dd2736c5650e2539a620e8e469cbf162c1654e5d891e124c49c49c9891e125c24989c89cb3046c5d34e578b361492729c5af1db134e627285b71a71250622989409c1f14441b58e0e9c9f3b141684e478b5a39fa722c539166d276e24f89da9c6f3adc2ec48bd8aca158c45e4e2b87e2036a713c2c106260c1270ec453174f3ac45d346798cf219ec35b85d90b1e10ea703c31f0be12e465c8843a9bff16bc6f84df9858238e26fac04d074537be2b086d49bc3173c27385611bbb337427d46e58b9e139c2b086e4915f14fc29a88ae9bab14e448e483f907e26ac231885a907f1174230883e9ba300cc1dc4db58b5216ac4a64d918bea17c23c2c0250f0935fe14382449abb00c4019824501b20ee269fc67f195b058c6fa40238066008c09644098812036a014c0291959343e2d885fb0bcd170608d85c099a704f42264cd1834e036a656c0d30771327e1a783b899330c7c2f94bcf8bf217b2562c5d30b5e3a1a2c1c6b70dc116061f88293193111de56285810b0615743618476958b1c2c5e786bf1589326e0ed81cd0a2132661228035077132562298457135d31be2d08446974f33d437d86730d622e9a636c597086d313607d841698973cbc2e14c49862a3a8a5d6c6d50c0a1bec6788bad0b7d30c6713843a879310ac2d3439387920e4a614c05903f1306671b832e982f008c0fc4c07804e03441224bff8b6238aa5f3c0d5037d18366fa860d1a6d2f8e33d82cc97bb33c41664bdb8b5216b449b4bcf8b9e38724dbc45108a626da5e4c28705712ef637d85bc887b10f475682d0971716ac5c54bb983a60a3c1224bb58ac227e25c5c5cf0ac22e2a5d3c4371723165c1664b8f8ba637e25c5c4e71c392e0669f85c28ffb1ff42b087ec921b174c2e7890c96ef252c2b089508c97039c325401384ee004a3bdc4610ef52da61ef8de08c4701843114b45884e384a59fc0e71c9d1c1e0738706967b03e46e8470180861c0259cc48f1d712cde2b08eea89ff16d427f4b2587ca39ba58fc52f1cbd2c0e1458e68846309f411846f980761be251dc49f1475199602c866495f30a346684af78ac2395a577c49f1c0d0f3e07883ce8ddb037c376478d8bf21e320b2c19f02c92bb62fa85c695d717ec66a474b8ad61d2a571c5f50bdd2b7e24684950f3d2b7606c83b295ab14742ff4ac58b2611da51dc16f0909) (ReplayFast.packedGroup 6 0x358e6348c2104923172687c2d70895268616189a099bf014c6b14cd199ee0bd2612c4271309279e66889e693430b1401b483d852e084241dc83d107611844d0483d88b6114c41e406180c230924d8c1991eb5269e6208c21042a2cca421c9b11086269c4fa4cd1843e084c5884ba7966a31ac10c8c4497233b84088c42b02212e3e2548caf006e04942214af781563b3a51dc13d05d528762238a0d8b4a0b92505c5af171d279e6178efb1641279602b812c93ab129468749d1821635ca4dfc0c701ae06fa0d7c1af19a124ce4998c2f043a2c824c2c49f09011e164df84930f0904462d381110895252621784829287050422749338436089458848fb92520fdc48e48d1885a0eca259c1eb1d8d08ee160816f06123c1447d823b09652066468845708b62062468c8d108c6206a47dc1ab029d1bae20e848f0dd523de1d18df51a2d239e297894e91c7093c03848c18b6a053c1608e19083e05cc739489d89c212f4701455789ce155a298c5311465219629c853b1129217e2478e6890b727ac24889c490a714ec448484f8bee3722425c90503d6254a40ec7d3029d1eee25c8e068dd73e7438546cd8bf61512259cf73029e05bc78281b7004e036c1d784b314751b0e361848f0922271a361c9ed092e2742191c32302d20c12190c3211eb20c0a359c4a90885053e160814e8b830af466d44758aae1b0c23a45598922275226ac5cf09223d52268cf3109f511ce27884d487f7114c49a43a98d1613ea0edc4931139053e0a78efd09fe16d47b98f390c62076c0958d531ec10a9618f8f06853f05bc713414f8d6613440a788f30dd627bc49f8a1d0aca173c2d48aef140a123c20e831f1e763ce47a581630456216c23985870b81053e42786eb0d6613440a7849308a60a7c4608ba702363d2c410429f8dd61344359814f08a6124c577829f12922e9c08d8f4b10c90a7e7dc8453092616a42b286d50e161bec366831f1e763d5c79c8f0702c60b741158df10b86161c2c485b70a5a156423985750a5228320a7c14f15de3ef20a7c8e313ee15942e789850f7a1eec2d48e6d0c0a1b5432286d30dfa1a3c57789e71e763d5c79c8163025e08ac23b83a707523d2c4258cdf08c20fec19682a5053e133c0a785c303220e5c6b546eb8d6613447a88a2e8d67207457786b31f1616ac37588f7117e23b42b0848f0e26181435b8cf11722046c7a5881e8dd715a4359881d0dd62bbc7c585ab10a6250c75181eb1f06116c7a5885e90a73de42b48af6903b1acc4f946eb95de1acc7c58f5113ea282c4298863063e3d4451388fb09ce15842d58f3b1e72058c11584739cda1c2c36286cd08e63f242ac46b395de134437586b311ce114c24988c5174e046c40e8a2d11e120767a5881c91e3114c2498e6891cf1bac3598453092616ac2b4831f11e23ce411588e712a1240e2d1852491e307ac7c146b38dd6124c57785ab1ea2285c49988c7120623c42b086050d6621547a5882492673d445778a170dd6124c2d5856912661814359895310aa3d2c43849339ea22bbc50c48e78ad2114c24985ab0b9e1c2c3668fc10aea17cc2568ed48d171b7c34546eb95de1bac76c484f9892131418a89e502d2025471a8efd1f4635ea375c31f11d23e1c4f488e70b563d2c79d8f3902c608ac38586cd0dd615d47e08933109e07ac2308f828dd716ac38986c50be612b44f586eb0b1237c47e5c46110a132ee65d85c29f9312b42ba85f29db33d4450148e78ad215844734ebd8456094265dccbb1d7935ee0da80da8db335ec36c4af78b561c4436f8af703d63b62783c2c11e0e1e8a7e3c899092222927e2c52d0b8d3f0e249893499bf337c4974c6d88aa046c3028cdb0d6631b25eac14517a928b651685650ac223f27e0c4e70ab139ce7398f049e530bcc66a4cdd8b9e3372335c1eb1e52094c33586e29ea316c47a84fbf89263e1a7dec493091a279a406c1e710193eee22884409e233c4475e4fb98ba2173c5074e9d8e22139c74e4fb78ba2173c50a4fb58bea2b8c7d9c3f30be13ec6010803102591026262844c8807100c2044faf8a5a2bb27d6c0f3010d37862d58de08b0711042c18500809f013c0964fab80b207ca7d4c54715d939b62e78e6c934f117c4d34fa788b224627d2c575095a3b2a7d1c2931b593e8601287969f3f0fbc1da4f9d8d7e11ca7cdcf971d5f014c0c14b3982363abc59c44d189a216cc7a84f9985e60e827c3c48d13d53d462fa82c1063e3d5c79c8e0715c633ac22285a6937f26fc4f94f3d841a149a679c495092624824f2c31519e526fe24b89d689a313440b782c11e0a109c7a8486f884e169a423c3ef07651e1624a89c489a3211c49e884712a6134442389450f0a3e6c49a485582362ce2423c4d110aa286450b88df0b5e1e1449387130d8a26fc20e89e510de3cf422a8f3b02c632dc7a588469e7b1e144938a170b5e237c38986c51e7a3e62437ca2708aa21bc7a5c13d1ead27964df8785124e237c73449bf8f0a280a42ac4d1137e1e14493885513ca114c7a585af0f0a249c50a85cf1f0d27963c289ea90ab1e144f28f57027a21544e4c45b1cb126fe26889bf13923e6e3c289271202114c7344f8185de38524e4ca251f0210742e885af0f0a249c38986c513ae3cf465b49c1895a17c24dfc9bf0f0a230c2e889271e763ce40b1822b1382)))) (q (q (ReplayFast.packedGroup 6 0x3ba23d0c7cb0f4a12343d047cb892212543e547a9857e2ce23a5c7a90e962372746ce8d1dbb202480e8edd0a5a3d8c2e383a10bbe05747af50218126025c2ee826ca03f09f471e501d8a5a3fb440447c9892e12443e4501b862e36f2372c5ab0dc933162b88cc49f1707e41334edd8a5a3b72601c21d044a088c6014e898956396e2b6835d1d111f6e04980970ade09aa3e4c7db0f91369e04b80951b4d383e3a78801045e1dfa3edceab0fb535862b68e0e97c72cdc72d86e30b162f8a603c26d04de301c6bc4a078bae273629d8f8a8ab327342ac8a06986713042f648f394a223cc563493f9aa21bb2479c38b1571239e473894a8347068c43448bf820204d2454c3d90701068e09e81a29103220449f81e7117d21de43b88a911e527ee2ca82ca91c316cc2d8854a90d3167422541a3834610360798a6e834716c4206814b14860bd419c81a310d2116c23085b30b6a06e44f7889f125a07a480d48698296051c2d985b10b6a30cc6b088a3126e27ec0f488e1036a21a419c8a6f203728f40fa805903f200d40e68ee306ed29be0268d1691c316c417a8a6f11c2290a619c5b103720bd45568a43036e0202434caad148606d4040440d881a16c4438440d8b6a2144229886110d210346194f9d9b023f8270fc5691c3d30ce2f18dbd0e32213c14c8c331f3927c62f185db13e2036a80bc1c304ea080a80ac3c506ed378e0718fe1077a378a809c4e51d3d337607c826e9443158466e49b793f626dc5104f4588ae3d124d5c9ab136e268a7a2c45d13dd35862d884550236251a619c59d1ac127c625b840a909b27c4230884c90bb114c22d885c929b114c22d886090d304642f18f5e881b167461941a3a026068c434845b1026167422580670232178c7af852d0b6616c4206900290d3068c2d888b8881b166c2ce840d088d068e80985b30b62068c29d87f51c62046c43847f58b3a18aa0d1d0130b6616c40d18457145d068e809852d0b66166c2d8859d034625343f987f5023621a42239019081b149429383f3052e06ba0d1d01308a616cc4da859d088e112c0d1852d0b66166c80a840d07d6405c7a290198b6616c4801440d881a287a80bc0670232178c7af80daa02b0e8c6fa8ceca02716cc2da901313f216c42da853b1405404e2da88a088eb158c1d3849108e9372e2da8dca9c3f07ac2684bbd9c3e2ef2808c23906113d167a28524a01f015c70b4f8b83d213427acc56f0a2130de7ac8036981b0fcc7c54b0b898e17c21a6c42706991cce6068733161530366068219042a3072606cc0d043e30da5f5c18703162faa36cc48f083a139c0de83a70db1403602b8e18a017025c1498f9c840b0a041024ad587ca2b52804c0df00e93ece7d9857ea00f0a4c122500581f61382801c52f200622e243ec8b3110a07ac43e4a2b83ca079c4a6452f945622c429788b4945714dc29d8a2aa00728bc2998a32a00314f45174fff83ae08427fec02f06e53fee01d809c9bcb07446f24ff987de11f41da4ff7868a0f7c1be4ff5807601ca7f9c3e91ea53fc66bc8e349e5b023c0468b6c91c303cc0ca81be80930124096465b8022005c32d4847868e211a24cc499096a120a378c49b0e2d1346378858709a11bc679685be83f7016437881fa89e313c4293434f8b42120c243834f108d207e1f783b09037238440f845310352386230845b11c110ae215844a9fdf01645be4fed8bf6171a612c4c118493a762d58e9c9fd7147428b8c829fd322dc2b1889a9fcf18242234fe5846e053a693c193012a03ec69341818302179a6b3c05d1acd1cc604b809304ce1cc27f1c097051e036a7f0c3df068a0dea7efc18f0271193624d864c93830c344e04fdd81ca01d27edc4931c393f6615f82fc8833124c22984189faf019c7eac4270982113a2abc5610aad38062548e009f8315847e0470181c21c027e6c5f51f99256e24c895a9293127c4a44f318ade3cc26dac5af1b693f4e2fd8f289a170a146854dc381e2370a793c05f1e4d34b669682049a2302346884c19983219f27e8c2af055a036a7e7c4910c093f362f682990be13f2667489e49f5715f42f74fa380ae0dc27cec0fb1a693e2e1468e6486370c6c18c80da9f1314fc45b4f87946a158c4f14f7984de09b415682449ee704fc58d4f6b827e112a7b0c13f05d13d664d083c8927316941734117859200dc090816b0856045a491c9231271004e07080129eaf144427683708e4b1c9422e84610e411c9639284630f21381624f8e0493371bec7c488c293332664249849713353d56210842519fd3d462548f5f024e3d8a798c4ef03de1442783c10d0305326e64d824497cf03145f34e6d832633fa702ce85130a00da62bc03702d63daa4b4c4ed1a5507ce0f981cb19f90946117825092b712c4702495992b225a4248895a92b3123424a8958982308ac6d04b83812a025c1844b7d813239b25b8cb7118ae2e0c1268c1a96e32dc4124824f16f92dc65b8824b18213bee1728f9505e93b664d0886e929305b44a44ec7839a090a751c1cf1f5539ce0ce8cfe9bcf00c46f34e6d868e00da418c453106139a6148824484671554119434d869a0ec25edc5af17b5380e14a8210930b127c217816d130a37c64238486930b127c4c28483076605b46704dc99342169a6b9c03d00e5279e4f38aff1df630126b5c1e51a6d) (q (ReplayFast.packedGroup 6 0x1b403c80751caa00e401f8b4f05ae0e6c2868cfb1b4939063778acf01f60fb400880970526402c6c2802516b6395403c8d811fc237de7468b5c9bd72d941f68a5501fa0a341cd84131b9e2d5c07e8dbf1e2a15c415a4dcf8826128c20b431196b20ca418843819caa2d2c0358b2516b60e4405980b1204a1a741c080690a322d42592cacf03aa2d541468289050e2d9c5a88b530a2e087413d865d0d462d6c1c88b248d3b004406e813716be0adc0ea8b550d3a2d9c06d8b5b07d235a41a28b5c9b631a647f04d698722133269dc0fd0d3934d628e80f70cb737ac32d83829a6704fc2154007800e01d2685c2190dfe001e003820099c704e46718fe0999f148c2d34b4d831e06445a58e8316b1223e26583db111d2be62a5900316c9203e1618df71e2d1f161f28b5a8f3b0a3406d82b907e63ba20c9c19300e5055e5ac819116c603e45ac818d169606245a6810f0022055c19c82d7037e0c0c2588cfe8dff08647ee417f96a2070c5ad817f0cba1a8c1f2851d0702332c3658b5e8d3b0a3469a462f85ba3952314c62903222d6480a8db08c530e2c09b83e500c609fc0478d330c4e18bc31f86110d461a74314851d16a239e45a7803f00ea40b45a5879d1fbd18a6047827f07ca018c09b86288d3b018c09b862f0d4635a2119c27f04651a26289868916a20a2415c82b50f8a15bc2a582f116ad1a26289851d16ce0fcc32bc28d0afd190657c8b5684ab39ec5a84193872a2d8209bc0e71e9500465ad903b026e2d7c1ec801116a21bbc0c98197159e2d345ac80e70dfd061628c8b5a826f40f409b819716b104de81d9039030a04dc0088b5101aa1904683825504323fcc5aa425580222d440c280d51e6a1a2469d80e5169e2d4c5aa82551b9d0e360ec824486170f0420941d581ca3d2a008ced50dde2d2c5679039002101b61c78b5a8023065c5ac819916c6064c5a68011071a2d9c68e83e7050a190434e865701ca342a008c19716b2064c5a6801101ae035406780c903aa074c5a9830b05ee06bc40740118dde2b3c81c818501aa2b3c0088e711cf62d3c81b8b53043e408c5b3808f04fe2d545a5806d1b7e2d7c81480e70326390471e4011a076333c5b2852116ce2d6c1f28011159d01b65678b57043e0ce45aa401196b62d9c2898185026e190c3518381070601b400880151c7a0a148194ccf959e030c06a822516ae333c5aa503d99962b3a1c6cb61071a06645b1438d96b60f8c1c6903b82822d2a81bcb4f044640dc5b2438d830a035410885130a422d6c5b28137071a190c3518380a073065472a4d0b9a162d5281bc0d701aa40d6290857e8d3b041404681850d3940c615b90312067086c5ac503184ee0a145aa8b6701fa0fb46bb4d698a2635a2817c18d04f940b673c9023169d40ae1a2837c855709cc12482aaa0530f645ad502784362d42812c69f0c7e04da13ec08f04fa34c2811c21516ae0b745a84e3b9aa638ea6ccc213038609d41f88b5d0d9636647f0501f96aa087c07482791cf60aac1248b52a03b03cc7288acf0d96087c01f8f26a02b0cc45ab4d999b321a827f9c6af1eff0ce45ab4f4b8dde2b3a793c0e700e91bbe0268cd716ad1b2e1c38b608c5b3b045a880e90dde34bc36583e500c63b0c2898e7b1ce22d4c14a862d16b2063476ecb4b1dab0b745ab4ec387160f941c0421b85b22d5a07bc21b042608645b28b4f159e3b0407b8b5e9d833a3c5678d8316ad3a3e074828304320e2c56a4e8d87823fca741c2db16ad383e5a58e55026135965ac82e31695315613c851507120f641c086a10d9615e2601cd2f07012f76567896b871e2d82424c5cf12d5210e421883b90763dfc231845d1091239647a845311c92e9e4d082e692d717442e9896a80ff01fc43fc87f15552ce62d986c895ff023c80f4afb80b20dda533c0df1d0522b602985b30b6a0d1c80a488f81ce0e542008d6500e521fe0d18a648fcf07a445647db8346299a1ffc62507fd1f1673d8e7904d91ea617a82e68f4b38f4793879d802a0dea10bc2171846311410a8b34842f1e7410e821715fd1e76602822316211d3e4998ba68e67085c10e8b0c8d731ccc3a78c030d721ccc3a78c0315f91dfe43f8873111d1d3e39982210446085c58746b984362bea26ac04d01051226010803506e910de2b184d4856f3b747618489086e032c05f80990126025c3ce86b910021d3c1d38f4b1c1e2dec3b1877f049e31540d882b68eff1e7421b86b909123d2c3bf84911d1e174476e85a91d811ae63d7835d0d711e763ce80cb017e0ae43ed479d836210da35cc7990d723b72244c099012a12243eb474b9daa1254249879c8e5b174c2e78778886f3b743a5843706ba1e6435cc53f0e8510de3a58edd0fe214e43cc843706b61f1221bcedd0ec61cb474987d7091e116c20e811b086e1ae433d867d0f491dce2528d8a8e971d8c3a584a50ee604647af47739d261dcc3d787d7092217443f8856719b60afc3d2cda70efd1dce74987d70f5e1cb424888011dba158c5ee845b08c61f141b087988ed71dcc3b583a70ef11d2e3a58e8d0fe11d2e06480bf037e1d2c3b18e930f4a024c04b856f04d60cfc6e5877f0e5a1f5c3f387a90f891e9606480bf037e0254713474b829e1d2c74987a11dba032405f81bf0f961e943f347cb8ba2174c3b947a58e5a16a42308ed5095a) (ReplayFast.packedGroup 6 0x295401c8b63088a2d841c78d9d169e00440e88e3a807309d43778acf0432001c1f18e510d96095468580091b8e1972003c00716b5004616b8b56800f001c05d8010800f00e45a8800716be01b409b82750dde2b3c10c81d512d617fa036c51d00d9004603c806701ee0f7c0088b5c81ef001c5af813700722d4413a86ef159e08640ea865b1a6a01b628c806d16cd00460038b5f0dde2b3c0088d2912d6001c5af813700722d4413a86ef159e08640ea8ad516ce01b4149851916a609ec32e8d190d4618441bf80090dfd01e60038b5f026e00e45a882750dde2b3c10c81d5169601e428980f716ce01b429682b70722341c1f18b6302fe2d6466c8b1b1e6505fe10c82050cb2346431f861112f2001437f40f7826e00e45a8827503aa03da03cc13700722d4413a81d500f22d9c07bc3e51a6901e60038b5f026e00e45a882750dde2b3c10c81d500da14641c8870916ba1cdc5a9827b1a32184472a8078800f04dc01c8b5104ea1bbc567821903aa0044747800707160f645b380f716a6025c14980db00ce2d2c0c2871d02fd06160c68b59031e17ac5b1417f80ba366a07bc03916a207241ec86ef159e0e2c09b803916a209d410c82010cba346430886ff0012371a01cc6ef159e04dc0ea803904e20a5c5b3828f16a603dc5af8b5b07ba023c3d28b5681ef00e409b86ef159e03dc0bf822507362d920bfc271052e2d9c1478b5302fe0e140ea86ef159e06140fb861100f218bc5ab41f78d2e15da0c2c2970f8a2d9a0abc03f043e01d430b866f055503de01c828f16a60a5c5b3813703aa1bbc56780f716ca08940ab8b4f0cc605fe2aa8df682af03dc5b280691a66072c7f781370dde2b3c1128039051e2d4c14b8b6716ba15545ad8391112503de5ad86ef159e055c01c829716ce04dc07b8b5682af00e414b828f01b204dc105823316ce2d4c14d855502ae35345a78267049221e20abc6ef159e087c6a68b4e807301a409b81d50dde2b3c02e801100722d7c6948b5d01222d6c0ab83df068a089410f806d169e2d5c5b38e7105b20b7413c851316b22d2c0c6860682af00e45af8069002205fc5b183eb1fc6036c5a982b700da055a0bfc6ef159e25ac1ef809100722d7c034813703aa1bbc567817f00da2d9c13c8d650c06359c289803f1ce22d3a0bfc1370dde2b3c00882b701b60fb45b3851504f22d34384403980d204dc3778acf002200e45b282b7044a0e5c06d8b5b18aa2d9c1f983f116c62d746b28edd19c63f8400286a30c32095201cc1370dde2b3c5ad83d902fe144c2908b6704f2061401c821f169e18b42bc403983aa1bbc56782550072002401f86f3169e1a8428681cb0cde357c0fb41858dde2b3c30886991d8505fe5ad813705361bbc56780111ce22d3c01f821f04aa185c337901f0422344c7764137826e2d520abcb670aaa1cf209bc17f16ca0a0c09b81570736104c6e783cb0501055e0ab817f16ca04dc141818504672d741cd830a830b2d6c0bf813700da2d9c1f28185068a0c441be869b1a460ae41598287048e2d4c0e4823286231bbc5ee41579a8e2d4209bcb5b16be0f643778acf071604dc141818500ba3dfc1888b5305722d5c1458b5902ae300c13e431180223c0c6bc428381b23fca140ca551e2a2d5a12ac38b1e4d06160c28b510502343412a4281830a2d441408db704a90a065ad831102fe06145a882810a262d94344838105062be21eacf9d00e90e065af8385048e05fc5b286ef159e13dc0e1850d169d0c460bf851316ca153c5ad8689050740546c841c3842a070c01f8f2703da194430b428180da09565b3851d16b5061628982891cf239ec0c28b5f1b7e0ad4136856f19f22be20c2c51302fe2d9473d8b53002206145b38b5b0dde2b3c314868916c506161448eed019a01a43ce417f8dde2b3c15b82550a2605fc0c28b511b4a39e45928b4f007e2d6c28a839116ce01d41f886111b622d720c2c18504ab2d5c141825501a2355a12ac6ef159e01a45a8821d00ce0e045ac828104a90a0e15b86ef159e34cc52a8283043a088c5a88b4f16ae072c16a8e3a8507190429682830a520a0c3208b67056e14b40088d7707aa2d6c481869d16be0fa41f5903116ba2d8c3778acf068a35a434f868701220e441448d650c060e0417183110d5d1a7615b8d3314aa04dc34e8b4f1a5b072c71d4283856e0a0c5a88da51cf22d3c592869d16b52c963778acf1daa0e0234ec6ef159e0e4401f83d51bb50a0e3208b67056e1bbc567801105061a7406d8b2516b60f94683469d85061bbc56780d907aa1a745ad8d07872217fa34ec6ef159e34b434e417f8dde2b3c10e822316a239e45a7400796b62d440038b4f1b322d9c747817f159d001e13a81371d822d9c1f88b5d0d961bbc5678fe10d421a8c6838619000d344e5b383f116ba0fcc5b186cb068a0244031813707aa074c5a982731a2635960c781911ac9369600880f91aed367601f80dd00ea087c67dc0f916a909565a5818d1c1d03de1f28b6104f207541c7825516a6023c3d28b5101ee2b523d2cb61071e0b645ac82dd169639540c687a484ab09e40ea82551cf603dc5a84255871e2b5412a406d96ca2d5c6f58b5507da004437780fb159e01b410c8b51052e1484776406d96c207541f68e4100da2d4c3088d9d16a20a5c81a406d8dde2b3c07d83ed14aa))) (q (q (ReplayFast.packedGroup 6 0x84406c81f906ba0eca1eec347009601940e58b7d01322ce44d08b1f06ba1b2207ac04b051203d419c833519da24e4225414797be0b74641413587ba100202fc70f19960e140258b390396019402f8bbf195232740a388bf03f2190c1a9835d0d463f84653809916fa1e1c58f86d115ba084202fc3850396012c03284af07f239ec1088e03107a032c06280d91a2e050c0fc835306ba3b841d980ff00be32946388c6119220f74074818d15fd017e09a83d900be190c31e86a31fc2318c6398c9301d240ba257c3850a2612bc58e86430d4622a258ecb450a461c3c0258b39039601943868d8f028607e445f8b4d174112be5a28523041e144c387838500962ce40e5806519422eec0798d83028e07e41a9835d163a2d346008b25030e347432186a3192e0f5c2574b2581320fc41d88787164912be0808ca1028e019464b84af19460fcc2f581991bd22d2c0718b92895f051c2574b4d86a6025477081151b912c761ae8353028e04bc04b8b1d0f0e3b846e48c9705ce04541eb8cd918022fac65184af88da132c2574b4b915231846488c9707ae2bfa5a2c6d10d93012c3644a559b7e036452a40178bee005a595c05103f1282e2b38a0a964b01a401b8211085e3a6258fc3f1107a0ed42178cce963b0fc41d947e9812e1fa257cc08d19692bde2da8daa95ab07ac76f4acf8bde30342f84a5581fa105a4fdcd3d045127d60f48f2b0a663c8a4e0c4b50ded268e1928faa922f19cc1964827904e245c7d3892c904f209c4158451105124262e885d31211245e22f8455122d264e2d48bac930b03cc2374979803a3ff24b5c5b70a6e16fa481c543165522be4ff856313890cb6367868f065a270426748938ac624a2431c97b0ac6257242ec54b0d71213e7988ee087c3032c4d0884e817b023423683e10179213e68d8ba6909b037c75240178be2005c4274691865a1a3c34886730dfa382a3e2ceff176d1e962588ee6852b168c14a4787858a3b8239eca2908aa280a39bc98f0e6715844c9471d90ce158443641239e16048a094c59f0b4a0e32091c123025200da00bc0fb002d1c262498e8684a31594128469d80621a72009c18900251bfe10c8e6a87570f7c1d542038992080a379c0df1fe91bbe01d900886fb17dc1be46eb893638220cdc08b1e5905c60cd817088ef174423b46cb8ac23c4235ac5af1f051a862d48dfa8cf316b433c469d803e26122c1c5670b0519ae2b4866a8d2f03945b4468d85863c5a257c4af0731015602a868c8d13092c7fd4337866e179a343c2931be519be095812508e5199624a84531779198e2498f850505172629885c88cbb33140a7430b8bf20c2a32cc2111cf213bc2884651839a401a322c7871cfe197a320c20d03b918be2518d8a8c5b15c46e546298ae2179a30bc5b31e41005e1f680168c0f058c4ad4603a00a104c270408782be021a2ffc1e503ce252a2bcc5ab0b5a268a2bbc4f3048914e607c81be852b0b9c17482951ffd0c2e18585f08a63107c70b805706e60d2c22582d709fd14a62ba8c328a3b075c41e44fd8b52350227dc3150616312210dc30d0be507ce09e8d01043626840f944bd83d20e42205c4c116890f9651d867110790e462d787110bb21b7c33d8390872f15a40f586db0ce60e464fd84fa8703124c2d78c6c86ff1234510437d897a0c462bd85ec861717e41a08c0d0bdd0bde02b802306e90b4601880351f2635841ba40b38d36184c1bd80b300e50aae1f483b0855301546a142998c0a163427c4007800e0a6429c88ae853314c4517421d83d20874168428388a633d2042c04b01090a062b08e9c84f716bc195427584ea314c6158215169109d63998b1d0446303a119c58d1979087676284fc829b170c0a686450e05086e02a804b02c1082e63e8c5f05ee2fea102cdbd064e12e42fb84a50815080e17d8a088403026403482971c5507de42e884c83ab02641f78e62801b00345c28b7304922dfa0e9c5dd068107264e785671421064e0cf8cfe830b0b0471f417f84f20aa209bc0691a5904c668182ca81ef030407d8fef07a502ee2b8814e80f3218c7ba89f480db17442d686ea80c315c457b403987b6064431340178532399a008c3c51e6d00360068c59049a3072006c24f0496304a003c6b5163e26f2002c00701f22d54002827716b209d48134005800a2d6c00383d91ca100160068b5104360012006c0110dde2b3c72a801716aa003400280111696001c3778acf007201840c78b631ca22d6c74785eb16cd018600b8b5500222d2c3778061159d00e60088b4b000e03743778acf016a04c2006c0070dde2b3c10c8cfa800b2d640028b5100da34cc0478b5303a602445ae800701823fbc5a7800d00222d2c00b8b550072184431c8978807300e4003406d80222d2c0c686ef159e017400380dd0c4e184406080bf1a66295400b8b5516ae0b546968b4f007340745ad401781f2001a002c01116962d640c6800701ba1bbc567805d002e3cd45e0821d04322d3c5b28b5501fa2d7c01c86271c7a184400281928073023c3328b52802f1bbc5678e550023001c07c8b5b16aa3b545a882750dde2b3c10c80110c221a6468c8311007201b4101801706fd00e600886110d320c445aa8ed516a209d43778acf043234645af83d906f6005c10040118dde2b3c5aa8ed516a2001c06080bf1a66) (ReplayFast.packedGroup 6 0x36e00d80da8af3006c6594037803600da25ac01b195d041608289a48947128c00bc01b0972005a082c4b50bea16c408280cf0af219744cc89b5093224742e3852d097a22522bcc105096a155e2fa87ba896b26f44da84b5020a2bbc4d789a90b0623c225ac7d3020912662b3899c890b15a446943dd803617dc44e42a18c52207210dc4b5093223442424105934a0f740828957043617d42d88cc5136a26bc46985690926033c56a891c820b086c2fa82a1019e26944ce81051df226bc79488410702247210dc21b137910de2b88b4084370a842608957134a0a8421b849d136a15e40678557135e124c2dd858b084e1c5c24089bb02c60e942b086e50e1615d4672821a8b771b244d282a1136a10dc2ab89af092632540678cf50b0715844dd4557893a3aea21bc9a5019e0f744cc899d137a325408284199c8e162477943dd9df20a82158c4c11dd106f624b86650b0e162475881bc8523091480382910bdd0a864d282b10bea3f1415882a1066626a424789b511a624742b481eb019e0e42199c5f50b62331217ecf2910810ac64d289a90d920ac44de42f98ae202ac13642b1936a123c06789bb0ac213f45c082fb19290a9e1d38556854326744d489b5054226ec4d28faf074e1b647d285568543267415089a48437086c17e42a18dae15e40678957136a26a44dd89bd09ce0e9c20e84971c8e288421b8b8b0b760be200bc0170e3108c62db84fc820b159c4da40cf820a2bbc067413989360d3a082c5d11351034e2608d9081a3046c22a89170599033e2e98956818308e425580ab0692006c62b803706023c1a04ec01b13b6384411c83dc80d3010c12681c5013a35241184067806208e4736402581f22f2200dc01b00ce00941788aea80cf3c7c00dc73f00362204177802480371cac3af80cf1fae3bf4785801b09161f8c3e08455023638743c087c50fb1006e785801a80cb084c51f4027962a2c141098b2680373bf406787e300ce1f1c069802503621cbc24984550bf23f5c3ec801b066a03442f8401b80d2019400d80270e9e24cc4f381df1bb2179c060850b198a1fcc2c187b081a7019c06787e30f8e124c01281b10e5e11542fc83331fae17c43ec80d1895a133c36786b110aa1d92033c0250362033c440833300ce1f8c2298493004a17e42f884ad0832133c2c482b10d9d019e2d480250bf21f8c03480670e461db423085d305da167c7eb80d10bce1ed4369855f091a1c4a068c0250bf23f5c2f887b5095a3892067c1b90049030603480650036009c4f38d970e9d016e5d48adb042a2e92012c0c1004900a65ea8bb0804b009439f806500522c1c3f68f03165100a6014873f04323c0c0694029804a1cfc068806918161abc3f68c34804b217439f80d101821abc01280d30432087c5e2402581a21cfc06086af00d2019c032802515d22b9c1098ae4804b034439f80c10f2e1abc0be8173019e21743c4806900ca016c0128b0f16262bcc5688bc5054e0a8404681871b12186c31383d90ffa1364604402581a21cfc06087970d5e05cc03288a904262bd4082818700ca2c8c39f80250272338c31d87b90c92059c23480289153034439f80c10f2e1abc0b980cf0f1201945808afd15e20a9c150808d030e041469283e307b22c2426c8b048f2f217439f80d100ce01945cd88a90d5e1e5c1098f0e9153052c0a4821517311eae0a5814917391e5e03380651e1903060138fa1003607e406087ab1102151c17a40cf8f56033c78e40d390ba1cfc03480d30292306c10a8c3481a701a40338bc7042a2f2a060c73f01a20304034806505721ae46c98881004a1e5c03280c10f56034c17a83a31fda22a242ec7ab0e5520161ec837a8ffb01a40328b1907c62c4a3fcc56f1b951eae3d5873e8fdb01a4032821f04262c5a3d5c027003622043d581f90fda0bcc06880c100d2019415c885c8f57220417988050fda1fe47d0873f12d61c0c369806706c20d743e087ab092e06cc3f184531386133a3f6cfa10fda150c77847ed91020bcc39f875f0ffa1fb44e68804963b17447e74aff81562b762b8826e95a715bc4ea48a986ba1052058c0b100e519962b38664910301a40338745089521de10f8b1690cb015c75744fb862a3da427d485386360c2a3d1ce7b0f4519e633c82cd0b22165c6184115822a3e5a21ec5d70879155e59b83790aad1b4643b88808d931b2443289b50a7e22c2364c9bd200222e2042ca29192a27ca02fc1cb0096017c04180bf16720194312805f027a021234dc08b01222dba321c185060633fa312c44b1636169429143d785462412050c3d7077a0ff431280a08a4734ac61b44af8bee3eaa1fcc5a707bb10bc2168036828f114c450405f80be012c68b80c5028e39c202fc39f00be0adc0258b39039601941ee8f9907f2400a1eec04b028f072c032839f00be0adc0a386c91dc2148c59c8110828f072c36881f881eb263c429899680bf332c02f80f517ca332c16e8c8a81eb012c0e581f9095e072c41e852300962ce403280f5012e2e4207ac1cb095e20f428980f507ba0e14387805f028e0f64321809311522e7c5f08bd717a62dac81580e90082092c569869a9153012c05f813d1a2d190e25781cb00962ce40328ee1107a148c08844af80962ce40e58065168a084406581f907f3141c5c843dd87ba0d1c0e5804b168a)) (q (ReplayFast.packedGroup 6 0x174c2e7897a8d43079444a44199f1a10622c4c4270c6914de2e985cf119506160c282ec8a6b39ec4c244f1912625420d6c0370f7634aa067c0cf035a3d9444141ad8a6a06b21f2c44505d906b67b380cf835a033c1b080cf056e1e3c38c8589027a10243458589133a21ac1f28537019e06b41ae84f10d421a546fe81ad019e1624435899d06ba13c435a81df027a0adc1b283530e463e5458d85b3056e14b428885230bba08240dd478f9b7a0c9410247198b1221ac4ce878f11423964409468b9b7a1c64192857e8a6f224429b899089e313c429b8fe887cb0c5c1f28dac8b13033c29ac1ad0b660adc29684eb02223b6c10686e489e328c42b189dc819f14d40d685b3056e033c20f84b78d1a0b861ac868a819f0b847be88d7019d0b8615b837d095e3bda067c2b7035a12dc7c985b309d6044429680cf0ade3d640f88e1b0fda0dc427882e10895033e067893312023bcc2c48e470d6a22840f288e8819f173c7c480ce896f0adc0d685b309d60444296836b06ae245439187c1026e12da46bcc9511ad26e62608dd68ecb16cc43784ef0ec921b64368565104525364a68fcb13e526d624b89ce93533e5408881368f0f0b0c3c349a1841a148a086c10d13c926764ce8147828e22aa4cec5371446114c4fe49998e4633f24c2c211051209a2435c9790a6e27f42498a228f1f14dc435894f13fa1e3c51149799156124c4504975995621ea29fc0c501b2105229ac535112a14dc4dc45358a7e14d445a4933933214fc42ac85511411a2e275836d0d15021622e8084923f03ec20a491b827e0bb248cc72309fd245e1b687ba922b0adc296871786ae1c5a478cea30a2105864c2816091a333bc4e841238246388a44ccdfd0cc121d61a8872a8aaf174c2ab43e585de0f9242ac493092e22623e2c5b50842169a3cad00f006d1a2e2da84b50f81189619280da8a771694170844e8a5f09a4595826a896f168429341ad8b72400c29684b70b7206b429d86c911561f144508e3108a60adc296878f0d16204a082c37d095e041225dcee907e61e320d6c5b9200616e4364852f1df228440d682b70c4a27e480684bb0f230d44106872a8c4b219c24789c9129515e609f8624897714b427882b70b6a107c70c900d0f2912de6de84b918de11341718526835b04f415b852d089616846698527097612dc10780db0af201f41d14105835a0412091c35102450f761ee81ad0af114be50f85b912961b2429787c513f2114c3c847c5856e16d4254841f1c2e0d8c1a88795824a1c8c31a479387e61f123c8c79110ce1e3c4fc84a906b61b5c38d8e1713963d3a3c8c2b70a5a1a2e09e8cd31636149c34585248f1f124c72c46f18afa15ec06d42bd862e0af2345c20f07e606ba2abc5cf12e910a6214863488471a5446a437f884602ac1bf43d183b2090a183c22f1f810af6177830a83773ecc2f741058376036a003c2bd000e041418a85f9095206d40d48e1702e63124183801b0bdd0f0e26280da800f0af467c800686ff12a47118443084a1fa20b2c16506fd001e082841f000d0dfe2ab85f0800f041415e868b078633040b981a9036a0f4409281b91b6a04ac25485b50bf210dc6ca86f106aa3ba426283170bde32fc00382b70f261e3c3c8837f0f29001e08285b5006e036c3fe81d71f56001c2a4800d0d7221d21e8c105057a1a2c25485b50bf20f442f343c3895216d42fc85e71ebe21541e883c3030630940da81a91cda38fc2d38cef0622036c18d8faa862313141884855895216d42fc85e7084210941e887e99cda060a345c2bd020a12a4298831712f20c2a211c4a91c46110c21284231cda1a2a375ce73161633fa2abc6eb1ce50af608284a90b6a1fa415e85f50aae19742e445578fd2155c15e48539ebe3bda3f4c981136a0af42fa8105095216d44ab891d0fd2331446981eb1a6e19cc347865f11291fa62fa85c9020912be19284ae857b041442a8f510d92041467b82bc8d1721941b942bd820a107c4de8855057a12164d7846110810af60828855136a1acc0958125023216d415e83550d16015401b84850933076417c42bd820a16d41b984991aa60af4468468b883e04ac09285b506aa1c8c02a872b0b4e18d40ec84e310a60be427c868b0fd1235675b8afe91a3033c2e18b810df619cc1668919092a2452454ccbf03fa17ca44eccbb12a1214e42984d113791fa63f4891e9103361c134485d83a230a242acef50209214e48f8d3912351fa60f588d487bb12941ee401b80361fa2312c01b0c49213e00d885287f3006c1fc44fb803613ea291c01b0a45015600d80548ffb006c56743e180360f823f9c01b109d1e1e00d878683e7006c0f9466f803619ba185c01b0615075600d81d485a3006c1684473803611ca3f6c01b1c751f8e00d8fee8fb3006c69d479d80361e723e3c01b13e11f1600d8d7a8f83006c6e447bb803638323dcc01b1fe11ed600d900a8f63006c7bb479780363f4218dc01b06351e2600d8d268f03006c7f3476d803630323b2c01b1c091d7e00d8c56822f006c08b41af803606ba39fc01b16f91cbe00d8ed88e57006c5c7472380362682201c01b08050b2600d82c88e2f006c6b04635803618d2372c01b1dc11b6600d8ee48d9f006c6bc466580363992314c01b1c85186e00d8b028c13006c6f445bb803618222c1c01b19b1) (ReplayFast.packedGroup 6 0x6ea40cc80f0ade16cc13785f903011ec611c87b0830b05c40c2480f837206c406787e985622534480814f109d188e1b283530c450a562d082948f731c943b2c41f1ed60c2e1b6835908490b5e18584a905ae06c40dc87251c2e0db41ac812508490c2e16b85b903722c4a16bc2d70bf20c5c3b287f91d020ce4185476585ae1e34774828d0eca15bc1578f9302d23de404983c282d312ec71381690f711d9616b874b8f1a0a340da82b4803f12a400f812b0fd1188e3918764861f31044d38bf918ba0c3c63d42d78b660b5c27586230ade09a41378ec901520d241ac891886933e4c1b883491bf2190e5dc90070a55188e16b86430372053c06782e1066f240431142e189d616cc17083370a09190e16b89010b521e3477484bb063206e40da84ad029e06a400d860901b62dc4396874b0e9119064b788548c473aac39689da8a0b0b0c32043d198fe0f2219bc243197e203a16bc5b905ae0f442b7826904de02a404b83590e460cdc5dc854f1eb23cc457a8e6912350f4616b84a90b6606e40a785f9062e1e340dd85e715fa032c14b835906da1c8c2d9836d0a0a2a9216bc5b905ae153c46542d78b720b5c2a780cf19190b5e0dc814f019e16e4177840f0a9e32a41fb854f07a23e4c12185e50b6633a47e485051f5a20647cd82db05ae0504437864287a3153c2d98b170a22386c7d68fc916360f4416e8622962f153c0298f56962706c44214429885233fa47cc31706150cde2b784a90b660cda46dc5f91b951ec61b283530ebd0cde6e5902106b20db4395823904d20cdc3d848d991b6125424688d8913722ac24a889a91db0e6c2704419917a24a420c893491bb33dc4204537829e14dc48085a911f23ad446e48db91da2c7446d4af58ade13bc3dd80a91ef127167bd893492df3084599821f18d124fe2b7826e890b21ac24248c3928a117448e484d927e2132327c5a90c9e230c4e28b1d13d5193e22089cf0c9e23ba415ce7b04122202231c82b08c6116c4d241f7924e07da22bc4570881188e5cb8b47178631946288c770082086431143d791f2124c474423187ae22e20fbc1f7170103260648097017e032c0668eed1a2e0adc0498b1283ef08c40fb495f941a2bd417643a792be0e9c4b74aa5954a169a140c57505012c5604b8093017e032c7504b13801a1ae43984b0f805a00bc27a4b0981aa0c9c0dd4aa583ba12d2549c04d19ad29362538b1304262c8a4c5caa5149a086454943d787ae265a4c1c983132a0e9c4c5483188c220c2203c4071f8d225e44b88b0863317e418c8faa9067116c41948b5866206ea3c0c8b511561e044504b078ace271244bc5671135101e2468495112d0aae20382aa960b28d42b08a2e960716ac6c64477874e11da57eccbf03fa17ba57ac44505b617c24ebca1f0ace275a1fbc3f71081095601f825495e7161c56b495d92ba125c4b24ad992e2124c4b249b79f7e282424789f290ef16ac80940c390ee2412056c7e9015a030c67f49ab93563d144db4845908a159c4334ad78b5637724e1c5d10ba625ba39ec73d10e111ce239882290ef15a451744738ad2219a209c4730a550fae1f5841290332f0c4e18b468853067c22643c9879210a401b471f95ae084c56c4517903223ac22c882489af135c38f43f787ee21821c5c38b16210fde1fb8844829331040a48bcc8a2b145428b85191909145661d8515188d1c7e640871f16650e2e61d838b187d05160a28f13160e086460d4145986a21dc6054029828a08640144145975e05145e8424d980a2dd41268c2c89af135c5988387165d135e1c784d695e30fdc4f14ae9990a311c28c8c8e933b380c174485b8b5a1c4436f84f90b26391a042cc9501091e9609e87a4810b02144d2464d933a216a212c7bb123105962128164890f10843268347090d2b9e0b6803695cb2bfc7718061039a025c02c83470fc61d7c4a48d5c853316fc37d86fd0db60a6256dc09715ab024c74d434f893e05bc1a74ad1812e024c1364a05915e1b52262c4c51f7a123c50247a19d561e82567c5651189242e0738072920f241c249890a8c9b10846f8864c9057118c42048299052114c41543a989ce15840f483a8947f13ac27f402595fe009417c4a2384da35fc1374a218e7e018245dc5cf170121ce439877f03ce22ea3c0c5b705051a2e2528016898f005c066868a8787131c1e1464f8ad6106624b841883db193c0f6469d81b21e0204eced7013906f622981bc854312ac150413581d204d2344c0df0d1108ce2c2823285a300b4168443f8a863b6a086c43f0219048e7558122806700cc34e469b811a1a6a4f8c5cf1d29198e2298662853316ac14c40f7814e03da141c4930505081606682048f0303343c0465985121962140c5cf050108ce2ea823285a3008416849ef8ba63b7a3d8cf690f61274e2ac8b371396274a4eec0cf109f21244938b808af715ec42749db8f422e02042c5b90109118e22b846310a1270e0a28be88b133a142c444c59f7a27ba18dcdad098a0c6a4ddc315037504562f285a713a204524dac22b0611267624789b493231ffc71087ee930b1c6436a4941976a27fa1fdc3fb128924ce6c08ff6924b05ac01b488b8ba6173c4454471883a11c248ac9411261235e679892d092e2492465c56f15fe09bc0548f5690d7118c22e88608f1f16cc2b6862e8e33))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa602e8063165d1ebe3d7856310011f1673c826a8f7322c415188fc82af08e40ab43e186ca0d4c1f086e48e2f3cc401b81f10e2d0f8609f850507c2084225ac36d09690b9e21f820d0a8616cc6fa85790dc904be09782e68f6313a44f84671947619c470a883d0b46148447847a3884216d402c8f3e8f3b144402c85228f27255412889948f23400c2a58c1c8f030acc364855118391d2e51487258926280a384c35b1e31076e0ed889f091e22920edc48d03b51b860f48de08d6b3f0c4a2464f931a124c4c34641854623122a7c95103d2153a0f3c1e71a4221ea0f3c1e703d6220a311c2c3201e21d22c5c56910f5153e4a881eb10f1101e203880b03d22052282c2c51ec113e60a081991272113a263ceef076d130e1b18874895f28a424a89e2894f174c2e78834890f0d5421ac3690e5510664a38493126d0c3e27c858f061e1b82204ca2915e226f2203c1eb10190f762b489de86fb13dc43943498952385c095866f0f22149a18cc097012609aa187c6b70e110b1e11c82c685c3354437742a79ba233fa14cc5f9062a0c8c1908c490f2617ba14ac23500a9098e414845b08c224b212cce5d1269090e2a88ac8846b00d460b421b906220cc4b0420f8ad22312091c5b508421a3409142058b520a642c385851d3d07760ee894a83ef264c2c28591184d05a624d848682af13cc28240bd831602f207bc4ab01ed030604b80c081b7036410240c981ca055a00fc1a9019e03243a585f90436372c131825909760abc3c68317037210543ce8339012a007c63e8c231916317c5fd8b8901c601a200fc033019e1e3406480db0e960abc0b48ee90bf20c5c0d881f703721e7404a821b1b96098c12c8339003e345c1948521061e1e342ba820f0fae200415387ae843703243a582af0f1a0a340b48ee903620f0c01680931da2179451141f7893e130c10d879c81b71e3406484bb0cad032601984bb1dd21e340da81a90036032418c860901b6099c00e802f0ae6236c1bb40c98066033c0da8ee90f1a06a400d8f39097606e40d885b90a96032406d829704661b5c13482670bca05f402386b911160ac470b81f6846706e40d880cf0ae6236c3f440c9803a032210dceab1da1083e3f88a1f057a118443341dd8ace24a20e1ce1f10f505960f288fc82b71bec36d8b3712a104561198af309f900ce0568033022a056c1b68359162a1c8c51f415b82b600cc27581150ade240c05685b31f26288c029834904d2029415c8d0d041e14aa0adc033022a15bc48180ad101d0456019811506c213ac0ad8eeb02ca0b840d7cef50e4905960198115019e13ac775890102ca21240d741658066059408a41af8b861bec33986fd1dea101a0b2c5b31d56108425b415b99ee04560198165120617942ee8543022a13ac05680cf0b6616e415982f5184631ac1528afd18be09240ad881b02220c4425789e510a5056e2dc8115015a0bd4067803302b6059608a84630b72045405682f500660acc0678fad02ca190415281dc82cb045406785b9015a0bd448082a5035d056e2a18c8c822b00cc27581650a860d9448185dd0bca086c57e8505022a02fc06681b31ebe10540ad83a282cb05940e1421b8582053c6d3832107b907762e186fb0d621bf4327837d0916170c37d86b10cfe270410d830d02c625747ec84188387240409d814f081627720d7c4a705ae2e020b2c085027712e4669403380660d8409d40a9815209b209dc165098e2534121856f015a2064019836506a6153c58a8723035e00c409d41af848615bc056881900660d941a98b150e461b943dd81dd046a04f420481ae82cb16e40568243006616cc1b28b1502ca070c7ac82950f750596019836506a602b42a782430ade2c54391881902ca13bc3dd813b82760bb41928e6911010596019836506a602b42a78243019e131c2e18b150e461bec35885b30b4e106c0b28927086a22bc4ee416582ca00ca2a7c2430066369c18f87b11e7114de17a8588848700cc1b08242866f079460a4243898e033c2d4814f1202090c38d89271092181427e8cf10b1616dc48a88e51e921e02121c4c7019e170c37e814f109e240429b878517021ad40f2888a82cb3a4c3114033898e02b42dc803302ca3d441b685b30a9e3d643dd8cf705290596019856f015a16cc2dc8f9302ca15bc2a78b17119635fc136416585821e8a019c243098e053c2dc854f066e00cc79b87b906da12a40938e010b4214442ee81651f2d00ce1ac836d1d561c8c01943378486131c0a78901019e170c19b86fb0dfa19cc1b683590e4600cc4248406806700cc3dd87c48487131c04280ad056616e42a784c7029e3e4c12180cf0b86215437e8537001a38a461244078b522e044ac892311b235ac20348558b86266c4ee484f91ae22f44868b80898f1294263482b9ee604420e1c56f048e0e1427b839f07360bd46108b331912070c6208819905614d2050c0e30141203e16085b30f4737142dec0a904da09bc11b86ae85270b0418f85ef03760a4c1814295827e0bd414a4589863e1e8c79c44a78b523e3c37d8f910b790b5e2e985cf12c50ab62538a4d160102b616b82ad09d6150c1b289031eb206e40a780ac822b0d4c2d98723022a1b92056c5e506a60d8427585b303623b443e08723021a04547cd858901590ab616b8361062e203c40c82ad0bf2) (q (ReplayFast.packedGroup 6 0x5cc5d540dd962200ec617808b021e094406e8d670dfe279c0e78d4c826b0f6461d410f821e03b45ba410f821e02fc0638039018a199461780f31622094409a8a67048e093c1258c051be630b209ac10f017e031c01c80c50cca03cc5888c4101f630fc546814902962eac08384451aa601540508c3a821f00e407d8c3f07760ef44238c3c814330bc602823d1aa21c0201cc0fb187e310c01c84cb188100e607d8c3f18860f6c1288c3b01da2dd407980f9162230bc01d810f187a0ef401c80a1053a192a087c0f3162200ec07c8c2f021e03ec61f83db04a2037409a83fd0c961aac4f3861d0dda091c125815c826b031c1dd8f52821f311c08780f9185d043e045806301f630fc1ed825101ba031c546829b04f204d435686ab0d52185430e862715f203cc11e818f17de2c4401c8bcd007630f4087809f07760d340e887e2847b2c444f38255180900e6588803b00ba30bc04580fb187e0f6c12880dd018a0ef405083fd0c96091c12586a913ce30b457c8039047a2fbc1808c3884a303ec0f5cc3f1882076e1c38c3a8357194c616415d8d0e30b2098ca690bcd01e62d885f50cb9009635a8025048e053c09880250c9e2b6403c883912f104c63c2897901a204c40ae8a070d6904c635a81310e9616cc2fe8f410f0904c60ae848b02622ffc3a541318e9600940f58247029e2b6415f8079045e04c41868d9e826304c414d82f103a504c615f802503d604c4128407993fe124c51240258356096403c80250f0a0f5c21b81db098909661eb8785004a122c14f878d04b20ce409042fd83aa16ec030425983623b4447c4025804a1e120c1c183045632b2012c1ab04b21c940124259804a09641eb41db8bae076a12cc6510926175c49a89cd12f100960d583d70ca2105c0128a2700f22bbc17e8419057e1f9c365402583560f5c12c80250c9d096632884171b4e0ebc0ef8aff136e198425f861a83b709644e681da875f175c2688aef04b100961eb86510bae009448389cd110d00960d583d70ca202ac20b848b0bae009412c84d103be0eba012c1ab07ae194420b85d7084e19e401281df1062102c1314679884613440ef82f915fe0d5c14381a30719108e15f85c31896108c382465180ce057220bc0cf0e950ebe17c83570456046446a81831a7e1a3a1abcaff0536306217ec967092625ca0d5c3d706661e120d3cf310a8e3e4a0b0c829037d05764fc8493143d048657f86511dc5030613a82fd0d71027639182e480cf10dc05584ab0ade019c0d3809d06d63b3c41183570182060c01281ef106605ac0b686791aba0364085c6af1dc50306033856f013a0d5c2558823024221f204ec43711020d5c03381b31d123cc438b806706ae02ac255856f0242060c087816b14460d740b08067036612ac72d8437015615bc0ae8183004a20cc286816b06ba313452a80d919363b8a033c357021615bc2d98ccd015615bc767810b06d612ac411809d075e16cc21b80670356141c4078ee31aba03043e041ab886e0092033c0ab0ade3b3c085836b0956208c04e83af06ce20cc67089e505f2019c0c1409d836e06ac2b785b31a0a3c0426d8949013a20cc603410b886e26fc20b83570215105e03080fb082d042e2558e5b10fa10dc4df810b07712206286802490fb10dc4198024821710dc05584ab0b6605b421789490306066408585390b4e141c57f4679854e0d5c5734437895616cc21b441780c20d7420b442383be108a052c5dd014a3372201c5ad0cf10d7e201835f144121e62d785cf13e2165466d443d8b5e3a42167c11b087a0b3a043c0f3010d21066c88b3b05b6113240fcc4f18ea08645a1479988fa207a3c7c08f1b5d1a860fa8a85035b06b443e44638d7222e20d6c1ad14563c2446341ad916628ac47f40d18b6617e47a040ad81a226f406780d1137a24740d68957057e02b40ef8d37189619ec38285bf05f626bc042846111b902b60d6895701a202b44c0891d000e26f401986a108c60d9c3c780850b86108c38246a180660afc69b8c4b0cf61c141b385bf05f60212231c8d30d4224720d6c00701a226f43cc81ad00661e3c18f8f3906d621e411c814e835b001c2d98f39058206b43b985f70ade0c846f941ad9e72073479d816b0582001c3cc81ad03e2053a0d6c5b3035902b600380d1137a16cc2fc8f41015a077c48e87990362210414c89571a6e19ec38285c308c2118c77a89ae85330b0414c487986ae1d7a439c5d91cbe13f2429c2f90472121a2e4c4a90b910346068891c85fb203c32b40d181a2255c42989810fa60bf2429c2f109f50bf62fa82fd135e17d40688957063e17bc003883d134a3ce43fc8ceb1dd520f6249811b08aa0cb42cbc6730d62165a068c5f50f32247415f883d135e3c6c420885510a626044d2849301a1214e48e885311a60afc3cc88951e9219cc34788550cbe260242ac2f111f1214e003884f8bea1fe241ec7990d15165e16685971d5920e615181e504a2340c6b547b98f72263a41ac8ef0546229a419c1f103de00da089c5a703a2044c3f1477f80c602441ef8d3086fb0df43bf891103ca2332418c4d11139208e049809907a5205e2d78e36902b205441188169053065c0cc8d9090470a8c411481b91d20a8c4c34815854620e2407c0d91ae120366ad853887633bbc1d8480b937e3132400c28b15c5) (ReplayFast.packedGroup 6 0x4c01c83bd16ea39dc0ba8bef030e01c40748c2f04ae097c6208c2d180a00040e2801880e3061c0048bab020230ec0268c3d00e218ec31e86490efe059c138846d1886066430483f3188e09e413f8c2f04ae30b2038c18700122eac009839880ab11a41dc404d809a04b45ba404d988202640098055162230ec1c786f3009a2fbc04081130015013602a83a5009a310c23e8cc700150156004812b001501366208c3d00122eac588803d00263a344478c3e8017004c026805901ba2c440058c2f00aa1d3c0388247021d01560058c2f01ba2c440268059002614341c586f9048e092c0d5400b81ba0e2c06e810d048e2c44026805900122eac05e810317de02540808bcd001603fc61f80e30082004c01c80550de60eec1de8615187a0d1c39f8799039a310c61683db053e37046238c3903221e3a06ec04d00b202f4004811f175501360048bab01ba013405e811f820233b45e640dd81ba0436588801307161be205ecc3f00122eac0208013188204341a381db017a2c4402a86f30df20eec30982470c66047c21880dd00b207ec1b8850d0745043e1258d5518590376123809b007204cc730824c817b30fc620810d03b600245d58041002603741dd80bd023e18dc35e88471886132c23240bd987e038c086834718760f6406e83bb009a10c41b8839f017a311461f8c3b07b231040ed80e30026100435686bb021d02f621883bb1882004c01c84c90996310c0ea81990f3209c40c78bef02aa02f206ecc3f18760f6462081db00122eac02080dc821b310461f8009175601040098039187a0ef409a8b11021a0e1426a410d80122eac020810d187d04d61ca805482672c446028013185e279c471412d801218c402983c5068e0ddc04c812d00222a344a487bb0e5d04b61e28846810300245d581030c22184c323861d02ce00e40c58189188630e41f786d90c360202095c347009a0e745c6411388d2331a004c00902fd041e1c78c40810330b43448c2e80131c3c588803b0012004c0b9895b010230fc14a838b00aa0eec1de83b7187902060098cc7188230f40508c3a80ab1bcc06f8dba8013041c004838500260e745888c3b00aa2f340408c3d00d23f845ba869f0c7e05e40a44081962230ec62081950295015602a8080820f30fc02a8081179a04d461d8107030e04aa083cc41187e00241c2801300020054308870f12162c4200ac6990c720dec00a81328103041c02b81510259002661d80131882044c588838f0272065461f83d901ce00243518619010100261dd8c3b00aa004c7f0837b187a002471480731b762dd20cac013079a0f045ba80a1187904e661d805500263e8c1a381951879044e02b803901050206379817e80ab30ec0408c41022630fc0098387083e39d40838cc102fa05445888b750e4200ec0508251187a095402a412b82e62fba040c2591882004c01c8a8d083e0d6c61d8e01025602041a88b1102fa05cc5ba80a1187a02641db81390e5d0966093811304b20e8a0a5c03904e5044e0898039029609ce1f484148297052c1ce8b111876310461e8013032b02840bfc17d16e9052e2078113822630ea0a4cd1d17dd044e6208013079a0d6c1e08b75187a33040508b10817b34445e640a1871e01a61a283df1e4a1bca009c0390286028461f829d162231040a48195002601a40df8cf91086107c34e8c4c80d3028461f829d16220524620814b1756004c0a18107151a33344f2805d89ba137c26c841f07961a743014013853a2c44620814b175605cc0348c2f053a2c440a48195014230fc0098405007205fc3148c2d04e6136462184c902262dd406f805d17de256c05e8c3d068e0aaa0bfc0a1187e0b7c009c0390286028461f811316ea0a745888149032a31040a58bab00d230bc08381bf02e60ca45f782e518722834009869d185a247c3da835b188e392c60289e702fd0b9614e8b110072050c0a48195062e06fa034c0691b66028461f82df89b22872034c29d16220524620814b1756041c0ca811316ea037c0508c3f028600e459e8173187228345f7869d0d9e247c616835b00d2392c60241138d0a044a050c0a10286011c0508113822605f45d540a1853a02840a48b10853b050c12cc03914dd02860508db3053a2dd405082591756010428282e50586311415b803918760e246f18c3d0e7e1f8c026821716222cfc28a829f851a0fc46c2429d84b22eac0a180390102044e0898b1084b302845ba814300720964040829504aa026461e8b1101c60fd4726861f1a5e30ec1c58fe0852b2c4401d83f5068e30f461d838b1bc5096602b850501422dd40a18c45056e033c12a8035068e30f461d89e5077a0e241d0887506aa267a12ac0571b660272050cb75028600e45378b11007631041ca80a104a30d1c086cc3d1bc630ea050c039028629bc5888c4102962eac0a48107072a2dd401d8c3b1bc630f40868055813230ec546844700aa02841dd8846847b3a5c14a41cf80de02b20c7c1bf129a173439e415d929a1cf206ec0e307fe027a01cc0dd0071044e0a58c4081bb03ec61f813501b9043e067846681bb037408785a508960b7c08740dd821e168c2d2825101f630fc06380c5017e2a3461c80ed16ea03cc3328b11185e09dc62080dd03122fbc61d815d0de6184434c88051fc20d0c61e879902260eec050415d8296))) (q (ReplayFast.packedGroup 6 0x1a44a5804d12523bd44a28495121e174c278807197020d844614069819e3bd44a28cf7105e11840ad85c2809b01c449e8ef900e224f41b3894b12a2033c2da8069198a2314150890f128a01342e186fb0dce14a4183407186ce254406785cf16ee3bd44a2804d091a2e02034c5f7128a01dc02685f9019e170c38286950df61b9c48985df00f601c449e842119ee1304417877b065e0c3414d806880f701dc5778071127901de2fb83fb00ee1bec06785c280ef01ec49e85d10bee00942d4807680f717dc1fd80250b52033c57785c3121e1bec2e980778daa01ce4a88b7700ce2b3a038c5f512a60d6c0388dd506ce252a038c5f512a617dc4a2804d0bf2244c67b882f091a170c38186d3099e12b426983f50e0a1a5437e85d10b5218143bd832f061a0a6c4a88ae5159d01a648785f3090215d409083a512a22314567855a809b13241ad88c2808b12ac055818305f101064738952807338b4371867b059616441c84019904220b40f288108027004c0fa82b300721ee447e88b11296079400c82f518361fc467b89f908a61a2c50f40398072004c0f38041118a28b42684041802600e402081e703ea0acc2b4804512261d8c3208115182a1e4417a810519ee0092022c0130072387a020c1c3110500e6067801280330acc3dc83371161004e48282b3046207d40d687910f02305417a8019056e38c453b80c31b6a03d401c8105002500e645c8cb91da627bc115830d1c6625fa00cca2f120a254c4cb88b9072e1a3c32f4013804a048c38440099e8e2892000c013087e2bb40008009008a033c5198519008200e45c38013001610fc02280cf15da00045198519165e0114009800115da10fc0678a330a320e1400c8c5a808b0024009800100160e1459a803900822e2400c8c5e8013002c00980090a0a1fcc66f83a28083004c21f800d001207341f040398072004c005874f0012010401080351e6202746ba828b034203f41d14041802610fc00483e08073004c004878705d1006668486ee8013002c009843f0032000400480cd0196004c21f857e8033026415b80cd012e1cec3fb874f0cae1bd2009c00b070a004c28987e90032025404b809301320adc5c48b3518be321c6418bfb01be3fdc1ef869f1a5e18fc3868bd905c631f40c4827c803316cc00984eb001a072c08886e48027003473880cb03960f82006c35d00662bb445c8013087e0d942d984eb15da0d74019800d06a61f042d289a08027004c1ae803300162bb400c804106c21b0a00cc5b30032109c2608045056600e40268bce808b1ae428e8044803315d461984c10bba17cc288801909de380c35c4041802601a42ba804115da0d7401980690aea004c00586b900e217bc16c831704622c846358223182901c6576835d0066285c0098f870bf20d841188bdb0bb21a54197899680d3002c03486b9008a0a5c2bf804d018e035c1f980db19a606fa034c013056635d432b878c808b01140348b49043e30aa034c22504422c32026c5f9052e0c5c7d9404598f22cb41118c1e80831e341594019856619646d68331042d004e576835d006600340058f311eb215bc2d184eb0a6a004c00c826901de22e410b80390aea005415c82f505163e5201cc21704ea0304146833b1169006612b8462802715bc7988f5909d614d4019893f04da288c14388b9002615d400c85f90d5d006618f85ee8027085c060833b1375002e576800b06ba00cc009800d812e024c006856f04d9003615b8093012e3a0400687508027004c1b28cd68027004c206807b06a62662009c39d05ce103403e83e119a608241e1400b80be012c6c7850f0016025c7538ad505de18ac09e874480170d4c6c7800b1066004a00ac31b179d004e0af81f28017012c2d9802b006215e2004cfeb15d10006000800b00120554664400998762c440838009175600f4005804d187a30ec1a280630122004c54680691fc202cc5ba86a30c6605d430c8bef00ee35cc08180e50c02047461781e11b86301402883ce801707ac0058b75187e000400c80e7002900660268c3d18763f84351861900162dd400080091756004c6b980159a3e2c42000c00100122eac5e68101009a30f461d834507be018c04880710c761a9430e83ab075a0054621846d17de05d45ba8041013e03840518601185e091c0e0822d047e30b200acbcd000201c431d861d0c92005401c801917dd00e60048bab012a05d43b68b75185e0104070809e8033066401c801b185a00245d581011b5217ac61c40159876013461e834507be2f340008019070601c431d86a5075a13a41d58fe1070a00540048bab0202018c048803915162a3c623851b0aa611bc60280450c02071c039846b17dd01ce031804d187a02440048bab02020d14022860100122eac02286330c3a004c0ba811d16ea078c0514071979a00245d58013117d00660048bab00261a7c31f88be802b2f3461d804d187a00245d58013162200f400c80151fc1006658881071875005634f86a30c7e1864058839880032f340008c3f077630ec01c801516ea0064588839d07d6113200cc04d187a004c0508c40802b2f340008c3f009a30f461d83df00122eac0098a8d02ea2fbc0c38019185e332c588803d01ca31041c78073002a184200cc053079e370a000c3bb00122eac080804d187a30ec1a280630122) (q (ReplayFast.packedGroup 6 0x33dc2ee82c1083e05320a5c2c505860cf47a8814b006d0536511817d02ea051a0a5c2c3005e177c26182c506aa0c2c298414989ae02b20a3c9b112863d6a09cc409191504de7b180368243079c47e409f827e0b14018809f0f5101c65c0859100e1038e094826a80fb0d747d480011d26369c40487af0016038c3e582b70066077c27e85b700f9025615b8099012e0254105876b190d044e2e186fb0e0619cc36984cf01d3044c4a240dd819e07dc5c0882f08c2251204ecf43139221b2038c2cb00e1003625d85f90b661e5c2b7818104d500067d485b306a60d943918121001a141c4d48000801b0d941a985b3013a13bc397800c813b0d941a987230b6604e4291400d9f520d741b0836506a61c8c090800d00663e1c50b802517b6176433d87130d6e03a42d984ef0b4e106c0a3813701ba027209bcfa90ade206477d409d8b660d941a9872309de169c090809d17720f94454409d86ba00cc09b836106ca0d4c391800d1f523d7415982090786334c0ae82f50139051e090813b858e053a09bc0e9001a0d841b283530e460484012813681d30d941a987230b66150c27580e9079104de7d48efb06a60d7406383b3018a0d845ed85b31ce215fc0dd8c251ffe00cc2f985dd0836285c7c384ad10321b54118868f065e330a06ec119087624dc33e8966801b3ea41b283530e4604847c080010b6600342a1850301ba169a090c147063e16cc09d836506a61c8c291872f061a3ea41b08bdb004a0d7442481210ade07bc134803304563e1c3858ce512a636844bf4121863e16cc1b2835302761cbc424835d1e6e051c3918523062e0c347d4836117b600940fe812100663d7446f823105b20cac4c18c6682430c5c18f85b306ca0d4c09d872f10920444391830d1f520d845ed802506ba077c09b843f0242237c118814882430d84012835d019e04840678025128a22f433184fd0b6e24c20a3c31f0b6604ec088836506a61cbc18b830d1f52051c41982b282931c4419586690f26233a0a3c29b06c22f6c012835d0066270c7c3832b132d04ee28381398a06003206ec5f90f1a12ec06e8135852e15fa000c36506a61c8c2d9850f0a1a141c3ce85a70396000417a85f9062e0372005c5b30a860d74415835306ca03a40058ce10dca0e8c05f841482672c147c3806713c1005620a83ed002904be53285e6813b2ecc6b1809c825b0dbc1ba805315b904ae1c780ac824f1d6472541238c361ff2090c901018100a60148f0d165100a63d5802880b7016c38f821f04322e8a08fc28d1001047635c8072822b046c20141139a6e25c2037c2a300de08a4305865e821f3db41d9410d80ce00ca083c103105d04162d7827b13de176414d81df0d063044134410383d201ca080c567092a12f207fc45f08b227ca07ec4a50c2d02ee00c89ee80e703fc05d888d018601cc44d80fd0232220c18f8f3915c63fa4115857510f222da07fc0c300e6226c07e8119110622e40678fe903ed02ee0618073113603f408c88830ba60afc7f48cda80e702ec07f88b90bea02ec07f88b90b62220c07e8119111a0afc2e980c300e60094662897519b501ce05d80ff117203f42558743024a16c420f836706b6171c039868d0a9903fe44680fd0232220c06188ab1fb6033c4508ecd024e118440940bb81fa046444180c3115602ec07f865d15ee16c445080251c3a22e207fc0c30bf203fc03c88b881ff220c44880fd0232030c45585b91fb62284093881305ea1184348830d0582033c097814c81fb03f42548e1701fb030c01280fd117222840808891028e033c2e186fb0e0a1ac434a8103113203fa081c8b9019e170c37d86731106223421e8d3703be040c01988968207220c45c80cf111a224421189748203220c07e88b90186228401289c90362204a07fc441114d03f678d88131142220c06188ab0bea20f4448874310a903d6248847081df065c27c40e989e63cf2073c04d12a5038e3d0802481bb16944af40db870a145a061c4a50e86005a060c5a910e502f65c189251e0902ce2b18eb2816317d414940a393f634da050c5f90bde0d6c0508e7d037212a42da81b511b615ec27d855f03a6247c00e872d0f423d7c1b081190ae6107c225826119da0e8c00f851f0b821d9a050c339036a06a446d86f106c23b242b9409f85ea267204ec825118e046c475409386ce00ca040c5f51d720c7c160895e80fb1f3c3ae87a70eee12444f7407b874e25f203bc1ad14f10066203801880e70d543ca4069819e16fa026c951009a01a41fd80cf126a01c449e848f0ba216a42e186fb0daa01cc449406980d201dc2b780690b661dca03bc0cf009a24d4038893d091e1744567807680e301ec4a885cf00e213c4067804d126a24a424b83fb170101ee4a885cf00e213c4067804d126a24a424b807785f613f2038c04d126a01c41fd845b0f4a20ba038c06900e2019c11d4071819e170c37d86e70cfe243c4a885cf093a01a4026893500ce01cc462822f13720e942ae85870b2a0a0c17f8607128901a67178069128a013449a8071105e116c2e186fb0d623be44e2407180d204ec4a24069809a24d42498453019e25445bb88ba809b033c034894b009a24a477a8945092a01dc45e807b121e174c038407b918201de0268069129600cc2da876303de07c425a807705821cac27685a680ef) (ReplayFast.packedGroup 6 0x234048869b17da2fc412b820717ee195410981ec815f001403485b70ff602bc05c80b5016e023404880d9050e15f40868bed17ee2fc4109865b17f9014600280690b6e1fec0288109039a2ee47638d15200e39a412d80d501b2061434d810d993e14aa084c1090bb60044085c171105610a2008c08d0122022c0478b6d00222fd2084c00500d216dc3fd808d0122022c0478311012a29c45b68bf504ca34041dc4051800a01a42db87fb0bbe268c68a8051012b05c421586ea80a3178c00280690b6e1fec044808d0122022c0478b6d17ea01441e38095098d0376044868a81af1c9c23087dc814f035c3f787610206001406b87ef019e029c3ff40d781ba035c00280ff85f601a206ec07301ae00143f28cb112d602b400587fa81af1e2c37d86e701ba2642069c6c10cfe023404880d301fe26cc06b40ff8d8219fc3b789b301a5037606e86fb0cce16cc04482c11c6a0c4c3b087ff01de1d3411c80ff03e225a43af40ff821a0012077c08b011e1594050825281bb1df437d867f1366013400240d79bda1dc2069c08d01221d546f68756814f0aec1bc8e208143079403940799bda1f0a002c8070142001403c814f014d031607f80ac8187046c4f940a780f217d40618f6d018a029c6c88fcd15fa0c9c304819a814f029c06280790186035c0cd8f6d01a61882053c0c500f2030c06b819b1eda02240d284c11ede029c31240d78bea2bf2062c5f500f22bf40618f6d018a035c23e819f054d035e7b685f50b6236440ce8f01054d031606180c50bca1d0401280d708fa064c0848e1681af3db42d880890116023c6c88ecb1f9a067423f82a702da2de41698eef021e0da431a857e818701e42fa808d0122023c0618afd17e9030e03c80c3018b17d42d8817b02f2179c3a08e170049030e2fa80910116023c57e8b7a80f3035c03c80c501861a6c0b880dd0899030e7b680dd00f2035c06280ef033604dc08580c3033504de06a82a681df037403c80d70b023b2a06ec19901ae01e406283331f3e0244045808f16f61a6c67f80310bea0a4203cc07901ae3cdc062869b0b6217d400a80250e8205dc2f340d78b62005401285f50e823c02062c5b1015605d42fa80c51e021d040b48024818b03142fa817501560234048808f01ae03746e5825d1ede2fd206ec025011a023c07780dd0f3e1dc4505875681bb023404885d101ba37b2077c08d011e1e6c3b78a0b0ea903762d586c501ba3cbc3a940dd8d8e1a0c36285ab13663cbc3b440d7818a17d4055808d0122035c3ba87dd0f9a1d6c56f89b30e821a046e586c51bda1ef206bc0c502ea02ac42781a70bea0234048808f1ede0a445fa40c582ea3cea061c1710b6231fc22783b101ae11fa002c0050bf600540624005894a17ec06e80c313aa1d0407784e1000a05cc0be88470d35001625281b70bf61384252809101163e6c73b8ff9000a2e5421981370f3612446e987b6826f0d842b940ef81ba12942fd84d911da3fb2061c0c30ec103763b089d51fda14247f6852d13aa1d042fd808b011e03741dd84970b921ef4335874681bb1eb4061c5fb0b620a843a6877d011a023c30681e5018503162d889d5198a1d043e184970f59028667c880680f716e400940418b72033c70f80e6806f3564137402b805a00ac09b402f806e0b248084015802a16d409c841f10b9005667b8139018a00bc20f85b5028e0d6c00a8631023204941b183510142052401b8ef50e36076436b8f391092052c04d804101de01ec06e855912462f8c4e5407b90921b5c5198f1910ee28ba020c8490dae36d40678ce700823c643888cdb0d4e0afc03d83be81df212436b80ee829709b413385dd161214e20a4cb0f0b4d02860a3841f06c618c4092802f0b6a18d458a8015828e00bc050813909fe2c3c06281b50a960d6c47b8ef5002902860a3841f0b6a1a3426180a1028f12a420f8443028e15c409c802f083e16d40a48e391bfd05260a38571027203142a48ef5000e103c21c8392828f39d45688139005e107c2da813f00ae354c1b98499006d031606281398ade00bc27f850715a21d92062ccf71dea00bc20f85b50952403c70b8d5319f2379458a872b03b203140be826681df25144b8867d057e19dc66d86df13a5031667c880c812b3e7c1da83f1028d00be017805d8952403a017c2c50b6a00bc3168095018a3864250862319820c2c2f3805d0a620522062c0c519ee2f9c01780c5012a33dc4df841f0b6a03bc09c4147858a14ec20941398586168c2f685f10afe368c1e840ef81de15bc16182c10252031404a8cf7137e066430486651f1503be0178dca818b00bc6e580ef018a33e404a802f0c5a0b0c261840f028e098400f85510d9204e20a3c02f01de168c20f85b50682368c22540ef99f2031416182c5012a00dc16a833919ae08d426185510239031601787f8812b00bc3fc802f0c5a03147a88cf91d560b0405085511d920cd419c809481c717940fc8ad081430334065878d062e02842bf40c5805e3864250861703720b1420f85b5047a2c52017c41f005e136c223402f8bba00bc3918319067e3d42017c5b50bbe17745a082c3005e33dc0a585dd0582168c2da814d01c605f406280d5028206640cb812905d60f443e240e38bbe33dc0a585dd0582107c0a380ef02ea03160df8539018a038a0a6c5df0586)))) (q (q (ReplayFast.packedGroup 6 0x1e62788d3710c501a6247859880370c547b48298801b406c03c801b0bf20c5c00682c1064201040dd400d8bf2006c03c8085006607bc1488ee9095a0c5c09c8b0b001a06c43d78068810b034400d407980360ac403c881d10920c5c3c6901b00fa15b41b3808505de19c2042c025019e16e441d8b81013a039a004c00908a63d0a03dcf4d08823d0a03cd01b0562006c019881d1d5234046f38ee9036212b40c9890100d212a4154842480d3006c01981df019e0094089802504c627bc10d401d8be20fcc2f7401b837206c403c8069003600b400e80e31da1006e0348ee903521e340da801b00f21db4771801f046a2bea034c07900161c0c36986fb0ce63ba425681b1029e01a4012894d099d01e600587030da61bec3398ee9095a0ac400a8233029e01a41ad800708ba133c246808a80d31b44074404d9cde04b2017c5d11b71003e16085b3001e0d3c437400f8ade00bc0f880a9005e07c4019800f0d8201342c98f3b0162058c4e38a01196e27b2026c22b005e07c401989e90dce0132017c0691b4e00bc3dd84e3058227a4373816b061208ac026c04d15a6009403c85af140901e64908951016624aa034cda7005e1eec27684ef001e16e408b809e805f0b046d385b3005e00cc0f78522805f003c37386c10582369c2d985a700d216bc03d89c71402173c03c89ed085e10b40b7802e80f70b046d385b3034e148a03cc5630e2901a62d985a7083624dc490893112a2069c27483f9125632dc05981631369003e2b7800f03e216f2007c2c1001e13ac6d385b3079101364e38a01016627b2020c00f09d60b046d385b30122148a007c1ef02ad002e0078ef5001e005406785c300d216dc026807b036221ac00589ad11ea01f40208a1a8017013400785b50016033c2e181b110d6107c34680790986001a03cc41f0b6a12da005c0690b6e033c2e1800f009a01ec0d880150fc201e400581ae80f701340078015019e170c22e80ad00fa0d6c119404d819e170c026807d090a33dc007404d801e005403d400f81fe033c2e1804d001e0212026c0cf0b8603fc012804d012a114c50f80cf0b86114c03986e114490256026802513f2033c03986e113fd02460f8836b0065003e04a80910b6615bc007882b06a62b6c419409580d20bec04880cf0b8616e4042807d002502460d881b9019e25342e140798e9201043ef406f818216142c8866c8007000c6b3400199f2262449e85f5114e01e447781e51e3621640008fc500dd023e25c884080f324f478d885900f228442fa801513d620f407e8a0880f301e43eb808f0916005c012408f927a000403c89eb011e28247e9885908b2040c167408f8002023c29e8072811f24f403c89eb0002114427b808f07ba216c47783330391023e2c685d5061d023641a898880f317d47948cf9131224f4576852d0002216445381e900de00544774001800228640568079127a1b345098fa91422229c3eb87d312da27d425181c880f301e47d48a1080f333e4504808d13d626242fa807912790236576852d127a229c0f4898909ee0d6c00a89cf056607d441a8a77020101e666a883d05e62162000c079015a000449e87d7019e1f4c15e8a09142a229c42c807d08c20ea450840018002022e49e85f901a206c45088859114e010450389c911de18b44f5400192da022c00f89cf141212543eb893d03be27bc00081c881171f5c34540798116023449e896d015a01e410185f701220254508808f1279025601981df012902464e781c90ad603f4477407992da24f404881c90066077c03c80959a6e19ec38280688123273c504849513de077c0198a11011f2734039408d8116023449e896d13121f5c04780cf002a27ac21184530d162822046c35d0159022e048808d00ce024404680070fae0b0479d8f39047208dc04540918122023e067808e812302342d9856d0c5e053a046c08d015a01ec01981df063e0b0447789cf131215ac03e820300d21bec33388351d7a0c0a047c93d11de387c508408d815a02343e980cf142228244e781bd002a27aa046c7d300f90116022860f11a9022e191816b06bd01e6101807c80a3046c2cb4011870e02b2007c35d0065001608c804480071ffc0018005019e388437486dd166d000e3f7800f0ff6000c37d86e70cce024404787ff0ec203bc274874d0aba158c03387ac801f000c37d800f0fde014403c8f3b05823a6420d86c1011a024400884ad08f611e43ea4089847212d2008c2c11d320224360867f0dee04ec25a801080f3001405383290b72022c74c82f5141a2ee403c408b89d60b0c3218005014e0ca42dc82f500f30234045808f00f101462d9808d0116023c18f832500a23a641c682d300f32de40ba8bf280a30c94193831f00a2109c0694051800a029c19485b9011a023c0498f551a2a0bd45f94011811a02443e187611bda26cc3ea86610ef9003e00186fb027a33dc7ea86c1011a024403c87d48007001406780690b8616dc3fd80dd0e36000c160800f0022014451f808480a3001405687dd19621ce2008c00500fa33dc3ee84530f79003e002800f00fa035a007c83b147e20fa001c003002202542ed810a80072ee4001800f01aa0c940c2400f82e22ee41228129006239cc17640039772014400280690b6e1fec05782410aee000c2c0852a8007091c0078003016e) (q (ReplayFast.packedGroup 6 0x1f6a01eca7d00f200f40be8a608077014c03880610006018c042807b012229f452b803b00f102461c2803f012e184c30e80791b12296a03cc5b30b6201e434b407b80c2000c00785b30b622a7453a8223007e01e46ef405380e2018c1c28061001e014c1dd83c1079a29fc54f809114b9014e03880610006018c00e8075070a0adc00785b30b6a01ec07888ad00a62acc53f8a9f06ee00fc04b83430c221a646b48ac307da025203dc07100c2000c031801d00ea0e14042800f00de29fc54f8a5d044237346a88d8880df178c03740718006007403a85e300e22924037c06f0f12219203ac52d0b360a5c292901880e301c4001807b056e01d407880959dee105203ac063148e018451e800f14820e1400185b30b6228e46c4861f1a5e01e47fb407180c6291c1a2807b00c228f40078a41003a0e1400183bb079a28e4380861f1a5e13347fb8a530a2604d2031c0710005010e80c8002803b000c29685b30b3616c400e40038086018c001804300c202541cd8074812f087c7ee4075870a003c5538a851572087c072803f00ea184434c8ff71d1a2b0204ac00300860e14030800f0bc6176c2f08095154e2a1455c821f01ca00fc0d183d502622b0402b806e812b144c470407b8b3a1a72001c0030b3a112c16d8a42808701842d985b10aa22944542809f1591000e030804300060e6c54240038086000c1cd8a508007010c1c2807b0a26003c01f8003153a2ae4557821f01ca09dc03a86111a32405c54885211576032404a8a95156e025c14785ba800700fc03d804300c60e14289800f0b360e6c5538ab10a4e395c10f80e504ee0a5c03a800301f61844565869903aa3fdc56040038322000a031c39b1591010e03085b30b6202b404e824300c2003c2d985b5013e29045228a4704ee018c1b783c1079a0eec5248a3907be010c070824f02a606442e58a4e813f02b400785b30b6216d42f0838f153a0dbc1e6821f077609bc52d824f109a050c06d409d947a29f41c78a8280f701ec03088e115962ac40c88a51150a00fc0078aa7043e09dc0728ac91572000e1c783e30005026600780e5010a05f40d18a62812b06441f380028123087c1708700810b003c07280df14b101ee2ed807b019606ea03dc5b30b6201ec1cd854880f701840078a51154e2a14072821f007e172c2dd84d9070a14fc03a83bb079a184c52f861d0e0101e6289900280ef14bc0fa40718b6616c4364406f8b6616d41a383c106ed018602c800f0b6616d42f081f5046a37641bb83cd006d007e1128072803b149c801400f803a167c0078d4b066a0072007c59d0896003c0a185b505ba04fc00f8a791c9621fa00fc0610b6616c40ef855105ba03e40a0800f02860a242d885b50bc20ad456887c702ba2aaa007c0610a5a003c106828903fe007414d85b30b6221a409e8141027e21c4417807300de07a40ef80190e52007c1af855080df21c403982270015018603082dd10d10186007801d0bc616cc2cd85db0b6216d42f0859d155a0adc067806f055e38c450185250c5621c408d812f004606a410087d900c21c3c6a2406f8b6616c40fa8076803b167c2d886af05160a2477d400f8b6616c42a585b30b62400c0378aad0662176c585806f00d201c45568331001e176c00e879680e316cc2d886a080df003c2ed880f024501a62da8006801f178c2d9859f0b6216d404b80990196033415b8e85170628dc54b8ac10afe3a2c56685550fee200c3df89510ef21f443f585b7057e003a028c1ad14c1011608c8044808323ec4a2400f883a01a2004c31f1df5001e00586fb010a009400685a90012001c0338041001e0b5c5024041800e0024033803303be002c37d8673019e0214012804115de03a403c845300e10106003800900ce00cc0ef800b0df619cc0678085004a01bc18f80070012019c01981ef00a2021479c82c1008216247f282111af9001e0048085001a01ec57780070dae0214012800b0df616a47db86d4800f0034042800900f63ce411c8fe515de3cec0b582c10646369c00586fb0d6200942d4835f000e02447db8095013a37bc4ff409d8d621b6c7dd8e45142902564f98457141102460068085001201ec6d38f391fca0b041918f3b02d608e41af8aef00161bec01285b90b523ee44d580910daa2ed42088a10812327dc2088a0e80f716e403d809101ce033c4fc898f12ee025450f409180f6033c2dc87190122039c399856113fe28944bd809588a6108a048c00b0df600947b8407b80161bec06780250b521b5c10285570da90026042814f0e3202142d4802500161bec36a808500161bec00480510d62102c03d408b9ad601ca028c08500a2053c00586fb004a16e404580e700161bec35880cf013a2e042c782d71d5a129a045c02504c6002421e821a80a302144a6800d0b72014404580410a6d022e042802500161bec358805115de0244067808b170102462e8858f0b9e27a449d8ead10ad022e2dc80e70e3a27244a04051810a0034012808b01221754028409180161bec2d489848117022c042800b0df619cc067802500ce00cc0ef807900e1022e042800b0df619cc06780250116019c01981df00df01e4037408b90920214006802500a3002c37d80cf0b7216a436a80e70dae1cdc38e805108462592042c4a5002e12940d98ed080df16a436a806f1211) (ReplayFast.packedGroup 6 0xb3433b86df09ce28b42a78500806700540fa8ef51c2e007c67c841f056600cc67b804b00a219bc1a584f500a6015c21c854d0239015e77a80150096053c486820f06b6015c0f38b0280af251424a892880a3107c02886230085014667b882f128a385c02b841f0076010c1618723090e02f402085311911012e00a8e17003e33e40fa8033023201cc0f4821d1c9e14b40568533069228c2019c2b302320adc3b1821d0b1608742598730803f385c08c80150066001c073801f1c9d004e009804b0ac600ca009c0c10ba2122c2548bdb0e161afc009804b00fe03d4019404b89560242009c4ab00f612b4009805109520304025885f00fd0146252808880271294009807d000d004e24580c10ba2177c2f8830d0bca006c27b80950026039c0828086801f168c007404d80122072025c0cf00fd006e0048071029d0026004800700663cec79c8163019208ac026801b0bbe12a470384ad00a1006e004800700663cec0b180c91e7208ac026801b008a012c2ba8c99095a0054028401b809a3cec0648163063e0024003803309ce177400d8e0680a31584036404d9e7208e411b822b1e7605ac16083231b4e0c7c004857100ee0d7c028806900de0132046c0cf10bd01b603680b5012501be0388f690012001c0198853004a01bc14085f280df03e417e404b8bee002400380330ac2139c2d580c9011a27c200dc5ef095a15d406840098ade002402580c100363122004c56f00e2039c033807901a6006c05f80090582381c79c8c99064608ac03780a9014a1bc2037c575011a16bc3d88032801315bc03880091fca0c72004c1f103de034c00d80bf001213ac160806e801307bc10882c1001102fe2b780bf01960c6462482b8803715bc03880e70b5e00cc03384ad003603547a880d90135035606b84ad01ce16bc01980d501b3392403f40d78ade01c46e5836d06b217a409d872a81ab019c04840d381923cea068c475012102f61a88355081d007600e80bd088502362468491011902b629e80ac819f1144056400189060002066c4b1000103260b780008183127c00040bd8936000205cc427000102de0478160816b124423b40b39192079444440b189820002003c007145d02be00388708157001c25740a9800e28ca053c0071095027e00388de813b001c3e4409b800e1eca04cc0070ecd025e0038808812b001c4cb4093800e271a048c00713c5023600389d88113001c5144087800e25fa042c0070f0501fe0038a0280f7001c7c34079800e04ca019c007146900be0038904803b1084000400d8582010a005cebf12c9001e003800b0b72003400a8012801700bc003800d0b7200740058092803b0b0418f8da7060a05ac48b801d19a20a92005c1df000e002c37d86731dea03a2017c007002a00342dc801300161bf400385a900f200cc48087a3005d01e61b38006805f00bc00040498006012201bc9ef03be00da03bcda70582014421a40059a6e19f40ef800480eb3be4000400380062342038c0030ee501be001852280d3000c3f640658006147a031c00319890186001811080bf000c4e840538006075a028c0031aa5012e0018b40808f000c0e840458006179a021c0030b4d00fe0018d0f0b4d00f600180591b2900ee22f80ac8003000450a803d143200ec033800b0df616a42e789cf0ac61b5400a864c807b286400586fb0db6033c50a8b37142100ee50c803b001626243828695011a0cba01dc00d143100de0228356803b000c1608f390112169a007c4ed09de0db405e40038076003c00185b30b620e7c72b900315262ab2007c0030bc2007401e85b303ea012c6ec859d001e00dc0ac8449000600742f0803d0b6607d40258dd9001e00dc0ac80eb1d2e017c2cf858305d900f601e81a3007e00ec001839f159100fe01e8069003a000c00785b10b6a00fc5518a830442228c442811b02be21c201fc1a3007b000c38785e1001e00f413780690b6616c4028403d8fea011c001403b803a021c001401d800603cc2ce807f0895000e039803b0bc2003c2d98003003a07d413582350b6a02ac57d403b8076073402c8dd88077000c039801d803a00ec51e821914e500ee10f8064803b003c5208a75042a2a22001c00f0b6616c42f080030a96400c73d8a51154e007401d8a8504d2087c43d403b801e16cc2f081cb00ed00762d9824703ea003c5538a8504922a5a001c5b30b62000c0fa801d147a007e073807303ce059200ec003007616cc0fa859d00e6087c6a78a78800716740018d4f1485000e01d800300e6087c00e8a7c800700ec00f85130006003c2f0803d0a422b1c479801d04de2a14456803f012e010c560403d8076144c00185b30b3616c42928551070a003c2f0801d04de22b401e8a81157a00fc4998096807b00f45438ac3007e025c021cd811ad900f613c8073043e29fc53c870705b20b7453d818d14d500ee00f85130006003c5538aa11482148454e8aa9007a296454c82d905ba2a6c5368285031a1c1c01d403d801e007453a85b30b6216d42f0809b04de001c0d6401f803a003c00f8a4114ea088c039403b915a2a7a00fc01f00e6088451e801d80b22ce2001c003003a01d401d806f157e00ec525800f15460184541803f156a000c34b8513008500ee03880530076026403d403b80c200ec001805300e200f401f807902fa))) (q (q (ReplayFast.packedGroup 5 0x13d40388001004a0464029852d0e3200b40108817004d001e00a804d001a001c029401b818a006a018c01500020134036402f802a0b640298051052e148402581ba805b17fc0904027928a1154497402195ae12f4272894e803f033c4284017802a005c016801f04120b641e18056803f005c010808300a6143400f8077007d005e07d80ed004e00bc00685df0bba12241688f93002e0f4a013c0c701f600342448509004200b401887bb1f2603b401a8723008602e402a8ece803f01cc008c0270022051200dc14500e5005e1a380590a1a141c00b801b00c21cfc02380b900aa013400f4027903e0ab40958026800f0bdc28180068003023c0004077823e000203ac545000101c604080008013000400480b680df0024405406d80122032034c3330001019e004881a80bf002440a405d9f6a000202bcd910001014e576800080a32b8c000404d85e60002025c5f5000101160048986807f002415c403d8a82000201bc009056500ce2a38000805f171c000402b9f52000200fc009137d007622a893480373fb400040178742000200acb3b0001004600882ac802727bc4b2400f81862512004ccf90001001e02f89e4800b20bc00c88168003003402680870ba6003c012800100fe16b403c85d90cf61a0c003800501cd001e0078009000e021c012807901ce029c4f7400980f201fc2d68001010e003c01280670ba60024073400f837201e403f80950002003c073804d010e00dc073807f001e01e44f780e7014200ba007c025091e01d2004c60519e2022c0174001801200042e9807b01ce003c009807f070202bc05880b91c25004e00780090992039c00080ab00f6174c15f8cdb02320072007c0090992039c00080ab00f6174c15f8e53001a01fc046800f0206001a007c009099201f2004c0970112002400980168013406c04440018012000404340098012021a000c0e7001a01fc00d814f0bca0004247800f036602ba000c0b9019a0324000400f80f20452006ccf7001a003c00f8d3319f2107c1b683590a06109401f8aeb0055003e00f800d19f23fb47cc85c70bbe0d64807802b0ec9003602e841f0d66049400f8367003e005420f8033001e0032019c015003e027c08c8359084a02640428ac5013a026a00fc4a9003e33dc0198ef519f23d8a019c01f1f5e00cc4a580331c2e007c67c8119002a3bd40a7803d05661ee402881f5183900f677a841f002a00f470b801f029e00cc67c811905661ee40288c150b8a00fc022866f009501463dc837d183202ca025c54d06b615ca019c41f003e00cc271805109ce012c4a840518a5a00fc1d0404b8066165470b8119002a) (ReplayFast.packedGroup 4 0x20bc23980ba8013003400a804d001203ec000806d081a00bc005894500e6003c00e8001004a014c29681451316207c0ef804100560774010894a801f0054039804d001203ec000806d081a00bc029804b00c6003c0a281f51bce00cc285801701ed003e00a800b00e600044a2804d104e1154474802b125e01143228930801701cc00a804d081a0004036802700d20094002802f009600a4007811b008a004c0a2832d03be002a009c11b0002009401d802b13f207a4583801280530054026840d000201b40138069004a000c01780530a5a016c0ef8029005600b401a89f9160e00e44fe4035800a000422a897113ae27ba016cae1176208645d74029839e03145704027800600bc0298027023601cc6b7805a804f00540008025000600bc029852d13e601140398067004e0cbc16d868f0d26015c36984ad099e00ec474802b072e27e2013c0670051008e5498014800f0054002804d106e174c4228674800b00bc02982c1063e01c402e80510b42019439a8f3880070054006804d000e00ac093804b00ea008c7d8802f09ea000c038804f052200140188266800b0054026802f000e00ac0258075001a3ec401184f500e200040128119145a009c2538004804f0054003802b001a01340258075009200dc017812700e605145168fb10046)) (q (ReplayFast.packedGroup 3 0x2402580750002003400d40098096001c004807500a600f4002800300170dfc034836e80130054002804d106e01cc417804b000e01d4029803d005e14b401b805f03ea00640518c1b00d604ac15640078062008c029800b1ade00540268009105e001441b800b03be34dc000800d00e600bc0298069000e00cc20783f7103e007c0008860800f0054000800d004a0134004882f0b5e001a005c01500020034012804d001220bc00288370b5e002c034800f0056001c69b810710cd003e0058069005e01cc000840f0021002e00a802f009a01cc029800b00660044000806e80170054000800d004a00140268009106e) (ReplayFast.packedGroup 0 0x25805300060014003803d00ea002c0298007007a00bc0fa80370046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23548 : (runProg 6 (evenMask 217) (s23548,get4 s23548 0) p23548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u27 27),(R Z5784 u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2055 u56 56),(R Z7381 u99 99),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3319⟩,⟨⟨Z189,(R (R Z5081 u84 84) u90 90),Z189,Z189⟩,⟨(R u7 Z1146 7),Z6382,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2342 u125 125),(R (R (R Z7750 u28 28) u99 99) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3595⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R Z6799 u99 99),Z1487,Z1487⟩,(R Z2586 u34 34),Z3862⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R Z5595 u56 56) u120 120),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R Z1790 u43 43),(R Z6985 u99 99),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2935 57),Z4414⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z5841,Z983,Z983⟩,⟨(R u121 Z2115 121),(R (R Z7527 u28 28) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376⟩,⟨⟨Z270,(R (R (R Z5154 u56 56) u84 84) u120 120),Z270,Z270⟩,⟨Z1187,Z6514,Z1187,Z1187⟩,⟨(R u126 Z2386 126),(R (R Z7828 u99 99) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3649⟩,⟨⟨(R u78 Z467 78),(R Z5363 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u127 Z1594 127),(R Z6829 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2646,Z4004⟩,⟨⟨(R u71 Z748 71),Z5665,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1863,Z7066,Z1863,Z1863⟩,(R u121 Z2961 121),Z4524⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4846 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u117 117),Z5986,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u98 Z2180 98),(R (R Z7593 u28 28) u108 108),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3428⟩,⟨⟨(R u71 Z319 71),(R Z5202 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6666,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u127 (R u107 Z2439 107) 127),Z3735⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5398 u90 90),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R Z1654 u94 94),(R Z6867 u99 99),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2694,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨Z811,Z5710,Z811,Z811⟩,⟨(R u98 Z1951 98),(R Z7167 u108 108),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4886 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,Z6114,Z1115,Z1115⟩,⟨Z2261,(R Z7671 u99 99),Z2261,Z2261⟩,Z3512⟩,⟨⟨(R u7 Z337 7),Z5270,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1381 91),(R Z6744 u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2501 u108 108),Z3782⟩,⟨⟨(R Z596 u108 108),Z5544,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u98 Z1752 98),(R Z6897 u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u62 Z2777 62),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨Z866,(R Z5748 u117 117),Z866,Z866⟩,⟨(R u7 Z1992 7),Z7281,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4724 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z954 91),(R (R Z5820 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2069,Z7496,Z2069,Z2069⟩,Z3328⟩,⟨⟨Z194,(R Z5109 u84 84),Z194,Z194⟩,⟨(R u71 Z1161 71),Z6406,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2347 u125 125),(R (R Z7759 u28 28) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3611⟩,⟨⟨(R u65 Z418 65),(R Z5332 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6803,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u98 Z2598 98),Z3868⟩,⟨⟨(R u7 Z719 7),(R (R Z5629 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R Z6999 u28 28),Z1824,Z1824⟩,(R u57 Z2940 57),(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4789 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z996 u28 28),(R (R Z5850 u56 56) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7557 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3385⟩,⟨⟨(R u78 Z290 78),(R Z5172 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1203,Z6530,Z1203,Z1203⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7844 u108 108),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3689⟩,⟨⟨Z481,(R (R (R Z5370 u56 56) u90 90) u120 120),Z481,Z481⟩,⟨Z1606,(R Z6835 u108 108),Z1606,Z1606⟩,(R (R Z2664 u99 99) u123 123),Z4028⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z5684 u56 56) u120 120),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1885,Z7096,Z1885,Z1885⟩,(R u62 (R u57 Z2966 57) 62),(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,Z6006,Z1077,Z1077⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7613 u99 99),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3443⟩,⟨⟨(R u71 Z324 71),Z5229,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R Z6694 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2454,Z3754⟩,⟨⟨Z555,(R (R Z5404 u90 90) u117 117),Z555,Z555⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6883,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R Z2713 u120 120),Z4228⟩,⟨⟨(R u1 Z823 1),Z5725,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1961 98),(R Z7208 u99 99),(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R (R Z3120 u108 108) u123 123),Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4892,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),Z6162,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2295,(R (R Z7693 u28 28) u108 108),Z2295,Z2295⟩,Z3531⟩,⟨⟨(R u7 Z344 7),(R (R Z5274 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6753,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u57 Z2518 57),Z3805⟩,⟨⟨(R u78 Z628 78),Z5559,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u98 Z1756 98),(R Z6910 u99 99),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u62 Z2790 62),Z4379⟩,⟨⟨Z879,(R Z5764 u117 117),Z879,Z879⟩,⟨(R u71 Z2007 71),(R Z7288 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3247 127),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4762 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z5825 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2078,(R Z7508 u108 108),Z2078,Z2078⟩,Z3351⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6422 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2356 62),(R Z7780 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3616⟩,⟨⟨(R u65 Z427 65),(R Z5346 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z6808 u28 28),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,Z2608,Z3876⟩,⟨⟨(R u7 Z725 7),(R (R Z5644 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,(R Z7019 u99 99),Z1828,Z1828⟩,(R u57 Z2944 57),Z4488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1044,Z1044⟩,⟨Z2136,(R Z7581 u99 99),Z2136,Z2136⟩,Z3412⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),Z6594,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u107 Z2428 107),Z3708⟩,⟨⟨(R Z514 u27 27),(R Z5377 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1637,(R Z6843 u28 28),Z1637,Z1637⟩,Z2669,(R Z4124 u84 84)⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z5691,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1919,(R Z7124 u108 108),Z1919,Z1919⟩,(R u126 (R u121 Z2992 121) 126),Z4546⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4865 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),Z6022,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2253,(R Z7628 u108 108),Z2253,Z2253⟩,Z3495⟩,⟨⟨(R u71 Z328 71),Z5248,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6718,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2479 u16 16) u64 64),Z3760⟩,⟨⟨(R u80 Z573 80),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u98 Z1740 98),Z6888,(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R (R Z2718 u84 84) u120 120),Z4248⟩,⟨⟨(R u65 Z847 65),Z5730,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1969 98),(R Z7223 u108 108),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4636 u117 117)⟩⟩,⟨⟨⟨Z162,(R (R Z4901 u56 56) u120 120),Z162,Z162⟩,⟨Z1129,Z6246,Z1129,Z1129⟩,⟨Z2316,(R Z7716 u99 99),Z2316,Z2316⟩,Z3563⟩,⟨⟨(R u71 Z364 71),Z5290,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1427 91),Z6765,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨Z651,(R (R Z5569 u56 56) u120 120),Z651,Z651⟩,⟨(R u98 Z1760 98),(R Z6955 u108 108),(R u98 Z1760 98),(R u98 Z1760 98)⟩,(R u126 Z2818 126),Z4391⟩,⟨⟨Z909,Z5769,Z909,Z909⟩,⟨(R u71 Z2019 71),Z7326,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z4684 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4772,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R (R Z5835 u56 56) u120 120),Z976,Z976⟩,⟨(R Z2082 u120 120),Z7516,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3359⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5141 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z6494 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2377 126),(R (R Z7823 u99 99) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3642⟩,⟨⟨Z440,(R Z5356 u90 90),Z440,Z440⟩,⟨(R u127 Z1588 127),Z6815,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2623,Z3881⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5653,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1838,Z7039,Z1838,Z1838⟩,(R u57 Z2948 57),(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z4835 u56 56) u120 120),Z35,Z35⟩,⟨Z1054,Z5954,Z1054,Z1054⟩,⟨(R Z2160 u34 34),(R Z7588 u28 28),(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z3422⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6646 u99 99),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u127 (R u107 Z2433 107) 127),Z3715⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5390 u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u80 Z1649 80),(R Z6852 u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2680,(R Z4167 u84 84)⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z5699 u56 56) u120 120),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R Z1923 u117 117),(R Z7155 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3071,Z4562⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4880 u56 56) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1106,Z6058,Z1106,Z1106⟩,⟨Z2257,Z7641,Z2257,Z2257⟩,Z3503⟩,⟨⟨(R u71 Z332 71),Z5260,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1372 91),Z6735,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u80 Z2489 80),Z3775⟩,⟨⟨Z580,Z5534,Z580,Z580⟩,⟨(R u98 Z1746 98),Z6892,(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2741,(R Z4286 u90 90)⟩,⟨⟨(R u65 Z854 65),Z5736,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R Z7255 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4642⟩⟩,⟨⟨⟨Z166,(R (R Z5069 u84 84) u117 117),Z166,Z166⟩,⟨(R u7 Z1139 7),(R Z6362 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2321,Z7732,Z2321,Z2321⟩,Z3569⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5295 u56 56) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1464,(R Z6775 u108 108),Z1464,Z1464⟩,(R Z2581 u34 34),Z3854⟩,⟨⟨(R u78 Z683 78),(R (R Z5578 u56 56) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u98 Z1764 98),(R Z6972 u28 28),(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R (R Z2850 u56 56) u63 63),(R Z4408 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5776 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2043,(R (R Z7358 u28 28) u108 108),Z2043,Z2043⟩,(R u127 (R u126 Z3294 126) 127),(R (R Z4698 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4716 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R (R Z5786 u56 56) u120 120),Z940,Z940⟩,⟨Z2057,Z7490,Z2057,Z2057⟩,Z3322⟩,⟨⟨(R Z190 u84 84),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),(R Z6386 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2344 u125 125),(R (R Z7752 u28 28) u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3596⟩,⟨⟨(R u1 Z392 1),(R Z5308 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6800,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u98 Z2589 98),Z3863⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5606,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1791 u43 43),(R Z6988 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2936 57),Z4416⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4781 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R (R Z5844 u56 56) u120 120),Z986,Z986⟩,⟨(R u121 Z2117 121),(R Z7529 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨(R Z272 u14 14),(R Z5155 u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1193,(R Z6518 u108 108),Z1193,Z1193⟩,⟨(R u126 Z2388 126),(R Z7830 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3651⟩,⟨⟨Z470,(R Z5365 u90 90),Z470,Z470⟩,⟨(R u127 Z1595 127),(R Z6832 u99 99),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2652,Z4010⟩,⟨⟨(R u71 Z749 71),Z5666,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1869 u99 99) u108 108),Z7082,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u121 Z2962 121),Z4526⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4847,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u117 117),(R Z5990 u28 28),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2185 u108 108),(R Z7594 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3430⟩,⟨⟨(R u71 Z320 71),(R (R Z5204 u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6670,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u127 Z2443 127),Z3738⟩,⟨⟨Z546,(R (R Z5399 u90 90) u117 117),Z546,Z546⟩,⟨Z1659,(R Z6874 u108 108),Z1659,Z1659⟩,Z2695,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z5713 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1956 98),(R Z7168 u108 108),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4579 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4887,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,Z6126,Z1118,Z1118⟩,⟨Z2262,Z7676,Z2262,Z2262⟩,Z3519⟩,⟨⟨(R u7 Z338 7),Z5271,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1384 91),Z6745,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2507,Z3783⟩,⟨⟨Z599,(R Z5547 u117 117),Z599,Z599⟩,⟨(R u98 Z1753 98),Z6898,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u62 Z2780 62),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨Z869,(R (R Z5750 u56 56) u120 120),Z869,Z869⟩,⟨(R u7 Z1995 7),(R Z7283 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3205 126),(R (R Z4662 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4751 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,Z5821,Z956,Z956⟩,⟨Z2071,(R Z7497 u108 108),Z2071,Z2071⟩,Z3333⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5111 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6409 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2348,(R Z7761 u28 28),Z2348,Z2348⟩,Z3613⟩,⟨⟨(R u65 Z421 65),(R Z5333 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1499 u125 125),Z6804,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2599,Z3873⟩,⟨⟨(R u7 Z720 7),Z5630,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R Z7016 u99 99),Z1825,Z1825⟩,(R u57 Z2941 57),(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4792 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5854 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7566,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3386⟩,⟨⟨(R u78 Z293 78),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1205 u56 56),(R (R Z6554 u28 28) u108 108),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u126 (R u78 Z2394 78) 126),Z3690⟩,⟨⟨(R u78 Z484 78),(R Z5374 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6837,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2665 u99 99) u123 123),(R (R Z4038 u56 56) u120 120)⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5687,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1893,(R Z7097 u28 28),Z1893,Z1893⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4542 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z6014 u108 108),Z1079,Z1079⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R Z7614 u99 99) u108 108),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,Z3446⟩,⟨⟨(R u71 Z325 71),(R Z5231 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6702,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2459,Z3756⟩,⟨⟨Z561,(R (R (R Z5405 u56 56) u90 90) u120 120),Z561,Z561⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6884,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R Z2714 u84 84) u120 120),(R Z4240 u117 117)⟩,⟨⟨(R u65 Z840 65),Z5726,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1962 98),Z7216,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R (R Z3121 u108 108) u123 123),Z4624⟩⟩,⟨⟨⟨Z141,(R (R Z4895 u56 56) u120 120),Z141,Z141⟩,⟨(R Z1126 u94 94),Z6178,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2304,(R Z7695 u28 28),Z2304,Z2304⟩,Z3534⟩,⟨⟨(R u71 Z361 71),Z5275,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z6757 u99 99),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u121 Z2535 121),Z3806⟩,⟨⟨(R u78 Z631 78),(R Z5562 u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u98 Z1757 98),Z6915,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u62 Z2792 62),Z4380⟩,⟨⟨Z882,(R (R Z5765 u56 56) u120 120),Z882,Z882⟩,⟨(R u71 Z2012 71),Z7290,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3257 127),(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R (R Z5829 u56 56) u120 120),Z971,Z971⟩,⟨(R Z2079 u120 120),Z7510,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5134 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6435 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2360 62),Z7785,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3618⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1580 91),(R Z6811 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2613,Z3877⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1835,(R Z7020 u99 99),Z1835,Z1835⟩,(R u57 Z2945 57),Z4492⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4819,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5866 u56 56) u120 120),Z1046,Z1046⟩,⟨Z2149,Z7583,Z2149,Z2149⟩,Z3413⟩,⟨⟨(R u7 Z306 7),(R Z5181 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6630 u99 99),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2429,Z3710⟩,⟨⟨(R Z515 u43 43),(R (R Z5378 u90 90) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u80 Z1638 80),(R (R Z6844 u28 28) u108 108),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2670,(R Z4146 u84 84)⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5693,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R Z1920 u117 117),(R (R Z7133 u28 28) u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 (R u121 Z2996 121) 126),Z4548⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4866,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1101 u30 30),Z6026,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2254,Z7632,Z2254,Z2254⟩,Z3498⟩,⟨⟨(R u71 Z329 71),(R (R Z5255 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1368 91),(R Z6724 u99 99),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R (R Z2480 u16 16) u64 64),Z3762⟩,⟨⟨Z574,(R (R (R Z5415 u56 56) u90 90) u120 120),Z574,Z574⟩,⟨(R u98 Z1741 98),Z6889,(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2722,(R Z4271 u90 90)⟩,⟨⟨(R u65 Z849 65),Z5732,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,Z7236,Z1974,Z1974⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4638 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R Z5060 u84 84),Z163,Z163⟩,⟨(R u7 Z1132 7),Z6350,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2318,Z7721,Z2318,Z2318⟩,Z3564⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5292,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1430 91),Z6766,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2548 121),Z3824⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z5570,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u98 Z1761 98),Z6957,(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R (R Z2821 u117 117) u120 120),Z4392⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5771 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z7333 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z977,Z5838,Z977,Z977⟩,⟨Z2083,(R Z7518 u108 108),Z2083,Z2083⟩,Z3372⟩,⟨⟨Z247,(R (R (R Z5145 u56 56) u84 84) u120 120),Z247,Z247⟩,⟨Z1182,Z6498,Z1182,Z1182⟩,⟨(R u126 Z2380 126),(R Z7824 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3644⟩,⟨⟨Z456,(R Z5358 u90 90),Z456,Z456⟩,⟨(R u127 Z1589 127),Z6816,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2630,Z3895⟩,⟨⟨(R u71 Z742 71),Z5656,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1856 98),Z7040,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u121 Z2951 121),Z4515⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1060,Z5962,Z1060,Z1060⟩,⟨(R Z2161 u34 34),(R (R Z7590 u28 28) u99 99),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3424⟩,⟨⟨(R u7 Z315 7),(R Z5195 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6650 u99 99),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u107 Z2434 107),Z3727⟩,⟨⟨(R u91 Z522 91),(R (R Z5393 u90 90) u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1650,(R Z6864 u99 99),Z1650,Z1650⟩,Z2681,(R Z4172 u84 84)⟩,⟨⟨(R u80 Z802 80),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1924,(R Z7156 u99 99),Z1924,Z1924⟩,Z3079,Z4565⟩⟩,⟨⟨⟨Z88,Z4883,Z88,Z88⟩,⟨Z1108,(R Z6074 u99 99),Z1108,Z1108⟩,⟨Z2258,(R (R Z7645 u28 28) u99 99),Z2258,Z2258⟩,Z3505⟩,⟨⟨(R u71 Z333 71),Z5261,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1373 91),Z6737,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u80 Z2490 80),Z3776⟩,⟨⟨(R u80 Z583 80),Z5535,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u98 Z1749 98),(R Z6894 u99 99),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2743,(R Z4291 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5740 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z7273 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3200 126),Z4644⟩⟩,⟨⟨⟨Z182,(R (R (R Z5070 u56 56) u84 84) u120 120),Z182,Z182⟩,⟨(R u7 Z1141 7),Z6366,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,(R (R Z7737 u28 28) u108 108),Z2334,Z2334⟩,Z3570⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5296,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1469 u30 30),Z6793,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2582,Z3859⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1787 u43 43),Z6976,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u127 Z2868 127),(R (R Z4410 u56 56) u120 120)⟩,⟨⟨(R Z915 u90 90),Z5777,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2048,(R Z7360 u28 28),Z2048,Z2048⟩,(R u126 Z3302 126),(R (R Z4699 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4722 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u27 27),Z5817,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2061,(R Z7491 u28 28),Z2061,Z2061⟩,Z3323⟩,⟨⟨(R Z191 u84 84),(R (R Z5086 u84 84) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1149 7),Z6394,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2345 u125 125),(R (R Z7753 u28 28) u99 99),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3609⟩,⟨⟨(R u1 Z398 1),(R (R Z5310 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6801,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u98 Z2592 98),Z3864⟩,⟨⟨Z705,Z5611,Z705,Z705⟩,⟨Z1818,Z6990,Z1818,Z1818⟩,(R u57 Z2938 57),Z4422⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R (R Z5847 u56 56) u117 117) u120 120),Z989,Z989⟩,⟨(R u121 Z2119 121),(R Z7547 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨(R u78 Z287 78),(R Z5165 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1196,(R Z6519 u108 108),Z1196,Z1196⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7832 u99 99),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3663⟩,⟨⟨(R u78 Z473 78),(R Z5366 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z6833,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,(R (R Z2660 u99 99) u123 123),Z4024⟩,⟨⟨(R u71 Z751 71),(R (R Z5669 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z7084,Z1871,Z1871⟩,(R u121 Z2963 121),Z4528⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4856 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u117 117),Z5994,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u107 Z2228 107),(R Z7595 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3437⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6674 u108 108),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u127 (R u107 Z2444 107) 127),Z3739⟩,⟨⟨Z548,(R (R (R Z5400 u56 56) u90 90) u120 120),Z548,Z548⟩,⟨(R u1 Z1672 1),Z6876,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2700,(R Z4182 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5714 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1957 98),Z7202,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3115,(R (R Z4580 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4890 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R Z6130 u28 28),Z1121,Z1121⟩,⟨(R Z2264 u43 43),(R Z7683 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3524⟩,⟨⟨(R u7 Z340 7),Z5272,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6750,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u57 Z2509 57),Z3801⟩,⟨⟨(R Z620 u14 14),(R (R Z5548 u56 56) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u98 Z1754 98),Z6899,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u62 Z2781 62),(R Z4306 u90 90)⟩,⟨⟨Z875,Z5761,Z875,Z875⟩,⟨(R u7 Z1996 7),Z7285,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3207 126),(R (R Z4663 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4752 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),Z5823,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2074,Z7499,Z2074,Z2074⟩,Z3337⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z6410 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2351 62),(R (R Z7764 u28 28) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3614⟩,⟨⟨(R u65 Z422 65),(R (R Z5336 u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z6805,Z1553,Z1553⟩,(R u98 Z2602 98),Z3874⟩,⟨⟨(R u7 Z722 7),(R (R Z5635 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,(R Z7017 u99 99),Z1826,Z1826⟩,(R u57 Z2942 57),Z4462⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4793 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1030,Z1030⟩,⟨(R u121 Z2126 121),(R Z7568 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨Z296,(R Z5176 u84 84),Z296,Z296⟩,⟨Z1210,(R Z6562 u28 28),Z1210,Z1210⟩,Z2401,Z3691⟩,⟨⟨(R Z490 u90 90),(R Z5375 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6838,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2666,(R (R Z4040 u56 56) u120 120)⟩,⟨⟨(R u80 Z791 80),Z5688,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1894,Z7102,Z1894,Z1894⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4863,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1082,(R Z6015 u108 108),Z1082,Z1082⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R Z7616 u99 99),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,Z3447⟩,⟨⟨(R u71 Z326 71),Z5241,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6710,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R Z2475 u64 64),Z3757⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5406 u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1703 65),Z6885,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z5728 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1963 98),(R Z7217 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z3123 u108 108),Z4627⟩⟩,⟨⟨⟨Z160,(R (R (R Z4898 u56 56) u117 117) u120 120),Z160,Z160⟩,⟨(R Z1127 u94 94),Z6190,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2310,(R Z7713 u99 99),Z2310,Z2310⟩,Z3546⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5285,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6759,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u121 Z2541 121),Z3818⟩,⟨⟨(R u78 Z632 78),(R (R Z5563 u56 56) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u98 Z1758 98),Z6920,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u126 Z2815 126),Z4382⟩,⟨⟨Z887,Z5766,Z887,Z887⟩,⟨(R u71 Z2013 71),Z7314,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z4682 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4768 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R (R (R Z5832 u56 56) u117 117) u120 120),Z973,Z973⟩,⟨(R Z2080 u120 120),(R Z7512 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z6466 u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2362 62),(R (R Z7819 u99 99) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3619⟩,⟨⟨(R u65 Z431 65),(R Z5352 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1583 127),Z6813,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2619,Z3878⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5648 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1836,(R Z7023 u108 108),Z1836,Z1836⟩,(R u57 Z2946 57),(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4822 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1050,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1050,Z1050⟩,⟨(R Z2157 u34 34),(R Z7584 u108 108),(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3415⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6638 u99 99) u108 108),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u127 Z2430 127),Z3712⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u80 Z1640 80),(R Z6846 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2674,(R Z4150 u84 84)⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R Z5695 u56 56) u120 120),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R Z1921 u117 117),(R Z7153 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 (R u121 Z2997 121) 126),Z4558⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z6030,Z1103,Z1103⟩,⟨Z2255,Z7637,Z2255,Z2255⟩,Z3500⟩,⟨⟨(R u71 Z330 71),Z5256,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1369 91),(R Z6727 u108 108),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2482,Z3763⟩,⟨⟨(R u80 Z577 80),Z5519,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u98 Z1743 98),Z6890,(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2735,(R Z4275 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5734 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,(R Z7244 u108 108),Z1977,Z1977⟩,(R u62 Z3181 62),(R (R Z4639 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z5061 u84 84),Z164,Z164⟩,⟨(R u7 Z1135 7),Z6358,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2319,(R Z7723 u108 108),Z2319,Z2319⟩,Z3566⟩,⟨⟨(R u71 Z366 71),Z5293,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6768,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2556 u117 117),Z3830⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5573 u117 117),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u98 Z1762 98),(R Z6961 u28 28),(R u98 Z1762 98),(R u98 Z1762 98)⟩,Z2825,Z4399⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5772,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2030,Z7337,Z2030,Z2030⟩,(R u127 (R u126 Z3291 126) 127),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R Z5839 u117 117),Z980,Z980⟩,⟨(R u57 Z2089 57),Z7520,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373⟩,⟨⟨(R Z268 u14 14),(R Z5149 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1183,(R Z6506 u99 99),Z1183,Z1183⟩,⟨(R u126 Z2382 126),(R Z7825 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1590 91),Z6817,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2632,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z5660 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1857 98),Z7042,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u121 Z2952 121),Z4516⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,Z5974,Z1070,Z1070⟩,⟨(R Z2162 u34 34),(R Z7591 u28 28),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3425⟩,⟨⟨(R u7 Z317 7),(R Z5197 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z6654,Z1235,Z1235⟩,(R u127 Z2435 127),Z3732⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u80 Z1651 80),(R (R Z6865 u99 99) u108 108),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2682,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u80 Z803 80),(R (R Z5705 u56 56) u120 120),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1928,(R Z7163 u108 108),Z1928,Z1928⟩,(R Z3092 u64 64),Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,Z6078,Z1112,Z1112⟩,⟨Z2259,(R (R Z7648 u28 28) u108 108),Z2259,Z2259⟩,Z3506⟩,⟨⟨Z334,(R (R Z5265 u56 56) u120 120),Z334,Z334⟩,⟨(R u91 Z1375 91),(R Z6741 u99 99),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u80 Z2495 80),Z3778⟩,⟨⟨(R u80 Z584 80),(R (R Z5539 u56 56) u120 120),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u98 Z1750 98),Z6895,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2744,(R Z4296 u90 90)⟩,⟨⟨Z859,(R (R Z5744 u56 56) u120 120),Z859,Z859⟩,⟨(R u7 Z1987 7),(R (R Z7274 u99 99) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3201 126),Z4651⟩⟩,⟨⟨⟨Z185,(R Z5071 u84 84),Z185,Z185⟩,⟨(R u7 Z1143 7),(R Z6374 u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2336,(R Z7739 u28 28),Z2336,Z2336⟩,Z3589⟩,⟨⟨(R u71 Z370 71),(R (R Z5300 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u30 30),Z6795,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2584 u34 34),Z3860⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5582 u117 117),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1788,(R Z6978 u108 108),Z1788,Z1788⟩,(R u127 Z2869 127),(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5780 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2052,(R Z7377 u99 99),Z2052,Z2052⟩,(R u126 Z3303 126),(R (R (R Z4710 u56 56) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4723 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z943 u27 27),(R Z5819 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2067,(R Z7494 u99 99),Z2067,Z2067⟩,Z3326⟩,⟨⟨(R Z192 u84 84),(R Z5108 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1158 71),Z6398,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2346 u125 125),(R Z7757 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3610⟩,⟨⟨(R u65 Z415 65),(R Z5330 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6802 u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u98 Z2596 98),Z3866⟩,⟨⟨(R u7 Z716 7),(R (R Z5614 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R (R Z6994 u28 28) u99 99),Z1823,Z1823⟩,(R u57 Z2939 57),Z4442⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4787 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z992 u28 28),(R Z5848 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7548 u99 99) u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3382⟩,⟨⟨(R u78 Z288 78),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1199,Z6526,Z1199,Z1199⟩,⟨(R u126 Z2391 126),Z7835,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3675⟩,⟨⟨(R u78 Z479 78),(R (R Z5369 u90 90) u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z6834,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,(R (R Z2663 u99 99) u123 123),Z4027⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5670,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1879,Z7090,Z1879,Z1879⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4536⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4857,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z6002 u99 99),Z1076,Z1076⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R Z7596 u28 28),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,Z3441⟩,⟨⟨(R u71 Z322 71),(R Z5206 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z6682,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u127 (R u107 Z2446 107) 127),Z3741⟩,⟨⟨Z550,(R Z5401 u90 90),Z550,Z550⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6879 u108 108),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2706,Z4215⟩,⟨⟨(R u1 Z819 1),Z5715,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1959,Z7204,Z1959,Z1959⟩,(R (R Z3118 u108 108) u123 123),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4891 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R Z6142 u99 99),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2267 u43 43),(R Z7691 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3528⟩,⟨⟨(R u7 Z341 7),(R Z5273 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6751,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u57 Z2512 57),Z3803⟩,⟨⟨(R Z621 u14 14),Z5549,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u98 Z1755 98),Z6900,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u62 Z2789 62),(R Z4308 u90 90)⟩,⟨⟨Z877,Z5762,Z877,Z877⟩,⟨(R u7 Z1997 7),(R Z7287 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R (R Z4664 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4754 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R Z5824 u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2077 u120 120),Z7500,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3341⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z6411 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2354 62),(R Z7768 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3615⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1574 u27 27),Z6807,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u98 Z2605 98),Z3875⟩,⟨⟨(R u7 Z723 7),(R (R Z5640 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R (R Z7018 u99 99) u108 108),Z1827,Z1827⟩,(R u57 Z2943 57),Z4484⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5860 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R Z7578 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R u7 Z302 7),(R Z5178 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R Z6574 u99 99),Z1222,Z1222⟩,(R Z2423 u43 43),Z3696⟩,⟨⟨Z493,(R Z5376 u90 90),Z493,Z493⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z6841 u28 28) u99 99),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2668,Z4042⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R Z5690 u56 56) u120 120),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1899,(R Z7103 u108 108),Z1899,Z1899⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4544 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4864 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z6018,Z1088,Z1088⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R Z7623 u108 108),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,Z3489⟩,⟨⟨(R u71 Z327 71),Z5245,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),Z6713,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R Z2477 u16 16) u64 64),Z3759⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u65 Z1704 65),Z6887,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),(R (R Z5729 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1966,(R Z7220 u99 99),Z1966,Z1966⟩,(R u62 (R u57 Z3129 57) 62),Z4632⟩⟩,⟨⟨⟨Z161,(R Z4899 u117 117),Z161,Z161⟩,⟨(R Z1128 u94 94),(R Z6194 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2313,(R (R Z7714 u99 99) u108 108),Z2313,Z2313⟩,Z3550⟩,⟨⟨(R u71 Z363 71),(R (R Z5289 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1426 91),(R Z6760 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2542 121),Z3821⟩,⟨⟨(R u78 Z635 78),Z5564,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u98 Z1759 98),Z6926,(R u98 Z1759 98),(R u98 Z1759 98)⟩,(R u126 Z2816 126),Z4383⟩,⟨⟨Z897,Z5768,Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z7322 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z4683 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4771,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z974,(R Z5833 u117 117),Z974,Z974⟩,⟨(R Z2081 u120 120),(R Z7515 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3357⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5140 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z6486,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2365 62),(R Z7821 u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3620⟩,⟨⟨Z436,(R Z5353 u90 90),Z436,Z436⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z6814 u108 108),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,Z2620,Z3879⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5650 u56 56) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1837,(R Z7032 u108 108),Z1837,Z1837⟩,(R u57 Z2947 57),(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4823 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,Z5947,Z1051,Z1051⟩,⟨Z2159,Z7586,Z2159,Z2159⟩,Z3420⟩,⟨⟨(R u7 Z309 7),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1232 u120 120),(R Z6642 u99 99),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u107 Z2432 107),Z3713⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5380 u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1641,(R Z6849 u99 99),Z1641,Z1641⟩,Z2675,(R Z4162 u84 84)⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z5696,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R Z1922 u117 117),(R (R Z7154 u99 99) u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3020 57),Z4559⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4879 u117 117),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1105,Z6046,Z1105,Z1105⟩,⟨Z2256,(R Z7639 u108 108),Z2256,Z2256⟩,Z3501⟩,⟨⟨(R u71 Z331 71),Z5258,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1370 91),Z6734,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2488,Z3764⟩,⟨⟨(R u80 Z578 80),(R (R Z5529 u56 56) u120 120),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u98 Z1744 98),(R Z6891 u28 28),(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2740,(R Z4283 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5735 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),Z7246,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z3191 62),(R (R Z4640 u56 56) u120 120)⟩⟩,⟨⟨⟨Z165,(R Z5066 u84 84),Z165,Z165⟩,⟨(R u7 Z1137 7),Z6359,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2320,(R Z7728 u108 108),Z2320,Z2320⟩,Z3568⟩,⟨⟨(R u71 Z367 71),(R Z5294 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R Z6772 u99 99),Z1461,Z1461⟩,Z2560,Z3833⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R (R Z5574 u56 56) u120 120),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u98 Z1763 98),(R Z6964 u99 99),(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R (R Z2849 u56 56) u63 63),Z4404⟩,⟨⟨(R Z913 u84 84),(R Z5775 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2041,Z7347,Z2041,Z2041⟩,(R u127 (R u126 Z3293 126) 127),(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4777,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R (R Z5840 u56 56) u120 120),Z982,Z982⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7521,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3375⟩,⟨⟨(R Z269 u14 14),(R Z5150 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1184,Z6510,Z1184,Z1184⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z7827 u99 99) u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3647⟩,⟨⟨(R Z462 u14 14),(R Z5361 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z6822 u99 99),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,Z2640,(R Z3978 u84 84)⟩,⟨⟨(R u71 Z746 71),Z5661,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1860 98),Z7051,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u121 Z2953 121),Z4523⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4843,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),Z5978,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u98 Z2171 98),(R Z7592 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3427⟩,⟨⟨(R u71 Z318 71),(R Z5201 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z6658 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2438 107),Z3733⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5397 u90 90),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u80 Z1652 80),(R Z6866 u99 99),(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2686,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R u80 Z809 80),Z5709,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1949 u34 34),Z7165,(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R (R Z3093 u28 28) u64 64),(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4885 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z6094,Z1114,Z1114⟩,⟨Z2260,(R Z7650 u28 28),Z2260,Z2260⟩,Z3510⟩,⟨⟨(R u7 Z335 7),Z5266,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1379 91),Z6743,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u80 Z2500 80),Z3780⟩,⟨⟨(R u80 Z589 80),Z5540,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u98 Z1751 98),Z6896,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2772,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨⟨Z864,(R (R (R Z5747 u56 56) u117 117) u120 120),Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z7276 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3202 126),Z4652⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5075 u84 84) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1145 7),Z6378,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2339,(R (R Z7749 u28 28) u99 99),Z2339,Z2339⟩,Z3591⟩,⟨⟨Z387,Z5301,Z387,Z387⟩,⟨(R Z1472 u30 30),(R Z6796 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2585 u34 34),Z3861⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R (R Z5584 u56 56) u120 120),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R Z1789 u43 43),Z6980,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4412 u56 56) u120 120)⟩,⟨⟨Z917,(R (R (R Z5783 u56 56) u117 117) u120 120),Z917,Z917⟩,⟨(R Z2053 u56 56),(R (R Z7379 u99 99) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3318,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23548 ok23548)
