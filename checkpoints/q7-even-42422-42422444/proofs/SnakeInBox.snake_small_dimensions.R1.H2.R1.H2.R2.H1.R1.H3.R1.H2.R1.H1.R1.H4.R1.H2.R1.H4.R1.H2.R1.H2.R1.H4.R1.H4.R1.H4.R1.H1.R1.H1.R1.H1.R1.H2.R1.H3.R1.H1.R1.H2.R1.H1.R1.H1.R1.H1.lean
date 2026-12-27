import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 7010510420318724866056) (lf 57349)) (node (lf 2617548835) (lf 1035911484024356888) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 109955995140148) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030211084387) (lf 134699302060040) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 738667311682322444) (lf 79791760533807327459983364)) (node (lf 90068884532267570048622602) (lf 15435874356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396576851988690042896) (lf 126450682822710) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 137998776270870) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 15301640203) (lf 7010510430214329516058) (lf 11879456905)) (node (lf 1387172460461703188) (lf 136354072559706) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52233044189211) (lf 1035947767908483136) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105593) (lf 1130500274633703462) (lf 2105593) (lf 2105593))) (node (node (lf 12416393365) (lf 126453166161984) (lf 104465953325118) (lf 12416393365)) (node (lf 5570601027) (lf 1026943867054456872) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457250336) (lf 9150593983432754987092) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 1130525565817438282) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335429) (lf 3539291) (lf 855785093397463048) (lf 1335429)) (node (lf 29140078370853) (lf 8412634115505134338072) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416455883) (lf 1144024264971190324) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 1130494775330652172) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 10200743947) (lf 7010483405318030360596) (lf 1400971)) (node (lf 11068532859376786292772) (lf 12482773050) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728659) (lf 119853881704502) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 137999044706330) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 109960491499560) (lf 909828290536620064) (lf 14161207443)) (node (lf 1531963) (lf 139654620758136) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 918844282260521032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 1130514568553513002) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 1026932871938015243) (lf 8781560015069509140550) (lf 120409073901723)) (node (lf 55531042054213) (lf 1026915279751774252) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 9371954915616207143002) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 6493884492663606050824) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 8781532959386884407304) (lf 2483101701)) (node (lf 30239321546787) (lf 13690830888) (lf 30239321546787) (lf 30239321546787)) (node (lf 100344827939109294114947140) (lf 1026940568519524404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452495) (lf 137998105378828) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647185) (lf 425991) (lf 101165002719252) (lf 647185)) (node (lf 846773498580074636) (lf 15301640256) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728711) (lf 102261695447098) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 1130512368859136032) (lf 2089211) (lf 2089211))) (node (node (lf 954846693886673028) (lf 126453166161972) (lf 891802891542118436) (lf 954846693886673028)) (node (lf 9224227824150619963546) (lf 112155286749224) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 8412670172889455689804) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 134703731900490) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1035953267949748324) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 8265096202707324796972) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 9372063005305799114848) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 828744803935240200) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 6272559594774731063308) (lf 13221798021)) (node (lf 26940786663433) (lf 119858310889516) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 139646433312820) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 134700107169812) (lf 679987) (lf 679987))) (node (node (lf 927828394321723526) (lf 13422911560) (lf 855785094336987158) (lf 927828394321723526)) (node (lf 91880723694654925561987088) (lf 125358016593996) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2040033) (lf 9371972912422530613306) (lf 2040033) (lf 2040033)) (node (lf 2089087) (lf 1130507971080994852) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 900822189384204346) (lf 7305766428382346068006) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 136347495432232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862875) (lf 9371972922318135263308) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 1130534361105285182) (lf 3244315) (lf 3244315))) (node (node (lf 35736342700049) (lf 112160387203096) (lf 35736342700049) (lf 35736342700049)) (node (lf 13893181639) (lf 1035922479409578028) (lf 13893181639) (lf 13893181639)) (node (lf 1108012517094375590) (lf 1130491476527284232) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162439) (lf 8191047997842755108872) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3277139) (lf 747672310303211528) (lf 548869)) (node (lf 11208532131) (lf 837753097467379736) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 123151745286196) (lf 13490495625) (lf 13490495625)) (node (lf 59930564976683) (lf 1103463281961631756) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 684626317392527492) (lf 3539325) (lf 882806691430170636) (lf 684626317392527492)) (node (lf 94569476931722) (lf 12482723894) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 1008916274136809526) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 1130491477735243802) (lf 958517) (lf 958517))) (node (node (lf 1543675923) (lf 1106026) (lf 855785094605422618) (lf 1543675923)) (node (lf 34638307581975) (lf 15033253984) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 1026943867054456896) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 1130512369261789222) (lf 3195139) (lf 3195139))) (node (node (lf 12416393353) (lf 954873081225707592) (lf 891820490707484740) (lf 12416393353)) (node (lf 14161584323) (lf 1035953265466703912) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 9150611997831264501844) (lf 15101304993) (lf 15101304993)) (node (lf 3195179) (lf 16442523728) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3277151) (lf 101164197412872) (lf 1335431)) (node (lf 55528894341157) (lf 8412697165899917639704) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300426) (lf 1026932871938015284) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 1103486371706159116) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797105876965343236) (lf 900803497686532120) (lf 6125057704176870785044) (lf 9887797105876965343236)) (node (lf 103915728511147) (lf 119859250413626) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132995625029) (lf 1144037459110920246) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023655) (lf 1103472079396962336) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 9329000488) (lf 882793494874718240) (lf 1220629)) (node (lf 11585104751532957843482) (lf 1116987273641295912) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029609626) (lf 954873079279550536) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 1130534359763107882) (lf 3227913) (lf 3227913))) (node (node (lf 981886983952621706) (lf 1026937272333533268) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 97926681115943860034904068) (lf 981879282806997036) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 59930430971941) (lf 9150621008329054142554) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375413) (lf 5903624711100845686792) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 891787499989942280) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 15301640232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1026943867054456884) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819056) (lf 1103469879568367636) (lf 17181819056) (lf 17181819056))) (node (node (lf 647199) (lf 442375) (lf 891794097059708948) (lf 647199)) (node (lf 7449485359) (lf 17046683712) (lf 7449485359) (lf 7449485359)) (node (lf 1826967) (lf 8412616119798322495546) (lf 1826967) (lf 1826967)) (node (lf 893021) (lf 1103503965234642976) (lf 893021) (lf 893021))) (node (node (lf 30238650343447) (lf 102263909990454) (lf 7010528451209908797478) (lf 30238650343447)) (node (lf 12685099180) (lf 7113981992) (lf 12685099180) (lf 12685099180)) (node (lf 1008927827197329612) (lf 9371900864724097204300) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178773) (lf 134705074077790) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 1144040758518464614) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 9150539918246993887276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 1144039658134257764) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 675614716265152520) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3252619) (lf 7231790286609372577804) (lf 319495)) (node (lf 57727649128485) (lf 11543593004) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 954865381221548086) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1103469879702585366) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 14228185172) (lf 7305793441184017317910) (lf 3288473613)) (node (lf 11879678096) (lf 139651667968076) (lf 11879678096) (lf 11879678096)) (node (lf 2039961) (lf 954873077803057216) (lf 2039961) (lf 2039961)) (node (lf 14093884496544902398014) (lf 1130512369127571492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261025489527668744) (lf 1008908577555300359) (lf 891803991053746214) (lf 1261025489527668744)) (node (lf 12819316894) (lf 1117002666804314152) (lf 12819316894) (lf 12819316894)) (node (lf 14967070927) (lf 1117004865827848268) (lf 14967070927) (lf 14967070927)) (node (lf 3178785) (lf 1130525565414785092) (lf 3178785) (lf 3178785))) (node (node (lf 10625612834976808763408) (lf 125354526933016) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15503843527) (lf 102258474139700) (lf 15503843527) (lf 15503843527)) (node (lf 57731273498697) (lf 1130500272620437512) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293511) (lf 7305631303900850290696) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3473749) (lf 6494019600652427411464) (lf 548875)) (node (lf 11476983971) (lf 7527109335172172431384) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 136347495432244) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 1130485979237498892) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 900803498022609030) (lf 3441023) (lf 891789699013197836) (lf 900803498022609030)) (node (lf 1417261) (lf 14227767350) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 1117004865827602486) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 1130496975293464602) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 16643981323) (lf 828752502127362080) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 15301689444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961242) (lf 1117018059967332416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 137999850209318) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707987) (lf 1008916277022687304) (lf 108863999836230) (lf 50031738707987)) (node (lf 15235342531) (lf 1144040757645852712) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 9371981933915436531796) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 1130534363252768862) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3408225) (lf 855758701360300040) (lf 1597579)) (node (lf 125905692565637) (lf 9371972893730832941080) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1144026463994478644) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 1130512367516958732) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95117487743109) (lf 83571944275992) (lf 828753600833699860) (lf 95117487743109)) (node (lf 103915728511141) (lf 12483117114) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308438262509879316) (lf 1144039658134208566) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 1130496975696117792) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10182836929063844724740) (lf 1026915282369413164) (lf 6494001601647080685604) (lf 10182836929063844724740)) (node (lf 105016045559963) (lf 119852807651368) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321755) (lf 8486529204579442917448) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 138000521101360) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 1117009264881107028) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 981879282807078956) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 9372063002007264231514) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 7231790284410349322248) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3506539) (lf 909801898499457032) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 17046683688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120960038027404) (lf 1144037459110920244) (lf 120960038027404) (lf 120960038027404)) (node (lf 1007735) (lf 1130494775867523092) (lf 1007735) (lf 1007735))) (node (node (lf 1187975) (lf 12482723847) (lf 7010456384819777716246) (lf 1187975)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (node (lf 16577716423) (lf 8265123232001670463546) (lf 16577716423) (lf 16577716423)) (node (lf 2056381) (lf 1103473179177041956) (lf 2056381) (lf 2056381))) (node (node (lf 10256632915856606773254) (lf 116557292929078) (lf 855785095410728998) (lf 10256632915856606773254)) (node (lf 69823350956091) (lf 981886979388424232) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 9150566957436944203852) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 1130511271360757822) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 1144050654123114616) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 8486484153190006341676) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 127008828350631) (lf 138002266234954) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408193) (lf 6051225685288554807304) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 3449251) (lf 8191020978444014092300) (lf 1368199)) (node (lf 10920940888539839889416) (lf 12482723892) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040714443) (lf 102261695397942) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1130496975025029142) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 14630469643) (lf 82470352060438) (lf 5435957257)) (node (lf 3557187619) (lf 126458065109076) (lf 3557187619) (lf 3557187619)) (node (lf 14295834777) (lf 112157300195392) (lf 14295834777) (lf 14295834777)) (node (lf 140203773386943) (lf 137999715794980) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805780631) (lf 1116994971498381370) (lf 891806190077001770) (lf 10805780631)) (node (lf 139650796044446) (lf 1008922871206674472) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612319) (lf 8412697198885266473044) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326241) (lf 134703462613062) (lf 3326241) (lf 3326241))) (node (node (lf 123705863954585) (lf 139648178307096) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259987013) (lf 7113982004) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273269289) (lf 1103489669972656136) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260747) (lf 6125057697579801018376) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 7453250292487068925960) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1143997876692058136) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1026930672914726964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 1130491476795719692) (lf 7315742821) (lf 7315742821))) (node (node (lf 352267) (lf 102263909990407) (lf 8191029990041315360788) (lf 352267)) (node (lf 24741897609229) (lf 15435874358) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 116555346772022) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1130507970409906202) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 17046683659) (lf 828759099197227040) (lf 12013707411)) (node (lf 16644513944) (lf 136354877866086) (lf 16644513944) (lf 16644513944)) (node (lf 122610379350171) (lf 1144050653250650176) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 138001058709546) (lf 3350935) (lf 3350935))) (node (node (lf 10404369013426299748362) (lf 1117002668079775816) (lf 12348883024) (lf 10404369013426299748362)) (node (lf 46734143692867) (lf 918828887084269612) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789603) (lf 8412724223781565628506) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 5682227753418909384712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7305793433487435923464) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 442408) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162629) (lf 116555346772020) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538181550126) (lf 137998105182220) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774698310208405636) (lf 1138728) (lf 891813891221798932) (lf 774698310208405636)) (node (lf 846773498580123812) (lf 13690830912) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 117112149942421) (lf 1144050653250650166) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 138001058627616) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235077) (lf 109960491499572) (lf 855785095276511268) (lf 117108257235077)) (node (lf 105015911211163) (lf 136347495333928) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 9150620998433449492552) (lf 6510321741) (lf 6510321741)) (node (lf 3293453) (lf 138001461477438) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 1026943869403299936) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 8486421102795223040044) (lf 112713432342661) (lf 112713432342661)) (node (lf 134155788370116) (lf 9371972933313251541088) (lf 134155788370116) (lf 134155788370116)) (node (lf 3424567) (lf 8191020976244990836744) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3260783) (lf 5682263784414951669772) (lf 11074117765)) (node (lf 126455045701766) (lf 11543248940) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 1144039658134208564) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 1130507970007253012) (lf 1007699) (lf 1007699))) (node (node (lf 1695883) (lf 524299) (lf 7305631311597431685142) (lf 1695883)) (node (lf 26941189365801) (lf 136352864600136) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745097) (lf 9371927876426256826426) (lf 1745097) (lf 1745097)) (node (lf 2007261) (lf 1130500274499485732) (lf 2007261) (lf 2007261))) (node (node (lf 10671546515) (lf 136348770959414) (lf 101166210482214) (lf 10671546515)) (node (lf 69823216705591) (lf 116553870213160) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 9150593979034708475980) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 138001460625470) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 10200989720) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 8486511174787770613804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1103464381204840456) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 7231817306008113594376) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 6051252709085342334988) (lf 40133852274697)) (node (lf 58827831877675) (lf 14227767348) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750412361) (lf 112155286831158) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056371) (lf 1130507970141470742) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 15033171979) (lf 738675006653104154) (lf 9731940489)) (node (lf 12550824083) (lf 123159932829786) (lf 12550824083) (lf 12550824083)) (node (lf 16711950489) (lf 1035944469373550656) (lf 16711950489) (lf 16711950489)) (node (lf 9408965512754617893054) (lf 137999715991588) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101715631349909) (lf 112159514787904) (lf 891809490222497840) (lf 101715631349909)) (node (lf 175926222913568) (lf 1008926169741606952) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051105) (lf 9371927890719907987540) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309861) (lf 138001997692998) (lf 3309861) (lf 3309861))) (node (node (lf 123156108132496) (lf 954846689523728408) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729259986953) (lf 981886979388424244) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 134699301863432) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457357) (lf 7305649318299359805448) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 7231871349203642138632) (lf 90117)) (node (lf 2885984291) (lf 1116976278524985368) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 112155286831156) (lf 13490512069) (lf 13490512069)) (node (lf 61030211084363) (lf 137997836943368) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 828753600296828940) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 868404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632502292496) (lf 7114063926) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991349) (lf 1130525562327777302) (lf 991349) (lf 991349))) (node (node (lf 11879587985) (lf 15301959780) (lf 7305658335394219212826) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 139652607492186) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133398278219) (lf 119853881704512) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105569) (lf 134702523793446) (lf 2105569) (lf 2105569))) (node (node (lf 101715631349897) (lf 136348770959424) (lf 999903583229689918) (lf 101715631349897)) (node (lf 5033746499) (lf 1035951066443415592) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401323032608) (lf 9371954912317672259668) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326247) (lf 138002266128458) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597573) (lf 3162463) (lf 882806691161735176) (lf 1597573)) (node (lf 55528357437477) (lf 9150503878454858579992) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 954875276826345524) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 1130496974353940492) (lf 7315497005) (lf 7315497005))) (node (node (lf 1663115) (lf 10201686040) (lf 7305631310497920057364) (lf 1663115)) (node (lf 11068532857727317475340) (lf 109963645616186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 1117012562409111606) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 1130525562596212762) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 112159514787880) (lf 101165807829024) (lf 12013756563)) (node (lf 34638576050203) (lf 94562295316520) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 9150503904843137646664) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 138000118448170) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1035940073810214988) (lf 999907975907491910) (lf 120409073868947)) (node (lf 55531042086981) (lf 94565113954348) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162520101) (lf 1026940568922259546) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260721) (lf 7010393326728413020168) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 7453376393276635529224) (lf 4630585349)) (node (lf 56628003282983) (lf 14227767336) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344237589254090412032012) (lf 1035947767908483124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017630414) (lf 1103512759985618956) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 385035) (lf 1105972) (lf 7305793440084505690132) (lf 385035)) (node (lf 3288719403) (lf 15435874368) (lf 3288719403) (lf 3288719403)) (node (lf 1728663) (lf 1116994970222854202) (lf 1728663) (lf 1728663)) (node (lf 2056411) (lf 1130514567882424352) (lf 2056411) (lf 2056411))) (node (node (lf 116558232961156) (lf 9329000500) (lf 891802893152731172) (lf 116558232961156)) (node (lf 9224218816401005428890) (lf 116553870131240) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305045) (lf 8486457149184428113996) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 138002266783818) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1117018061242564708) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 8412670155297269645356) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 9150621013826612281444) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440955) (lf 7010438362724686807048) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3359091) (lf 6493920523659648335884) (lf 1105927)) (node (lf 57727649128487) (lf 123156845821996) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 1144050653250650164) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 137998642053140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 13690830859) (lf 101165136936982) (lf 1187857)) (node (lf 11215841098488869093392) (lf 126457528238156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843353) (lf 9371981919621785370682) (lf 1843353) (lf 1843353)) (node (lf 69826438225983) (lf 1103489671851704356) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 918836587893719098) (lf 7453340380972290916390) (lf 18143619768329)) (node (lf 96114251527134608856825886) (lf 139646432968744) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321423) (lf 1035940071595622476) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 1130512371275055172) (lf 3277083) (lf 3277083))) (node (node (lf 53328528744465) (lf 116558433779736) (lf 53328528744465) (lf 53328528744465)) (node (lf 127007486189767) (lf 9150620983040286703660) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 1130493675550572552) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211591) (lf 693629116385280008) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3375445) (lf 8191102041038283653128) (lf 548871)) (node (lf 11476967587) (lf 83567179120664) (lf 11476967587) (lf 11476967587)) (node (lf 110514207752328) (lf 125351036977204) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076801067) (lf 666609718919331852) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 909828289194442764) (lf 7379382255801213173892)) (node (lf 102266125508746) (lf 524342) (lf 102266125508746) (lf 102266125508746)) (node (lf 6107603027) (lf 1144024264971190326) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 1103472078994309146) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 868363) (lf 7453340374375221149722) (lf 1812111379)) (node (lf 65425170161703) (lf 136354475212896) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 1144037459110920256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 1130514568285077542) (lf 3219847) (lf 3219847))) (node (node (lf 6789122479188201341064) (lf 954873081494143048) (lf 909834889216999492) (lf 6789122479188201341064)) (node (lf 15235326147) (lf 1117018059967332392) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564941984) (lf 9371972926716181774420) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244331) (lf 16845176912) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3318163) (lf 7231979435594699227144) (lf 1597575)) (node (lf 55528894275589) (lf 9150566928849641881624) (lf 55528894275589) (lf 55528894275589)) (node (lf 981896882577490058) (lf 1035940071326974004) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 1130507969470382092) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017446539126980612) (lf 918817895927611416) (lf 828752501322055700) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 123157785346106) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995624981) (lf 1035953265466703926) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 1130493677161185312) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122323) (lf 136348770959400) (lf 891800692518862880) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 4295393320) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 9371900862525073948744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 1130507971886301232) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 1026937269984591883) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 112713432342723) (lf 1026915279751790636) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 9371981937213971415130) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 6051198663690790535176) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 8781541966586139164680) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 15435874344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1035951066443415604) (lf 121509793849485) (lf 121509793849485)) (node (lf 1949872) (lf 1130491477332590612) (lf 1949872) (lf 1949872))) (node (node (lf 647215) (lf 1105974) (lf 909808493958610964) (lf 647215)) (node (lf 3154468903) (lf 112163608428616) (lf 3154468903) (lf 3154468903)) (node (lf 2023623) (lf 9371846811632964010042) (lf 2023623) (lf 2023623)) (node (lf 1711434936395595868) (lf 1130525562998865952) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 84022336846697872777953286) (lf 4295409675) (lf 7453250308979743342630) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 136347495350312) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8265123241897275113548) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 138003608961118) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 136348502524010) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 9371900847131911159852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 9372063007504822370404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277119) (lf 8191029983444245594120) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3375481) (lf 7305577262904345001996) (lf 581639)) (node (lf 57727112224777) (lf 136350985551916) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 981886979388424246) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1130491477466808342) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 14227767307) (lf 891795194960723990) (lf 5435957261)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 1008916274136809536) (lf 15101239497) (lf 15101239497)) (node (lf 14093884496544365527102) (lf 1103492970386636836) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715094462613) (lf 1035930178205564986) (lf 891803992664358950) (lf 101715094462613)) (node (lf 17047216314) (lf 981896874993221672) (lf 17047216314) (lf 17047216314)) (node (lf 17114587355) (lf 1144026463994724428) (lf 17114587355) (lf 17114587355)) (node (lf 3211553) (lf 134703328591940) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884619280) (lf 126454038577176) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8486430125394151096454) (lf 123151745204276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 134702523547656) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342663) (lf 720650712538939400) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 7010528434717234380808) (lf 286739)) (node (lf 12013854883) (lf 8043618169236979400728) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 139646432968756) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261412394) (lf 1103466580496564236) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1138699) (lf 3506559) (lf 76972793921548) (lf 1138699)) (node (lf 26941055131685) (lf 14630469686) (lf 26941055131685) (lf 26941055131685)) (node (lf 12470404363979179180050) (lf 1144026463994478646) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8523817079) (lf 1130500273828397082) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570256915) (lf 16644137080) (lf 738678306798600224) (lf 5570256915)) (node (lf 11437512780695877238806) (lf 136354743648356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357895706) (lf 1144039658134208576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 1130534359494672422) (lf 3285391) (lf 3285391))) (node (node (lf 10404224882845061103626) (lf 1035937874786959432) (lf 108864000032838) (lf 10404224882845061103626)) (node (lf 14161633475) (lf 136347495776296) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1117009263874359380) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 138004682096744) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3440993) (lf 8191210127429340741640) (lf 1335443)) (node (lf 94569074278532) (lf 1116976278525526040) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 1008922871206674484) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 1103492968776024076) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112709673787525) (lf 1116976279532273688) (lf 8191102047635353419796) (lf 112709673787525)) (node (lf 97318390243469) (lf 136351925076026) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308434414017740820) (lf 1144040757645852726) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307144808) (lf 1130500274231050272) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10182981044251920580612) (lf 1035922481624170540) (lf 828753601907441700) (lf 10182981044251920580612)) (node (lf 103916399648923) (lf 123151745187880) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869909) (lf 1026930673317609544) (lf 6241869909) (lf 6241869909)) (node (lf 3195149) (lf 138000521297968) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 1008926172627337306) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 7527172396562072010796) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678058756990325784612) (lf 8486529217773582450784) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522869) (lf 7305577260705321746440) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3539307) (lf 74773770665992) (lf 11074084997)) (node (lf 11208507526) (lf 11543150636) (lf 11208507526) (lf 11208507526)) (node (lf 990904631520952460) (lf 1035953265466703924) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 1130496974890811412) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 12482723851) (lf 8191048005539336503318) (lf 1302673)) (node (lf 7449468967) (lf 125357748158536) (lf 7449468967) (lf 7449468967)) (node (lf 14966907031) (lf 8412697184591615311930) (lf 14966907031) (lf 14966907031)) (node (lf 2105589) (lf 1130494776941264932) (lf 2105589) (lf 2105589))) (node (node (lf 87421443301523) (lf 119856096297014) (lf 882806693175001126) (lf 87421443301523)) (node (lf 69823350956087) (lf 1008908577555300392) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701855) (lf 9371927886321861476428) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 1130512370872401982) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 10200875032) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 9150566939844758159404) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 1130480481410842632) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 6125012661583527231496) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1630343) (lf 3473785) (lf 666609717644263436) (lf 1630343)) (node (lf 10920940892388331929608) (lf 524340) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966972615) (lf 1116994970222805046) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 1130500273559961622) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 14630871130) (lf 999881587628425238) (lf 3288604689)) (node (lf 3557187603) (lf 14227947604) (lf 3557187603) (lf 3557187603)) (node (lf 16711852185) (lf 981901273039798336) (lf 16711852185) (lf 16711852185)) (node (lf 9445881521099734106334) (lf 1103503965503078436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094462601) (lf 1144016569262653498) (lf 855785096081817648) (lf 101715094462601)) (node (lf 35738356162593) (lf 1026937269984591912) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587295) (lf 8486484175180238897236) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 138001997496390) (lf 3178789) (lf 3178789))) (node (node (lf 88521290481808) (lf 83566507917336) (lf 88521290481808) (lf 88521290481808)) (node (lf 40136939708425) (lf 136347495350324) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 1103490769484300296) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293515) (lf 6272631650169745866760) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 765686708812726280) (lf 1106053)) (node (lf 1351717) (lf 8265042148516679974936) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 1035937872303685684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 1103472078054785036) (lf 7315742797) (lf 7315742797))) (node (node (lf 614411) (lf 123154362793995) (lf 675621314945531924) (lf 614411)) (node (lf 26941055082509) (lf 868406) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1117009263874179126) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 1130511268944838682) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 94567328481320) (lf 855785095008075808) (lf 14161191059)) (node (lf 16644513944) (lf 139653412798566) (lf 16644513944) (lf 16644513944)) (node (lf 121510733439179) (lf 7822338331533634011208) (lf 121510733439179) (lf 121510733439179)) (node (lf 3416479) (lf 1130507971483648042) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957989897410068490) (lf 954875280248963148) (lf 130854232637544) (lf 85232590957989897410068490)) (node (lf 55530236715075) (lf 954857684640104492) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 8486511200076538052698) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 6051162634893771505672) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3375461) (lf 7453367386077380771848) (lf 1089541)) (node (lf 1026915284114751620) (lf 12482723880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1117009263874179124) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 1103503963892465676) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 11543085063) (lf 909828289731313684) (lf 918813498284261508)) (node (lf 792728653582860428) (lf 14227767360) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295802005) (lf 900822184887844922) (lf 14295802005) (lf 14295802005)) (node (lf 1007723) (lf 1103486373048336416) (lf 1007723) (lf 1007723))) (node (node (lf 83572884127876) (lf 116557292929076) (lf 999900283352629284) (lf 83572884127876)) (node (lf 102816351084699) (lf 139646432870440) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 1117002666804592712) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 134703329247300) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 1035951068658057312) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 918828889097732140) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370084) (lf 9150621011627589025888) (lf 134155788370084) (lf 134155788370084)) (node (lf 3506487) (lf 666607518621007880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 5903624713299868942348) (lf 13221601413)) (node (lf 26940786663461) (lf 109962706092076) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 126450951569460) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 882786899080019988) (lf 1007667) (lf 1007667))) (node (node (lf 1302663) (lf 1138752) (lf 720658410730946582) (lf 1302663)) (node (lf 35737416622125) (lf 139651399532616) (lf 35737416622125) (lf 35737416622125)) (node (lf 2040021) (lf 8412724206189379584058) (lf 2040021) (lf 2040021)) (node (lf 2007229) (lf 134702523777060) (lf 2007229) (lf 2007229))) (node (node (lf 711652314142883974) (lf 139646432886795) (lf 999900283486847014) (lf 711652314142883974)) (node (lf 69823216705583) (lf 119852807749672) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357932668928030) (lf 9371954907919625748556) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3490073) (lf 1103503967247908926) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 102264782405656) (lf 1318945) (lf 1318945)) (node (lf 12027736542807803314182) (lf 9150593961442522431532) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720846534) (lf 1130485978969063432) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178821) (lf 7305604282303086018568) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 828750301761896460) (lf 40134926016521)) (node (lf 58827831894059) (lf 14630469684) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750395977) (lf 119852807749686) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 1130511268676403222) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 15033524320) (lf 738675008263716890) (lf 10805715085)) (node (lf 102266595197074) (lf 125358956118106) (lf 102266595197074) (lf 102266595197074)) (node (lf 16711753881) (lf 116555346772032) (lf 16711753881) (lf 16711753881)) (node (lf 17249067257) (lf 1103512761596231716) (lf 17249067257) (lf 17249067257))) (node (node (lf 10805780629) (lf 116557561364544) (lf 96764003221552) (lf 10805780629)) (node (lf 1597507) (lf 119853881704488) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 8412724220483030745172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 1130534361642156102) (lf 3162407) (lf 3162407))) (node (node (lf 1008894837821472912) (lf 981868287690604568) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874309) (lf 1008908577555300404) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 137997836746760) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490125) (lf 738665111048454152) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 7305658325498614562824) (lf 155653)) (node (lf 6644080675) (lf 900803493190074392) (lf 6644080675) (lf 6644080675)) (node (lf 110514274869385) (lf 116553870213172) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030211084331) (lf 1130534357481406472) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 79791760605869320014209030) (lf 3473789) (lf 747674509326467084) (lf 79791760605869320014209030)) (node (lf 102815948431523) (lf 16643981364) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502259728) (lf 136347495432246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 137998776467478) (lf 958565) (lf 958565))) (node (node (lf 792721505079361672) (lf 15435874315) (lf 7453232287984164061210) (lf 792721505079361672)) (node (lf 1387172460461588500) (lf 125359358771296) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 51133398278171) (lf 1117012562409111616) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 138001058676774) (lf 3162371) (lf 3162371))) (node (node (lf 10805780617) (lf 139646432968715) (lf 104465953521726) (lf 10805780617)) (node (lf 13356277955) (lf 123152416636968) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 8486529211176512684116) (lf 15101321437) (lf 15101321437)) (node (lf 3457321) (lf 1130534361910591562) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1138823) (lf 3211615) (lf 891813890416492552) (lf 1138823)) (node (lf 29139809902597) (lf 9371864807339775852568) (lf 29139809902597) (lf 29139809902597)) (node (lf 8043708269824413548682) (lf 981896874993221684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429720636300764741676) (lf 1130500272888872972) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 83571943735320) (lf 8191075026037589147668) (lf 1155085)) (node (lf 11068532859376786243596) (lf 112162668904506) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 1144034160575987766) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 137999044902938) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 126452897726504) (lf 101165808025632) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 918828887084204072) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675210) (lf 9371864833728054919240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 1130525563669954602) (lf 3178761) (lf 3178761))) (node (node (lf 837756402512576650) (lf 1117004867103031372) (lf 122052770775120) (lf 837756402512576650)) (node (lf 97926090784102505085681668) (lf 1116987273641361452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 55531981545509) (lf 9150612001129799385178) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309873) (lf 630578719991365640) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 891787498379329544) (lf 1409392645)) (node (lf 56628540153895) (lf 14630469672) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114947084) (lf 119853881704500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248936113) (lf 1130534357749841932) (lf 17248936113) (lf 17248936113))) (node (node (lf 385031) (lf 425995) (lf 882786897804951572) (lf 385031)) (node (lf 3288719399) (lf 868416) (lf 3288719399) (lf 3288719399)) (node (lf 1827015) (lf 8043681238323460374586) (lf 1827015) (lf 1827015)) (node (lf 2056379) (lf 134700912476192) (lf 2056379) (lf 2056379))) (node (node (lf 116558434312324) (lf 136348770959412) (lf 90166933454884) (lf 116558434312324)) (node (lf 9224227823600260169882) (lf 119852807667752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 954875278302806092) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 16443179088) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 126453166194790) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 8486457131592242069548) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 9371981942711529554020) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473723) (lf 7305586267904576503816) (lf 3473723) (lf 3473723)))) (node (node (node (lf 73735) (lf 3391859) (lf 828743704692031500) (lf 73735)) (node (lf 57727112241161) (lf 125355869110316) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 900822184887795766) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 1103503964429336596) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 13691347020) (lf 7453340372176197894166) (lf 1140957193)) (node (lf 11215908654132681310224) (lf 13691076684) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 2040009) (lf 1144016568390074426) (lf 2040009) (lf 2040009)) (node (lf 14093884496544902529118) (lf 1130511269615927332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619751945) (lf 981886982408585274) (lf 8191210143922015158310) (lf 18143619751945)) (node (lf 96114251522628260181950494) (lf 1026930672914726952) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114603743) (lf 9150621000632472748108) (lf 17114603743) (lf 17114603743)) (node (lf 3293467) (lf 134703328395332) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293657) (lf 119856968712216) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503794375) (lf 1116987273641803820) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 1130494775062216712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 6125039683181291503624) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 747672311913824264) (lf 155659)) (node (lf 12013838499) (lf 1143997876691976216) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 126450682822708) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1130484879725854732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 900799099506311300) (lf 3383707) (lf 101164465651724) (lf 900799099506311300)) (node (lf 837764100167843978) (lf 13422362678) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5704933443) (lf 981896874993221686) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 1130493676758532122) (lf 2007269) (lf 2007269))) (node (node (lf 5570207763) (lf 1138794) (lf 8191210137324945391642) (lf 5570207763)) (node (lf 65425170161687) (lf 139653010145376) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033349713947) (lf 1035953265466703936) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 137999850012710) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 981894679258415176) (lf 107764488208452) (lf 1269787)) (node (lf 13624729795) (lf 1144039658134208552) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1035944469642133588) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 138004682096720) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3342687) (lf 7305766411889671651336) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 9371927857734559154200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 112157300195380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 1103489670241091596) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887797121270329483274) (lf 1026904286984699928) (lf 738671708118220820) (lf 9887797121270329483274)) (node (lf 103915460059301) (lf 125356808634426) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995510293) (lf 125351439925302) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583272) (lf 1103473178908606496) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801155093) (lf 139647305891880) (lf 891800694129475616) (lf 46732801155093)) (node (lf 105016045559987) (lf 109955995041832) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956382669815962) (lf 9150566955237920948296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 1130512369932877872) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 1035944471588290644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907571876035) (lf 94565113970732) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930162274341) (lf 1117012562409242714) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 6124985639985762959368) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3441003) (lf 909801896888844296) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 868392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960038027460) (lf 123152416636980) (lf 120960038027460) (lf 120960038027460)) (node (lf 17181819056) (lf 1103472078591655956) (lf 17181819056) (lf 17181819056))) (node (node (lf 81605370723245044590002182) (lf 442379) (lf 909808495569223700) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (node (lf 1630359) (lf 8043699252721969889338) (lf 1630359) (lf 1630359)) (node (lf 2105595) (lf 137999447556128) (lf 2105595) (lf 2105595))) (node (node (lf 10256524826167014998022) (lf 109960491499574) (lf 8191120071929467584550) (lf 10256524826167014998022)) (node (lf 35738356244535) (lf 139646432886824) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 8412697194487219961932) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227925) (lf 16443179112) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 136348770959466) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 8265123224305089069100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214755541699262988326) (lf 1144050653250650218) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3350935) (lf 675614717875765256) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3408249) (lf 7453151215494289850380) (lf 1122439)) (node (lf 57727649128457) (lf 139649520484396) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 1008908577555300406) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 1130493676490096662) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 14228217940) (lf 8191246163922941165590) (lf 2214731785)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (node (lf 16711950549) (lf 1144024264971190336) (lf 16711950549) (lf 16711950549)) (node (lf 140204310388959) (lf 1130514568150859812) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88520954929289) (lf 102261695397895) (lf 8781559997477323096102) (lf 88520954929289)) (node (lf 139650796044446) (lf 1026932871938015272) (lf 139650796044446) (lf 139650796044446)) (node (lf 14967070879) (lf 9372062994310682837068) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 1130534361507938372) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516225552) (lf 10201415704) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 125351036895284) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 138001058430984) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195211) (lf 8191075019440519381000) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 7231889363602151653384) (lf 548883)) (node (lf 15235080355) (lf 9371783742546483036184) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 954873077803057204) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 1130488178260787212) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 106507) (lf 3539327) (lf 828744804740546580) (lf 106507)) (node (lf 26941055131661) (lf 15033172022) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 1026937269984591926) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 134702523695130) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 17046683655) (lf 828753601639006240) (lf 10134659219)) (node (lf 1515672) (lf 139653278580836) (lf 1515672) (lf 1515672)) (node (lf 104576584816600607743361050) (lf 1144040757645852736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293443) (lf 1130500274902138922) (lf 3293443) (lf 3293443))) (node (node (lf 10404368998033136959498) (lf 109960223342664) (lf 1071965575314260038) (lf 10404368998033136959498)) (node (lf 15235375299) (lf 139646433312808) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 1144030862041235540) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 5460866824533992112136) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3490145) (lf 855758702970912776) (lf 1597587)) (node (lf 125355869642914) (lf 11543085096) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 1026937269984591924) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 1130514566540247052) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552868493) (lf 1143997877296545816) (lf 828759098391920660) (lf 112711552868493)) (node (lf 103915728511117) (lf 139650460008506) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726246480931749908) (lf 136347495776310) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315284664) (lf 134702523744288) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981059645284720658) (lf 1116987274916986924) (lf 747687703466000420) (lf 10182981059645284720658)) (node (lf 105015911276715) (lf 126450682724392) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 9150611991234194735176) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 1130534360165761072) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 1144034161180262490) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 8412616112101741101100) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076771388835266596) (lf 1026943867457142880) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 7453151213295266594824) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 999873891047030792) (lf 13221568645)) (node (lf 126455045701766) (lf 11543167020) (lf 126455045701766) (lf 126455045701766)) (node (lf 120960037978252) (lf 125351439925300) (lf 120960037978252) (lf 120960037978252)) (node (lf 974931) (lf 134702523645972) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 12483387450) (lf 6125039690877872898070) (lf 1695889)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568218308758) (lf 8486484160886587736122) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105565) (lf 1103475378200330276) (lf 2105565) (lf 2105565))) (node (node (lf 10268893331) (lf 126453166161974) (lf 891813892429758502) (lf 10268893331)) (node (lf 69823350956063) (lf 102261695397928) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451407) (lf 8412724216084984234060) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 1130514569895690302) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 94568200896536) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 9371927868729675431980) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941351) (lf 1103463281693196296) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506497) (lf 6272586614173472079880) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3506553) (lf 8781316788803793485836) (lf 1122313)) (node (lf 10920940892388331913224) (lf 13422362676) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714439) (lf 1144016568389681206) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 134702523662358) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 15033171975) (lf 828750302701420570) (lf 5436088337)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (node (lf 16711950537) (lf 1008922871206674496) (lf 16711950537) (lf 16711950537)) (node (lf 9445881521099734106302) (lf 1130525563267301412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268893321) (lf 109960223064128) (lf 101166881767472) (lf 10268893321)) (node (lf 175926223028272) (lf 116555346772008) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 981901274113589332) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195173) (lf 1130525565549002822) (lf 3195173) (lf 3195173))) (node (node (lf 1008894837821472912) (lf 900803493189976088) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874311) (lf 139646432886836) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 1130512367248523272) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342667) (lf 6493992579054663139336) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 8191120055436793167880) (lf 1138821)) (node (lf 29139809902627) (lf 9150485864056349065240) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385788735498) (lf 109958276907060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 1130493675819008012) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155211) (lf 10200743943) (lf 6125039689778361270292) (lf 1155211)) (node (lf 59926672416805) (lf 16643981366) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794259) (lf 1144030862041055286) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 1130512368456482842) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 3624206347) (lf 882806692772347936) (lf 10403111059)) (node (lf 16644513944) (lf 16643981418) (lf 16644513944) (lf 16644513944)) (node (lf 121510733373595) (lf 8043699260418551283784) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 1130511270018580522) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 981896878281670732) (lf 891817185193279550) (lf 102815008776339)) (node (lf 46734412161093) (lf 981879282806980652) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1008926170412744794) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 6124949611188743929864) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3391845) (lf 882780299124572168) (lf 872488965)) (node (lf 125355869642884) (lf 524328) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162573) (lf 1144030862041055284) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 1130525561656688652) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046280383705464964) (lf 11543085067) (lf 101165002522644) (lf 7527046280383705464964)) (node (lf 846773498580123788) (lf 14630469696) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002017000365523092) (lf 981886979388473402) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007707) (lf 1130507970812559392) (lf 1007707) (lf 1007707))) (node (node (lf 954846693886673028) (lf 123154362794036) (lf 101166076461092) (lf 954846693886673028)) (node (lf 9224227824150620029098) (lf 102258474139688) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305051) (lf 8043735291414593568844) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 134703463465030) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 123154362876000) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 9150503889449974857772) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 1117015860944126048) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522871) (lf 6124994647185017716744) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 6051198665889813790732) (lf 11074183301)) (node (lf 22542605918217) (lf 112161729380396) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 1117019159478976564) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 1130512368053829652) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 13422878792) (lf 828753600967917590) (lf 1695879)) (node (lf 35737416622121) (lf 116561923440716) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745049) (lf 1008908578226700346) (lf 1745049) (lf 1745049)) (node (lf 1810621) (lf 138001058660388) (lf 1810621) (lf 1810621))) (node (node (lf 1253401) (lf 102258876825611) (lf 101166210678822) (lf 1253401)) (node (lf 69823216705567) (lf 125351036977192) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357382577569822) (lf 1026932872340865100) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162395) (lf 1130525565012131902) (lf 3162395) (lf 3162395))) (node (node (lf 35736342749209) (lf 10201071640) (lf 35736342749209) (lf 35736342749209)) (node (lf 12027736546106405347334) (lf 1026915280154820652) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108016365720846502) (lf 1130488177992351752) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195205) (lf 7453178234893030866952) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 6125057699778824273932) (lf 40134926082057)) (node (lf 90067113590792198824411146) (lf 15033172020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750363153) (lf 123151745286198) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 1130512368188047382) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 15301640199) (lf 6272640667264605274138) (lf 11879456909)) (node (lf 29140480991253) (lf 126458467762266) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117015867118911640) (lf 1117009263874179136) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2105599) (lf 1130534359360454692) (lf 2105599) (lf 2105599))) (node (node (lf 101715094446217) (lf 119856096297024) (lf 891817192172601406) (lf 101715094446217)) (node (lf 4765294659) (lf 1117012562409111592) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457348688) (lf 8486511196778003169364) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 134703731048522) (lf 3227943) (lf 3227943))) (node (node (lf 123156108083344) (lf 1008889885857480728) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535120437257) (lf 102261695397940) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 1103503963624030216) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178833) (lf 6272640657369000624136) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 7453232278088559411208) (lf 286725)) (node (lf 2886000675) (lf 918817891967991832) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 119852807749684) (lf 13490512009) (lf 13490512009)) (node (lf 59930565173291) (lf 666609718516678668) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 110510650499205) (lf 3506557) (lf 855785093665898508) (lf 110510650499205)) (node (lf 837764100167843978) (lf 17046683700) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396644407632368042000) (lf 954873077803057206) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958549) (lf 1130534358420930582) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 15436177510) (lf 8191102050933888303130) (lf 1204243)) (node (lf 34638307680295) (lf 126458870415456) (lf 34638307680295) (lf 34638307680295)) (node (lf 51133398212635) (lf 1144034160575987776) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 1130507971215212582) (lf 3187075) (lf 3187075))) (node (node (lf 12416458905) (lf 918844284475113544) (lf 1071961177267748926) (lf 12416458905)) (node (lf 13624713411) (lf 1117015860944044072) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 1026937270387376212) (lf 15101321377) (lf 15101321377)) (node (lf 3162411) (lf 138003608223824) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3244383) (lf 101164197216264) (lf 1204359)) (node (lf 55528894308389) (lf 9371900836136794882072) (lf 55528894308389) (lf 55528894308389)) (node (lf 927853687049044106) (lf 1008918473160097844) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 134702523580428) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 900803497418096664) (lf 720657311219318804) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 116560715481146) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1117015860944044086) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 1130534358689366042) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 126453166161960) (lf 7305793446681575456800) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 1008900880973791272) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675162) (lf 8412670170690432434248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 138000118644778) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 1144026464867303500) (lf 130849266532432) (lf 981871590588432522)) (node (lf 97926681079912863791333380) (lf 1144008871808237612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971973) (lf 9371972930014716657754) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326257) (lf 630578721601978376) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 8191246156226359771144) (lf 2483134469)) (node (lf 56628540203047) (lf 15033172008) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 1117012562409111604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2097390) (lf 1130485979774369812) (lf 2097390) (lf 2097390))) (node (node (lf 385055) (lf 1138740) (lf 891794095449096212) (lf 385055)) (node (lf 4228259887) (lf 16643981376) (lf 4228259887) (lf 4228259887)) (node (lf 2023647) (lf 8265042167208377647162) (lf 2023647) (lf 2023647)) (node (lf 1007725) (lf 137999447359520) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 139647305891892) (lf 828755801064947750) (lf 1237015)) (node (lf 12685107373) (lf 125351036895272) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 9150539935839179931724) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 16845832272) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 1117019160754192486) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 954857686116761644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273252903) (lf 1117018059967381604) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 7453160220494521352200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3424627) (lf 7010429357724455305228) (lf 188423)) (node (lf 26940786647049) (lf 126455380754476) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 918836583665713206) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 1130488178931875862) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 14227767303) (lf 8191210135125922136086) (lf 2214731789)) (node (lf 11879686289) (lf 136353133035596) (lf 11879686289) (lf 11879686289)) (node (lf 1646745) (lf 9372062984415078187066) (lf 1646745) (lf 1646745)) (node (lf 14093884496544902529086) (lf 1103490771363348516) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1261025489527685140) (lf 981886982677020730) (lf 7453376409769309945894) (lf 1261025489527685140)) (node (lf 140200551866527) (lf 1035937872303685672) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321375) (lf 9371981929517390020684) (lf 15101321375) (lf 15101321375)) (node (lf 3326235) (lf 138001863278660) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293649) (lf 123155503644696) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503777987) (lf 1144008871808679980) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755045) (lf 1130496974085505032) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260743) (lf 828750301493461000) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 8781397851398063046664) (lf 286731)) (node (lf 15235063971) (lf 837753097870065688) (lf 15235063971) (lf 15235063971)) (node (lf 58829040083011) (lf 7114063924) (lf 58829040083011) (lf 58829040083011)) (node (lf 109412288176133265261609034) (lf 1103464381473275916) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 900803497552822404) (lf 3408255) (lf 891789697402585100) (lf 900803497552822404)) (node (lf 102266058326154) (lf 13690830902) (lf 102266058326154) (lf 102266058326154)) (node (lf 6107586627) (lf 112157300195382) (lf 6107586627) (lf 6107586627)) (node (lf 2007253) (lf 1130494776270176282) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 16644104312) (lf 891797393983979546) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 126459138850916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961290) (lf 125351439925312) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 1130525563401519142) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 1008916276754251848) (lf 107764488405060) (lf 50031738740763)) (node (lf 14161600707) (lf 1117019159478976552) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 9150621005030519259220) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 138003608305758) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3375457) (lf 7453340364479616499720) (lf 1335435)) (node (lf 125905692565667) (lf 8486529178191163850776) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1117004865827602484) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 1103490769752735756) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797121270128132100) (lf 1035911486239457304) (lf 738671709728833556) (lf 9887797121270128132100)) (node (lf 95119232770189) (lf 126456320278586) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509879364) (lf 1117018059967332406) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583272) (lf 1130494776672829472) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122309) (lf 900814492802809900) (lf 87967910199328) (lf 46732801122309)) (node (lf 105016045559979) (lf 116553870114856) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 9371927884122838220872) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 1130514568956166192) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 116557293109332) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 918828887084367916) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 1144034160576118874) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 828743704423596040) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 8191264170624869285896) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 16643981352) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713499443340) (lf 1117015860944044084) (lf 112713499443340) (lf 112713499443340)) (node (lf 2097328) (lf 1103473178103300116) (lf 2097328) (lf 2097328))) (node (node (lf 1187979) (lf 1138742) (lf 81370840432660) (lf 1187979)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (node (lf 14967005383) (lf 8412634134196832010298) (lf 14967005383) (lf 14967005383)) (node (lf 2056413) (lf 1130534359092019232) (lf 2056413) (lf 2056413))) (node (node (lf 10256632915856673923078) (lf 112159514787894) (lf 828759099599880230) (lf 10256632915856673923078)) (node (lf 35738356244511) (lf 102258876825640) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701915) (lf 981896876067078220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 134706147819630) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 139647305891946) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 8412697176895033917484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 138001460928574) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375425) (lf 5903651732698609958920) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 3424633) (lf 666609716033650700) (lf 1237127)) (node (lf 10920940892388331929636) (lf 442420) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972619) (lf 1035930175722176566) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1130494776001740822) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 14630469639) (lf 891795196571336726) (lf 3288473609)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (node (lf 15101239449) (lf 1026932871938015296) (lf 15101239449) (lf 15101239449)) (node (lf 140204310388927) (lf 134701180911652) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715631349911) (lf 102263910383674) (lf 91266445082662) (lf 101715631349911)) (node (lf 17047216286) (lf 1117004865827602472) (lf 17047216286) (lf 17047216286)) (node (lf 140202699612367) (lf 8265123246295321624660) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277089) (lf 1130514570432561222) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919787536) (lf 136349643374616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453701) (lf 126450682740788) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500754985) (lf 1130507969201946632) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244363) (lf 720650714149552136) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 7305676339897124077576) (lf 548899)) (node (lf 12013887651) (lf 954846689523925016) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1008916274136809524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176132714901618730) (lf 1103469879031496716) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 221195) (lf 83571943604235) (lf 7305586274501646270484) (lf 221195)) (node (lf 59926672416811) (lf 15301640246) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698586323) (lf 1035944469373550646) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 138001058578458) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 17046757502) (lf 828755800662294560) (lf 10403094675)) (node (lf 2031801) (lf 15435907174) (lf 2031801) (lf 2031801)) (node (lf 122610379350219) (lf 139646433312832) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 134702523826218) (lf 3318163) (lf 3318163))) (node (node (lf 10404369013426501148682) (lf 1117002667811340360) (lf 111063023091786) (lf 10404369013426501148682)) (node (lf 1613893) (lf 1144050653250650152) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 9372062998708729348180) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 5534653800828964536328) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3514795) (lf 8781505937789120135176) (lf 1597603)) (node (lf 1026915284114751620) (lf 426024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140421) (lf 1035944469373550644) (lf 51132727140421) (lf 51132727140421)) (node (lf 13503584176538449985582) (lf 134699570298892) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112711552835717) (lf 327691) (lf 855785094202769428) (lf 112711552835717)) (node (lf 103915460010125) (lf 13422362688) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308438262509764628) (lf 139646433312822) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056315) (lf 101165808181280) (lf 2056315) (lf 2056315))) (node (node (lf 117108257235091) (lf 109960223064116) (lf 828759099465662500) (lf 117108257235091)) (node (lf 105015911276699) (lf 7113965608) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 9371972920119112007752) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 134702926594110) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 1144034161448697946) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 8412634126500250615852) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 9150612004428334268512) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408183) (lf 666607517010395144) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 5534689831825006821388) (lf 10000375941)) (node (lf 15436406918) (lf 102266124582956) (lf 15436406918) (lf 15436406918)) (node (lf 1695823) (lf 1117018059967332404) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1103486372243030036) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 1105984) (lf 828750302432985110) (lf 1302667)) (node (lf 1450033) (lf 13422641224) (lf 1450033) (lf 1450033)) (node (lf 1843413) (lf 981886980462428218) (lf 1843413) (lf 1843413)) (node (lf 2105533) (lf 1130496975964553252) (lf 2105533) (lf 2105533))) (node (node (lf 10671562903) (lf 9329000502) (lf 909828290939273254) (lf 10671562903)) (node (lf 34638576148527) (lf 1144016568389681192) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 1008918473831350348) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293463) (lf 134702925742142) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 10200973336) (lf 14966841503) (lf 14966841503)) (node (lf 12027628456416746422278) (lf 8412724198492798189612) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 1130484879457419272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 7010456377123196321800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 6125012663782550487052) (lf 22541666230281)) (node (lf 1400875) (lf 13690830900) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 109955995140150) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 138001058545686) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 15033491552) (lf 6125057707475405668378) (lf 5436219409)) (node (lf 12550824099) (lf 139652204838996) (lf 12550824099) (lf 12550824099)) (node (lf 15101141145) (lf 1026937269984591936) (lf 15101141145) (lf 15101141145)) (node (lf 9445881521099733975230) (lf 134701181108260) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416393367) (lf 109960491499584) (lf 891809488611885104) (lf 12416393367)) (node (lf 175926223028256) (lf 1117009263874179112) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 9150566961834990714964) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 134703462809670) (lf 3227941) (lf 3227941))) (node (node (lf 123156108132504) (lf 918817891967893528) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535120453641) (lf 102258876825652) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 1130514566271811592) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391821) (lf 828752500516749320) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 828759097586614280) (lf 1204357)) (node (lf 55528894275619) (lf 9371846792941266337816) (lf 55528894275619) (lf 55528894275619)) (node (lf 113813212455107) (lf 1117002666804314164) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693645) (lf 1103473177566429196) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269899) (lf 10201653272) (lf 828750302298767380) (lf 1269899)) (node (lf 11068262641749675245580) (lf 17046683702) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728707) (lf 1008926169741606966) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 1130514567479771162) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 109960223064104) (lf 891813892027105312) (lf 12013723795)) (node (lf 16644513944) (lf 17046683754) (lf 16644513944) (lf 16644513944)) (node (lf 122610245066955) (lf 8412634141893413404744) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 1130512369530224682) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820755) (lf 1008918476045942860) (lf 891820485338775620) (lf 120407194820755)) (node (lf 55530505183301) (lf 1008900880973856812) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 9150593986731289870426) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211569) (lf 6272523563778688778248) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 882780300735184904) (lf 1409359877)) (node (lf 1368103) (lf 13422362664) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1008926169741606964) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718415) (lf 134699570495500) (lf 17114718415) (lf 17114718415))) (node (node (lf 253969) (lf 11543863340) (lf 999900282278887444) (lf 253969)) (node (lf 846771849111306380) (lf 15033172032) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827027) (lf 1035930175722225722) (lf 1827027) (lf 1827027)) (node (lf 1007675) (lf 1103489671583268896) (lf 1007675) (lf 1007675))) (node (node (lf 116558434312338) (lf 123154631229492) (lf 8191237164420267802660) (lf 116558434312338)) (node (lf 9224227824150620029082) (lf 4295409704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 8265096220299510841420) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 138001998348358) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 1117015861950873696) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 8043735273822407524396) (lf 125908377247941) (lf 125908377247941)) (node (lf 134155788124324) (lf 1144037459111002208) (lf 134155788124324) (lf 134155788124324)) (node (lf 3359035) (lf 6272568599774962565128) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 6124985642184786214924) (lf 13221666949)) (node (lf 57727112241189) (lf 116559775957036) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 136347495776308) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 1130514567077117972) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 13422362635) (lf 8191102048734865047574) (lf 1695903)) (node (lf 35737416605737) (lf 123158993305676) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843401) (lf 9371954898024021098554) (lf 1843401) (lf 1843401)) (node (lf 1153058959936684220) (lf 1103486373316771876) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 18143619768341) (lf 102263910039610) (lf 1071957877524906022) (lf 18143619768341)) (node (lf 69823216672815) (lf 126450682822696) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321435) (lf 9150611993433217990732) (lf 15101321435) (lf 15101321435)) (node (lf 3195163) (lf 138001460822078) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293663) (lf 109961363914776) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736546106338197510) (lf 9150611975841031946284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071983720075411622) (lf 1103469878763061256) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342661) (lf 693629114774667272) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 738667310071709708) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 15301640244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 125351036977206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 1130514567211335702) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 15301927012) (lf 828753601236353050) (lf 10805715081)) (node (lf 1387172460461703204) (lf 14630600794) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 1144030862041055296) (lf 1794139) (lf 1794139)) (node (lf 17249067233) (lf 1130496976098770982) (lf 17249067233) (lf 17249067233))) (node (node (lf 10268876937) (lf 126452897726528) (lf 909831590682116158) (lf 10268876937)) (node (lf 5033730115) (lf 1144034160575987752) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348640) (lf 1008922871877861460) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260711) (lf 138002265931850) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 1026904284635398168) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 1144016568389681204) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757367775272) (lf 1130525561388253192) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211601) (lf 828753600028393480) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p41898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d3e1a98c70a69b0bbc17f534b9eaa11947b05349813e1b141455347839e0dc28d6d1ad0d954d160e29278a687179c8e4423d839a08f29a0c09f267f1b0c362933aa67b027c36186c5007e396499dc11703554ce617a8359064d4b1607d92c4911722344459240a66f1a0c17783270f7e223443586aea66b3a443068e9ea3a7474c6ee533385860b1477f53318706006298bc46708c64c5a997c6c10d8a074c1b852c181f24b02996c209046549ae06980d724d54c9e3449326a6571b34327532980de074c0ad532785de4c52992c1af1d6206c40d98e91047a39c2991c27f0e17033438587888f0f21e43c3532181f2022298fc6c31e42482c78f531d90d21df2394c8690e514c36034826126194c6e033814ca6331b0c2328469262f3c2c9058f08a59b019c966531585fe48c41935313911a1efa988c6c324163dca987c0f301de378296bc78925ae0b8a986c03f00fd4c2e78585c91edd1cce43d8732a61349bc17153078d863a3c74f85c924163a728e5c6630d96472c43147238e461ba2982c6830e464902981cf7309a63e1a980c87b0f114bfe03492e8a5fb06c406680a925f71cf443c8730a5f3016c05e52c1813a4b0297bca67150208a4587471988ca11a47b747178fd6033438c87468e0f1dec3c087070e2e1c943f492caa5eb1d04066470f819a1cf43a087070e1e1c943f292cba596020a979c0cd07b21d04978c8690fc94bbe3d282e2a5db01a40358f08a5d707fc14752e9840e092a973c5c925cb0e0c1ef52e38b920f62970c033051d4b7e361846508d23cbc9058f2c847b027c11e52dda4163dd2729c08900a2394a96dce9d24163a7a96cc07f000a052a96bc87b0f3d4b560288088a5a34b4406652cfa59e0332969c8690ea54b463a988690e814b3e3a191fb02954b3606687410e1e1d4c0a847a58e2e1e92965c00907b14b263068e7ea58f025c04c8e90a58b027493552c390f21d3a960c04f01714a4e0339292a57f019c02080ed02c64af603f926d819a49b439252bb80e2094a95cc85b0ec53b967728de307e63ba295bc6c504220a3a95ac5c107bd4ace36286c106d54a16942877aa56306e40a552af8e0e1d3c0a652ad90f21dea955c06d01114a76285929ca55321ec3af52a785824a96105828ea54721e43f052a188b601ac0de929f819a1d0438787e507ad4a760ca87f1819a1c4e3af870b90f61cfa005c1950ebe1d8c38587130e7e1fc4066800b082d4a6e360836ca53349b43b452978d8a1b0494ac1c906d94a4e0879291819a1d04947c70f0ea60532946c05901714a2e3aa885b0efd4a260a5807f250f1d3c942c8790e491d2e43d874aa507028414551f3814647ca940c7170f0149fe90584d4a4fb013c044527b911e212e440884aa4e71e0406687170e8908f636286c324e508d611a8021047949e636286c324ef027c0d45275840e0922939c11d035949c6170926f819a1e74936c8790e7949ae02b80b8a4d31b0c233846324cf3dec9058f84a4cb497c77e52638d8a1b040698370a4c301c492fc20904a5023e036808ea4bb12ec0a0525b8cea199c02980550b79496602a808ca4af1a4c37391bd0d5949560119253806e08ca928c699249f1b9c391c88b0e4621f643e86caa49b1b14361924b813e06b2924c6cd0c8d491e36286c10c86037c1b647bd8dfa18ec37a47218e421ef238dc3270f7e1f04391871b0f5221ac3db82ff0d5e097c1875231a4621efa922c213042a1a02358c4b110261ac438fc71f10e9490e34a85ed0d5949063499234a44f489c3df523f90da1eae44087aa8e3b21bc38e87d306e948f61078038a4771c8c3e752398d361ba291bc1e506ed1ed644687b4a46b1ae437447ad8f5a0ddc38e87d2a467222c918c88d0f5148be18091f58d9647d43d6522d8d061ac2915c5410dbd219e4338662901f21c4407475b8e3e1d6a405c80b102f223440b5229902e489e446886aa44b040c17452238e3a1ee418852218cc6206c4388866a43f1b1419f834105ee0a2290ec8710f59167e01980350b3d486e10c8288906715f443788711065486637d86b4a42f1a6c1a9830ea42b08341059202a427480c908c0a104160a22143c20b055a0a1a907c4d3099e049a906c06d020202228eac38d23a9482e051846d071a10b2904c13b006608e2903c2e3240b1dec43c879c86871b141a38342a4071b141a1520180e61aa41f551ff829a47f63f391fb90b61d528fcc0d901ba00e28fbc6cb107e47d64388882841f08341078680a3e711bc21651f181fe071c8f7c16d03e547b632391eb88ee03828f4c54508a1479e22c8482a3cb03fc0e3816d03e9478e07f806d030602228f0c0ff00da0614204808aa3bf05ec27e482390f2208a0fec54508a907de0fe80d303ed477636086c519c9476e0368101011947663f091d790f21ff28eac0a308da10928e9cdf70a1637fa8e8c6cb06ea21fc44087d0a35b220c38e87ad10fe1c6c43691aca39f14d435e84110c36143c8e6c6cb102e472e446887ca3931a0c35785b1238f21b441ec8811079471633b86692387151436f51c18d7a14d42088514a37f175c8d451bd90d646ee446888aa37304940d351b78cf619c412985e0a36b1a0c2fc86b2a3671a0c34b86b0a363126424d8038a35f1a0c8d6c6b10cae0bfa8d5c6bf05ea0d3419251a984220962356c6830d59) (ReplayFast.packedGroup 6 0x1c940c686e901be036c06b86c304824b2c743860d1cfe10b401b894b0b820952965c0df00ca1b0432185d70b8239f474283f92595090611e81d11d064ebc0e78e79047e39bc9c88e71059a071473580ed035e019404c80cd0e8a20ac42e873d10f21ff406d82411cda082412a85c112963a1c2eb8e851cfa3a041fc92eb8af612124a5c6e30c71090611e8240881f10b401a81aa848309ac742423f831a1ba40e281d1039e08f40d780d700ca1b0c3628241047e39ac73c8e8301da0b449d7894b27664ed40668e110e7a1cfc3a0803d10f221ec43487310e121df4759825d1cda4e347388207081d3ace06b86c524ea09249758e70929708f40e7823f1cf20b440e28e6b01da09040328e7304c20dcc4a593b6847f071403a823f267a03b49878eb2a67b08fc120818d0dd207140e881af01be019499e826104ba3acc76c93a710b64efa99ec241038a08f40d780d70d861b1499e82d11c964da40b19372a513035c362927504924bac7584e4b80ca4a2c41587810492004c0039288847f09040e281d1035e035c03286c5275a4cf41688e4b047e3b2c0b1928b10561e0493a824925b34bac792528b80ca1cb43ab92d89c974eb499e82d1048207140d7806501da039470c9341273a392c7588161021249d4945814a847f4eb499e82d1048206bc06f80650d8208fc42d87430efe0924127800f0b8203343218b4588d649a211fd3ad267a09043608b45277e2d34120866d047e07140e880df0d9e19d436086cd0dc6153c76786431d9a1784763858b08020f946444b45a75a09043618b44a67b09040e781c5035e019499e8ebd01da058c9b1807ea75b071412e8265275a09040c686e903a206bc06f8065277a4e9c42d81c5277e3b329e1c6c30d821b14652835118d54f06761920b1d814efe3aa81af00ca058c0a753bd9df24eee9c68f26a773216c3e553ad81da3b32120c1cf04820c249d6929984ca3d7a4aec0cd253207ba120c1c5039e08f403286c10d8a39ac73c80ed05a209049d4826106e64edc4ae835913094ede11e81c51cd6073c73c837303a23a0c9d781af26eb033439e88790f3a0b92120c23d038a035c36186c504824da49ba4241847a4ed4708803d03a23a0c9d781cf1cf20b440e28e6b01da06bc03293b3019a1cfc43d87090e7a21e43928731031a1ba406b86c30d8a01fc120840f835608f406f80d70d8600d4083842d003239fc20780a8a76b08f40e88e83275e073c73c82d1038a39ac07681af00ca4ecc066873d10f21c949a08e47007e059403f825d251a39b29d9c099012a39c49d8d39d1c214ebe361846308ce39fc9058e7ca75b07140e7806506124cf475e80ed02c601fc39288790e9e4cfa9bed37d051d4cfe0e781c51d7a058c0d78065267e4eae72c810902994cfe06b933ea7533cac1848e72a74f0b2c10380990d821d0c3bf80cd04a21704315864324d23e429d2c10f03720264191830903264e049d1d2d30ec14e86415878e9db31b1476c8f15254b0284952538d84164e329cfc7cd0fd54e7604e86c505560a2a9cdc42f01754bee97d80cca73301641579397841608ca9cac73f01991c4e06687130325475e066848523ae1cf29c9c0ed268a3aba9c8c0a1256d4e3e9ae8378a71b1b1405082a705194da60b09368a7170c8c0c953898d821b149c3cb1515820d44556538580ca0394053808127071ca439a5381821e052a9bfc32304f94df601981aaa6f7026413e48198d0620620d4c09f0d861b1417480d303514de616f83789b9f027c36186c51b9d4dde1a88374a6eb4cec7235373a676392a9b8c88f0f8322043e0536f80ca03b40d981e902964db6969876ca6d7216c3c6536982ca39aa9b3c80726cb1f3439d53638e4a21e43a7814ea6c31e3c4158738a6bf3a34946c09d01fa0acc946535d90de1f4a9adc2651d494d561348ea4a62b2a0c96ac9ed025a2bca357c6af24c71b2c436888110fd272e3d7878590c21e12374ca9b0dd2272c1ac86c1163d48ee336867702e213526e7c01f0355320e06980db25a91ac6341848b0a661ac238fc71f10251ba637489cb8d8a2ac2374d23b0dd2320a40cc6930d5d1ba691d86b70d821b1417a86e904360dac6e79315181d1efe447871b91022062374d3550d360bd452686b70e364d7434483270f7e1f0c3e3888d10e21f643d487b9112a0bfc187822704ba4d7c4e58dc70dd24d6c18d8f391bda498c92d8088a6bf1adc91c86670cea16ec3618da30a9e13846da535da6aa1c6c62f86b726ba48e49af888ea6bb1b0c622854f09c2313238dc69b149a1adc341871b26ba1abc436935f91021f0499c535d8cce19d42fa85bb18a91c6e34182f50e354d5617a86c118c21a2452686b7064e1efc44687a90cce19d4360935ca477293433386750d6e1b04362836b1b9e4d5417a83270f7e22343d4923b26bb318417f821b044e16ec6e4523b8d6e0bd419387c310e21ee4526923b242e098c7af535b8d8237343618dad0a9e138c6de535985ae4d5e3138648a6ab1b04362836b149a373c35b8bf105de0c9c3df888d0f521f3c17f837504d23d7a437c87110dd4d4e3a280cca6a33a6411e8e78901b2204406534f8d120bbc18051dd885a3d5268bc28f1e3532de3628cb7269e4772660c6c5198232de3608cb7069a0d6468b4cb78d8232dc1a88c82a4774ce41ba923b0f7d)) (q (ReplayFast.packedGroup 6 0x2d3459ec351167949fe1328f8e92b70c24168895a997b081c191829104f9256e0e5810f035e01940a8875510b61dfc94482651d99096675181cb1d1101e665b830927860b440a3823f01be19b436086c50cee152c03c82590dc60d44753864309aa0f947528c6508023a8212cc6c112b6152c0a3823f035e019436786c30cda19dc26a920b1d3e118c2088c93197a03349668741002621a43be824904b2114265ec23f01e23a8203cc34b028e08fc2a581d927861b0403c81f186a22a7a03cc10f012e06bc36086c518ea15542a792cd18da07c426f8a0900f231923d1c24d028e08fc361866d0cee3a3c757929703963c1c7878cbd0f4649c636186c10d8a4f0c1a6835319b132f61268eaf03963c3c94b8f07047e3a3c06f80d70d861b149388eff051e00dc2168f0b0a1631ee36186c10d8a31ec6838359197949c61268eaf03963c3c0a392971e0e08fc74786c30cda1b1433b8323197a1e8e285927f1e150936959824c87b7043c0a642e180ca0974020807e849b09340b1823f05c21e8c1ed8e988f4706bc17087a3049a058c07682d11c9609941ed823f1d491e8e170823f049a058c74783db821e4dba170c24d07b63c1c9388e21047e3a3c126816301da06bc06b80650d8a07a4728876f06ae0c8c42d8eff0f460a3c145939d04160a447808ed304ce0b82938c23f1d1e025c126816301da06bc06b80650d8a07a4728876f0646216c77f87371c4b38941454e51821e025c72843db847e0c2474c809701da051c0d780d301ae01949478f59255e00ec01e8041008638ac7708f51017202ec946829108924ea47aa8261058a1164938424d82c603b40a3823f035e034c06b80650d821b14126836b07b60c2474c8097251e3d64957803b007a01040218e2b1dc23d4405d928d08924ea47aa8261058a11649368084a55f08fc74c810f02c603b40d7806501024abc3924d1781ae1b140ff82071a2d4a3e0ed8147047e07647ac83f7251713147a943db8d8a1b04126836b1e0e0d341a983da9ca3064c3a7d28f0ec10f6e36086c5156909360b180ed047e06bc032824d1d1e025c9c0874f0eaa21e442d87310e4a1d0c1ed80cd1ca23b4c020807f04d63c4279ac0a71c41394607680d301ae0194728807f007600f4710928d01723c0415793329ca308fc747809701da034c16e8f01251a0ba47108e258522103e01e80a687b7037c36186750cda1b0498c8ee51e263c3c32181d71e0e4f0c65b84131e16482c2f0424d82c603b411f81af1e6a0f6c749824d1d1a4e3474882cb26b6392a126c16301da08fc0d780df00ca1b0412e82011c964a2c169882b1d4e1e0412643db835e3cd41ed816301da019404b93810e9e1d5443c885b0e4a1d0c3bf840f1c4a394401e825d00fd3cd60b180ed04c20b14725440f80ca058c0d793810eaa216c3bf874f10f21c9407680df0d82103c79a8e4b00fe0b4c00380410f1a093612692df8b82190a79ac25d04ca4ef23c6cf29271a3bf2207c06502c606bc9c0875510b61e343bf8743012e03b406f80d30d82081c16580cd04a217041748643052209fc13e93a70c560c8c0eb8f6087b7058c07681af00ca0f6c04b93810e9e1d5443c885b0e4a1d0c3bf840f04c209741328e51251a3be2728c1af01be1b0476c82070596033412892df0b82190c79a440f82c603b40d780df00ca1b04725807f058a0b2c169800700823b64126939d0b82190c79443db82c603b411f81af04b2392c16282cb1d264e747484259847e098412e935f1d25090616682c31e5508fe120823f038a07440e781af01be036c06b80650d86103c7878f5d1d964e4407681631e4a0264166933d1dea010472892bf00fe1c9443c87e1267e3e04905842d1eea00dc1bd838704b23da42e083f307b54cfe06f86c108c211947ba8f91262f175c3214e51881e074411f8f0f267a3bd41358f8e881f08fc06b86c30d8a103c728937d1dfd394611f8e511dca09040e28eaf02c6073c7839393035e019404c82cd019a1cf443c87251e2202042008f0c9ca300fc9a08e509dcb1b0c98b440f81be035c36186c10d8a3b94231846b08ce49a432185d7081e3dba772c2411dca1f9c42d8755267e4da40208ee50fc221e439293910482071403293b31d6203b40b1936300fd4ed616a8f28a7673b943f288690e8207140d7806501320b3406693ad81da4dce0788ec6a6d33b943f288690e8207140e781af00ca4cf49b98ee11d56026416680ed019949961b982e49dcb036c932936924be037c06b806500ea1b0c776920b085a3ba41bd83871dca0f5a9b9d391267a3b5a9b4d265272209040e281cf035e037c06d80d70d86094c01b842d1d863d547908099059a4afc1358f82a4cb4e44120818d0dd207140e781af013649943068f1b1d620b5499e8ed7257e4d8e1358f26a67b036c92f526581b6019499e936326d2170497292650bae497c774526581b649929b4c0df01b61b0412c864304123bf29b1c09b272209040e281cf035e037c36093690c86026c9c880650b824b942eb8f531d824d8c78f53699ec23b3c7949363859a4afa99ec0db00ca094c12b82090b824b9499e8efd04d63e4a99ec5d71dd209ac7bc52cb87e60f62120c23d03a23a0c9d781cf1cf208fc73793911ce20b340e28e6b01da06bc0328099019a1d14415885d0e8221a43f2873d10f2) (q (ReplayFast.packedGroup 6 0xdcc2858d06998311ac0d78065012e033439e88790f3a074c0e38dd10dc633046818ec30a1649c26e8c0d70d8a3c6c795828b05220b8a660c6e31a060dcc66092709a07025c23586c30d82341c9ad8cc18a163cba4c2c17903a6071c235823f035e1b047478e991d123a4c371826106e626149ad460b82f2074c0e38b5b08d608fc0d780990c163a3c74c8e891d2609841b9935a96b711ac39c823f035e037c06b80650d862d6c3748e8f19824b1c7489335019a1834905842d0e824c1c74e837b070e21a474d87e52595330611f81af01be036c06b80650d8a0a3c9ce938d006e07fc70a8e8d012a00f412e80cd0c561cf42e085c910f23a7465bc72526792d6e2358739035e019404b80cd0e8221a43f2860b0d6e1d0c42d88290e7a21e4398817903a6035c3628cb70dc62d6c2858f2105164e74148840f1c6932de04b80d70d8a3c6c145939d0522103c7154b5b835e15723e5c6e30a16157235bc0df01ae019436186c5081a10b401b837b070e0a3c78e8eff16b64c7a305c46b0e7206bc0328097019a1d0c42d87cb0e7e21ec3f6875f02f2074c36186750cda182c90585e50d6d2d6e2e492ca8d6f035c06f86c302f2074c0e3846b035e019404b80cd0e7e21ec3af87ed0e86216c3e5860b085a0dec905874110d21f9435b8eaf1d8e3b041fb92e28d6f0d8c0bc81c70d9a1b3c2c580d70d86037c0e9846b035e019404b80cd0e7e21ec3af87ed0e86216c3e5860b085210bc905873d10f21ff436086c50d6e1b8c1918ce319be15ec98887a38b923c3235bcf591ea615ec1fb847e8c17025c23581af0c163d54285860d0f45182e36186b70d821b14371832319b20d94672850b0a12140430586051e163744185830723952d063068cd68e7305e40e393ac82f30d8c03c823f035e035c03286c51cce39bc74180970e724ebc0bc8e71051e082c736825d16823a1c1698b5b0c5603bc07293b11ce52d6e2e28e84968301e411f8e6706c63a0c06b80df0d861b140bc8e71051e00dc2168e7f0a1639bc1058e6d04ba4ebc39c8097035e019436786c10d9a190c2e08b410c560b4473c92971cd63a042c5857b16f118ae939824a82f301e41b18e83275e39bc39c823f1cce025c0d780df00ca1b0416581791d0e190c2e0862b04961e044158745019a2d060788e8082f301e473782cb06c63a0c9d7823f1cce025c0d780650d861b040bc8e7f0a1618346d786e31cf24a5c73580ed019a1cfc43d875f0fda1e8e20e877b802a06520bcc739047e399c04b81af01be035c03286c3241610a42168e7d085e00d4011837b070e172473d804307e60f643f087e30fca21e443d88690fb61c243a083a500320334253810b01da391c7358e7702f204f21b1c07903aa39bc1b1862b84ca3a121b1c07903aa39bc39c823f1cce025c0eb8e7905a2072c73580ed0cda06bc06f80650d8619d43608363196e49c43158e870c86170412585e11d021e04905882b1cfe1d1422c80cc8c571ce411f8e67012e0b4407681af00ca18ac3c0882b0e8a0334209845f08d24c4473f462b85a21b043628249069a0d4c5ab436380f207547378739047e399c04b81d71cf20b440e58e6b01da06bc06f80650d861b041b1824b0b8218ac3218e731d0e172473e920b1cfe1194066873d0e7e21e443d87310f122d0473883230c1a0a0a315c739047e399c04b8e6b01da39e40d7806519824814743862b26b51ce606b86c503fe081c1478e7086c7019403c81d503ae39e411f8e671cde072c73580ed0f460b443bd88790f3a0d8c17293a886c7075403c81cb1cd603b411f8e67012e39bc0eb8e7905a206bc032878110561d14066877d10d21f243c5873901be1b0c33a866d0d822d04738820706460d8c141862d1d0e190c2f08e812416116473f4b41847e07547338097039639ac07680d70d8a0a2c9ce8291081e38423d1c09705a206bc06f80d70d861b1475987810efa20ac43487450f9203341b083231ce20a3c01b842d1cfe1164740424d8d86119423493c080f31e8c03c824d06122a2a12ccf19271a3b72126c7a325664a6411f92b31d3209343d1933304b201e45a08d031ec2037c36086430d8619d43368b5b0bc1340e11f8e99012e345c0a381af00ca1b0c169846b26b64ea49af824b0f0220ac3a287e9019a4a3c0728f551c56142c9ce8d030c1a3c6a9afc6c30b923d4c5add20b1eaa142c5ad535b85a601940779374a40b0b1406f86c10c861704125920505c92dae1478eb080f3093411f807926662dac74c92971d114cce0e581d71d792dae03c87a3049a2dac1328f5f252e3b325b5c147049a01e412c87a301be035c36786c30d8a4acc5a09333058a0b2c9d48f1b051e4e7401b8e2b085a3d642288f550866142c5b553339a2e043c04b81af01be036c03286c30d823d64078845d019a1cf439f874110f221ec43487250e121fb43be824b0b82190c7b085c91ea6482c7aa850b26660dec004933d87d60fb4041533381a6035c0328019082e00ec01e842f017638aa947c0df01ae1b0c905842d1ea60dec23383de90cb220443286629683345c08781af00ca2d044ad82489683037c06b86cf0d861b1416282cb1e563c6c147939d006e38ac2168f5908a23d542198b4092b71e04415875702a109667ae92971d9501e63d1824d047e0c2403c825912b649fc944c6c10d8a) (ReplayFast.packedGroup 6 0x6441918f931d790f6e3a088690ea61cf443c876903ae01e49c88f1b07b63ac2957ce7d1e3e3d4c087938a849b0934767529da63e119479451d786be475a94cced900f20d5c93f9391240a08fc96381af00ca074c9348323059a033439f887b0ebe1e240c9801304fa0a44995928f81a60ba293fc0df0d8649cc5a28f75267e2daa939ce7b1eea11747b952678d86499a305c35700f2037c73d8f751d823de43058f72a4d31b0c7a98f5d2416142c7aa5205a63e142c79251ff8c1a3d528eec10f1ce1475e78d82cf1ec13e4e72887389ecf1b8c2ae4eb38dc60d920a6c1610299394603281630299332603c9391047e1d5637493351d4d1076306841c87b708fc03c93911d2206bc03281d51ce2058c9c08e51069a07a21afc2cd27690d5e92483d3265601e49c8823f01be035c03a86cf0cce1b0c33a86c506ae119c230845b1f0e3c8c7508f8b1efe075c1fc8429085a3d641c38323081616e47b38455199216ac9468ef086af037c36086430b8201e411f9391258e06bc06b80650d863acc1ab8f271f160b341fb80cd1e661d042408869085e1f9421483d907063e0a1abceb301be1b0432185c1047e01e49c892c7035e035c03283f91e660f6c7c983dd258e06bc06f80d70d861b0436287e50fce21a442d87410eaa03341668eb11d223c8c0e384811ce210bc087842902a23c841af83570a1633627c9c06501be06bc03c9391047e4b1c36086430b823acc1fc91d703963e4c79251d787b6019406f81af00f24e4411f92c70d82190c2e08eb307f23ac47c9c2cd019a1d1c9cf91d687b7019406f81af00f24e4411f92c70d82190c2e08eb307f23e4c8eb87e50fce21a442d87410eaa03341668e911e4a0754738816307b5475e03283dc9f27019406b80df035e01e49c8823f258e1b0432185c11d660fe479980db25d63c8c166870f04d6497c7784f338d86200440388690f9a1f943a383d9019a0dec1c182cd1dfb10b47904edd8af6475a759c23f1d664acc74c4eb381be1b0432185c1035e3b747af8f8b0392074c1fb8ecd1d663a1276ec0df0d82190c2e081af00ca0fe476e92b31d7a3d640e38e79021e0f743f087e710f2216c3fe8755090a05342bb8ee582ba07da76ec3f901be1b0432185c1035e019476e854b03ae1ce40b1810f1dca47fc1ec4ee580124aba76ecedd25663d7276ec3f901be1b0432185c100ca3b940e98edc9d67043c7594ee581be035c3618f590af6121440088690fca0f641bd838323b93b760ed8ed9847e4acc0ec4ed38e522002759c06502c605348fe83dc9cf71b0498b4e73859a0c8c00a8017033610541414e4782c6394271ac03704a5340e1e9866d0cee071c0e584d48e1f019438747178e2e0f72126c4650d8609342358d029ba3043c0c94d0388d2072c5ad4b6ba4163e0238cc7191ef611847c247399eba075473c43638e7a03320bcc241058e3c6a03cc179038e01e475780ed047e3a3c04b8739035e01941b18f0f1dca033439e88790ffa3c44786860b8af6100424240798e72037c360860b0c8617040bc81c706c608fc03280791d463b2c04b80ed1a062dac06f86c10c861b0c33a866d0bc23e1c90584591f01340e03c836324fd2dae0d780cd0e8221a43be80d70d8a18ac97492d880f31ce406f86c10c16190c2e08179038e08fc0d780d700ca1b0c362807916d63a240768d031a0e0a3c01b81ff085a18ac04d8e9e9a0f4b1c74882070c55340e361846308ce4b6a5b5c0790e72037c360860b0c8617040bc81c7035e019436180971a062dac9b9862b08c6119c9e04b6b81ae1b140ff820716d5340e04b80790e72037c360860b0c8617040d780d700ca1b0c33a866d0d8a03b42f083d32416340c0ff8013040e0a3c98f84632539340e315845d196f118c7bf407980f2182c0bc81c706c608fc130825d04ca3b347528cb71e6533061fb8484996f037c36086430d9e1b0c33a866d0d9a1b142f08ef90b163e2c905938d0af63e0c793850b130b0c8c66840798e72037c360860b0c8617040bc81c703a60d8c03c81af00ca4d4475e8d171eba025c0768773253218aa3b9c6c308c6119c7aa920b1ea51ce60bc81c703a60d8c36786cd0ee60b4475e8f5d1ebe162c7ac82650e711dce0bc81c703a60d8c36786cd1d5e3c1c78782cd058e3bfc780938d1e223b4c2c58f0d04d61ce62bd8a468c1705e40e9860b0d6f1adc16982d51e0d1ade78982d11ec1182e39c817903a60d8c11f81af01ae0194362860b1e263a9c7b08f9124d2025c066873d10f21c943b986b71e520a3c14581ff04160a4477e825d008218ac041822d0bd23e4a35bc23f1d4e025c0d7806524d2033439f887b0ebe037c06b86c30646064c0cb80150a163e14905842d1ef60e1c7b683f325423e32305c73902f2074c1b1823f0d86182c7878f5d1d461adc7928323130a11942348b5ba5ba3e024c2c6b71e4a081c11f8ea3012e06bc06f80d700ca1b0c066873f0e8221ec43487890fca0a0c3068f81241610b47ba837b070e17249658f688d6f08fc7518097035e037c06d80d700ca1b0c362828f006e07fc105842d1dea3e0412e804108ca18ac06685c10b921cf47ba8879196d182e39c8179038e074c0d780650d861b042358b5b0c16261404b80cd0e8221a43f286b719823abc7838f0b1e021b8c6814cc19982098412e8ed89a07)))) (q (q (ReplayFast.packedGroup 6 0x3a1e79480a1256e3c4c1a586b70376025c03280cd0e8221a43f2932f1ef6134c96c8e86a65f0e0c99783f71f194cbe03283d68f1b1d04434877d0e7a21e43928f2901424adc789834b0d6e01e403286c50f1a097410082e1051e09240ae802900660c240ad8e86a5c706ec04b80790d861b0423b85750aee4b749c88e7b1e3e4c5c9718f270fc20fe443c87fd090a3c8a725c3091c954c5e97c8f6f260f11647b952f988c2116c7bf4f01858e0b4478052e9a5b239c2971c6c108ee01941ab838325be0f7a96ec6c108ee19d433692db8c8613142f052d9821e4b2e18492cca5930a0c950c01303254a762e483dea3bb4acc7ac51d981da03c47ac92971d8d340e217848087b700f4055424da4921b0c1ed824d0146482c2388429085a3dd4217837b070e3da41f98f8708b603c436086430b8212048ec8efc849b0f6c7c380790d821b141268d031e4a4a740dd91dca53b1b041ed8f8100f21b148ff91dca53309943154e3588b201941c18e34a3ff1b0432185c108b203c404b8065059a033439f874110f621a43af87890fca1df47398efd1eea39ec787929d1f1d3bf60328e3587ee0f62681c3db1a061b1405092b7051e3c3c1058e351de909361ed8f811f0e09347ae8ed98d8a47fa126c3db08ea3dd41fb80d501b211640788d03012e01940dd824d1e4a0b34066873d0e7e21e443d87fd0f1212042178411086210cc1408f691c7a0a4497c424d80ca1b1495b828f1e1e082c168824d1de908fe11f80cc8e2721e43fe848087b701e436786c30d9a3b641ed80a30e250f6e36083db0a1601e477e4ed987b6142c336867708ea11c476c84d49c6b097451d43db80f21b3c36186cd07b6028c2388713885210b401592a087b70f6c16692990a1606f4681809700ca3e4c7bf810f01e2117438943db8a1606f404b86c31c6a0f6c0518471005610b294cc06f1a0601e436786c30d9a0f6c1669299014611c4214842d254303841c38f6108a94a6628581bd012e01943608f7f01e21174066874110d21f943be92990c86170494d8f6f1cf63c2c7c1929d84ca4ba294dc45d00ca0fdc1ee5299812e142c7bf80f1037a019422e80cd0e8221a43f2873f10f61d7c23a8f6f07ee064c93fc01507ad0f6e28581bd012e38d472383db263d38d63628f7f1e42117405092b7051e0d5c0ff820b1c69340e0c781911a0601e436086c524fe47761b68f5c9a07340c05186c308e210a4367842d070e115401591dc9a07340c28580790d823bf6362836d1ea9340e28586c30d8a0c8c6818029004a00ac06e828f1df949fe04b86c506463c9405092b71c8e0a3c7878f8103fe082c1688ef504ba01047c380650d8203c422c862b019a170439f864310f611d438493311ee947fe03c929aa3bb01e436680e11ec303f43274ed9a65e3d52681c50b031e025c36283231a06481405092b7051e07fc1058e351c8f1b14050828f006e1b0c238842c9c6b01943608f6f1efe3c2c776847501e21174168825d0c8617043154d038646063c1edc3db08ce142c04b80790d9e1b0c1ab80a308e210a4216838708aa332607d80e086af01943628f211efe028495b80f106ad2d062f0864287b7119c285809700f21b3c36186c507b6028c2388429085a00dc1bd838708aa2d04664828f1e45332604b80f107ee4a825a0c6c5058e038414780fd1e290f6e03286c51d863c847bf80ed01424adc1abc28f07ee3c2c10582d11dda0936066825d008208fe3a08729010501e611f824d01e23a8412680f100f2037c36186c506ae07240e583db262233243a78d031c6a3d747c08f9106462d0271acd031992093407883db26220d5c0e486c30d821b1471a8cd719b2391c37191fe9c8f01e406f824d01e20f6c3a78f8c9c6b0d5c0e4824d01e2340c1918f589a0701e412680f127223c8a664c3db049a03c49888f7f06ae142c12680f103963e1a3a7ce7b1ee50f6e6818357a75a093603c823f01be1b0c1ab824d1d3a482c73d8cc8849b0d5c11f807927224b1c0d780df00ca09341ed81c70392072c1af927f019a1cfc43d875f032a3b648ee460b9d0e3d84087832303350f6e1268357047e01e49c892c7035e037c03286c30d821b1430581d703aa0d7c71a874f24160f6c76c875f10f61cfc06692af26960c8c66c8cd71c8e18b47674ed9832a065c08783231cf10f6e06f807906ae075c1af823f27224b1c0d78065253a0f6c0664e3581be01e43058e7b0e9d182e30592489ba31d0c42d88291e363ac47928f290dc615642bd8f228c1701e41ab927f047e4e4496381af01be01943058ed9100e074c3e6835f0e8f1d1c066424d86ae08fc03c9391258e06bc06f80db01ae0194361824d038e07240e5926906be481493f8323019a1cfc43d875f1c6a482c6e88f939d06142c73f4e358d863dd42858f6f1c6a10b2126c35700f206bc06f86c32532075c0ea835f1f264b243a7920b1cf64d2c19192af1c8e0932957ce8708ca39fa723c0651c8d1d3e0ea81d706ae08fc03c9391258e06bc0328ec11cfa4abc08781630e9d4b269c88f1f1cf64a721afc35f059a0b3c7a98e7b1ec10d7e9c88f1b1e3e39ec1af4f93a53207540eb8357047e01e49c892c7035e037c03286c3019a1cfc43d875f0f124abc9058e7b07b63e4c0c98013021e0a0c9648e869f274a641ed874110d21d4c0eb854b035e) (q (ReplayFast.packedGroup 6 0x3ba4132825d1f063be4219928d1c813ba603280cd0e7a21e43928083000e18aa739c1bb012e01940048e731e1e3c442008eff1dd20b340664f6d8d8a02841458f6385ce0382774c07900ca1cf443c87250ffa020424292eb02ba15dc757810303e939ce00b81bb012e019416880cd0c561cfc132825d10f63e0c77c875f0f1239cc9dd4b7f86ae2dfc7a98475249139163718f809c7b1b3c36186c11c621b8c2ac847b082e354c98f939d08a138c67c08f25082e4e742198e3c96ff0d5c032807b1c62115c04b81bb0d6e03347228b7f0e86216c4148ee90376115c9648f67099a3a0a722c73f10f61e243af81bb012e499c3c68e731c893ba60dd84571e1e3d9c7894e458e7e21ec3f6845701aa036403d809724ce105c217843108663db4722805b01751dee39f887b0ebe06ec03d80970ef52dfe03d86c30d821b147ba8f091ef61b8c66c83231e3e4e34774825d16fd38c60dd845701b2025c362847108ea3dbc78482d1019a1cf439f887910f61cc43af87890fda02f420b80091ce632f678f939d051638c414880aa817b0b4406a80d9012e10bc21884331ec638c49ce805b1e3e32f405e4ecf8376025c03280091ce6020c78f825d271a3ba21abc09700ca0f4c22d83f706ae2d5435b91d91eba06f476751d987a60d5c5aa86b707ee116c04b806503763b3e066874110d21f947c249858d9a1b3c2c5807b0d861b147c88ecf0f1a15ec4c24f8587a60f5c1ee837b07064d2c9858f8486af0d5c7ae8f07037a492422d807b012e01942388f550706476471a85c71ebd47663f187e510f621a43f68741082e033421982cb0fd738ac9ce8f1a86af116c04b806503760d5c35b80cd0e8221a43f2873f10f61d7c0dd83f708b601ec04b80650ef60f5a1abc471037603641fb845b012e019436291d9019a0b3416883571dfe0e0c9ce828b07ae388414887eb08664d941ed51dd8866352a8ecc0650e7e1d0443d88690ebe1f941eb824d837601ec04b80150706066c191835680f701ec8ec807b26224774126924900f21b043628e7b06da3d4a126d249049a4c4466051dd80f64d6c8ee535f8d821b140d883711d794d6e03c86c3049a1b0498885750aee01941fb9249266b116c36086430b824cd294ed2971eb11e8e23483d300ca1e8c1bd838326964c2c94e83dca6971b0c99ec0a308591e8e23480650f460f7a99ad33107b94cce5aa9248a6631f8443c87fd09094cbe1fb806507060f5a988c24d1c3b11dc924440f807a0e0c21980a90e6a21a43f28e1c80f7093403c840f01c603bc07280f11e624b9c1918e39013a01ec98192f926224c0c2a586c51efe4b647868309198231c43068f8ca60711cc7b9407b849a103c07680f100f21b0c360807b0aea161c76352f980e2038203dc24d08de01ea973ce39273a3c8a5aac6750cda1b045a0407b881e03c407280ef018209340328e871efe3cc471c8383273a3c8c191860d1e6a21ec3f183d70d8a01ec5aa4f358ebe1e2479a440f8d8609343608079081e11bc2ba86cd25b6193a971c3fd08fd4b6e05186c3085a0e1c015842901c203f40fe440f849a103c97c92e7049a103c97c8459098a3dca660c6750cda1b0496d440f881e0b340dd824d012e0194066873f10f61d7c3c48cc125c63cd4973c4c51edd4b8e660840f059a025c0dd8065019a1cf443c87fd049a3cb497392e91e5e4b8c9648f6f09a639fa974c6c30d8201e42ba85771ef14b9e2628f7a9ef31d3c73d848508023de2971c6c3049a1b0403c8f2d0aea15dc20782cd012e06ec03280cd0e7e21ec3c4873d10f21ff4191854b1e5e081c14184112592479c96cd3031d014b260dd809725b14a6603286c10c86170494c8f8a9e5b11cc23b8f7a9983103c166809703760194066874110d21f9439f887b0f121d7c1918cc11e6a4a7479683d6a53b0fdc7bf4f2d8ebe025c7964f3586460b340dd80970c1a4b22796c0150325330620782cd012e06ec03280cd0e7a21e43fe824d00f21b0c3608f2d1f0a11dc2ba8f7f0aee3302796c40f059a025c0dd8065019a1d0443487e50e7e21ec3c4875f049a39cc70e80650d823a1c1ef85c10c863e32743c4771f1938760328e1c881f0934207840d1d0e3cb47238f3524ce117c9884f3588d2116c7c64f2d881a4c7c22d8f229d0f1b0c23780a3085a00dc362828f0d861b0403c846f0aea15dc051842d070e0dec214842f081a4c7c78e8f2d07e61f8443c87fd08fe3c8a207ce87081e117c2328f7e881f3a1c16a81bb049a025c03280cd0e8221a43f2840f27223c8479a84c51e3d3cd69c883831e5b01947918e1d87ee0f5a207ce8705aa06ec12692b7081e387412681bb012e3cb4797c4c51e113cb616a8065019a0284362828b0522131439e88790f3a0b54796826105c5387616a809703760194066874110d21df43f283d31c3a3c2c9858f2f04c2092c00b83de9c3b025c03280cd0e8221a43f283831c3a0f5c1fb8f0c9c3b0e0c03280cd0e8221a43f2929c881f028404b8065019a0934362938d273a0a2c147829103fe103c262873d10f21cc404b8ee91c620104053440f812e0194066873d10f21cc420780411e6a01942e4825d0c55103e39e88790e62025c2078e1ca56f0b5404b81bb00ca03343a088690fca3c8477f92b71e3e134c97452b780ca4b9a743c24d25c63e1474384591f19) (ReplayFast.packedGroup 6 0x2d1478f4c7b80ee01e436186c51d1e2d1477f4b6b80ee01e436186c51d3e3c845a2d2e1035926ce03b86e9082226ca4dac1bf03863a0c11e8ea29367026c1fb80650e270334389873c817b3c849c68eec80ef3b6403b407b8fb21f5c1bc407780f201ec05e80ef01ca03c403b86c30d8a3cc47ac8f8d25ce0c8c2168cd71f0e18347bf846f1365259695487e280ef02f407880e501de038c03d80790d861b147988f591c724b9c191809d12ca038423b847516a202f407880ed1d8e01ec36186c500ee48ec509478da4e231ea207c05f24b90936191830918d502f69958079017a093422b840f0f1a103c22b846108ce26ce36186c11f0e3dfc96d8574881f115c36186c108b6117c22c860b24ce15d473d92db1edd093603c824d081e06ec94e935e8f1b1d3c924442d8d861b0436283230dc63362207d2b3081d107623b8f86881f093405e939100f6019404b8f59136a3c8a126c0bd00e2025c03c878d049a06ec0dc935f252e040c3d18e7901c2134c04e80a31ea638ac2078f5486bf15ec4d9424d9db21e3405e809700ca09341af80cd0e7a21e43fe841d249239ec9748f74883b025c032878d017a09341af80cd0e7a21e43fe92490f1a02f49c8807100f601e436186c51cf63de47a98f1f0af60c8c7608967083909363c6824d24920fdc1e980bd272226dc2168f5c936f0fdc03c80650d861b042ba8577266910b603d80750d861b1479291ff064610b47c0424da4920fdc3c680bd272201c403d809700f2019436786c3049a0d6c75e810301c202740518e2b08a23d544cec43313390d6e2a5827b1db9093605e878d0d82190c2e0939100e201ec04b807900ca1b0c3628b45020603840518967136e09341ad80cc968b152c1fb83d300f6025c03280750d9e1b0c36686c50b162d143bd8eb1019a0c8c126842d92ce3314214842d0756102a5a2c6c30af64bac4d98f328f1b1e3492449b586460b34066873f10f61d7c0cb47a3837606f47ae427b8d9e1b340ed857b0b1609ea3c6c0bd00e218f412b477b9d7a0b34758427b8d861b043628cd11b42367413d835b1e3509363a088690fca1cfc43d875f1c6a3bf41268f54817b01e436086c506da02f235bc2cb24e902f605e8f59017a01ec03c86c30d821adc22b877b19821e347b9920b09a64abc7c69319061232943168ca08f1b11a47c6477b88ae1b0c3bd8b451f2211a42328b6b13691dee22b86c316aa482c65b8f868d6f06ec05e809700ca1dec3c68cc10d6e03343a088690fca3e343d18f2f0ef602f43c681bb012e019466086b7019a1d0443487e51f1a1e8c2a592c925b11e3603d86c30cea19b436086c508e611dc74393031e1a17942e48cd51b560d44680477b8376025c03280bd0ef634bc35b80cd0e86216c414878d1f0e06ec03d8f669a5f01e45aa80731eda3c3479182d1040e4a623bdc1bb017a01ec04b80650d861b0436280d90ef61adc066873d10f21cc47c38f8d0dc633641918f231c4a4b9a3c6c1bb012e0194066873f10f61d7c03d878d145b0c8c0cb477b837602f404b806508e211d47bf8f0d1ee60e0c16880cd0e8221a43f283df04b3171c7c540bd84b228b405e825900f21b0c3608e1d0aea33042bb928b07ee4cc43bd4cbd8fc62dfe43d87ec817b096405e8a2d88ae116c22f84591982499a05ec259017a330435b84c514592d6e05080e0945b330404b81bb00ca03343a088690fca1dec78492c9099239f24c2c0a308511dee03283f71f090d5e1918966817b06ec12c809700ca11cc23b846f0d6e03343a088690fca02f4784932f1e1502f604b81bb00ca033439f887b0fda1e2439e88790e6211bc23980d900f61b141ab83f71e5a3dbc05e841b082e18340048cbc86af025c0dd8065019a1cfc43d87ed0f121d7c39e88790e4a11dc239846f00f60d5c7b780bd1d9e105a1abc09703760194066874110d21f9439f887b0ebe01ec1ab832324fe066a1abc09703760194066874110d21f943c692b70b924e343878e3504ba3bb212cc0970d860d5c5bf860b04b23d747838f53037a01cc905924900f21b043218f6d0b823d7c78d840105963be2305c6c308ba11645ad425983762dfc1ab807b012e01e403286c30d82390435b80cd0e86216c41489b500e609647878f130dc626dc2ac857b1d5e107608180e084b31b0c905809703760194066873f10f61fb403d86c10d8a1dec12c89850646336420e81bb012e01ec39f887b0ebe133430549858e86216c414873f10f61fb40dd807b012e38f43c6425987da01cc04b81bb00ca03343a1885b10521d04434877d0e7e21ec3af807b0d861b041bd8015002e0fac0cd85c10646094431592c90f1a0d6403e825d1ece28b412c81771d051dee361920b0e7e21ec3f6875f0e7a21e439281bb00f6025c03286c10d8a1dec697832319b2066c002808102ba261420ec41d1c89261603c8e73130934be361920b00e61cfc43d87ed00f6025c03c86c10f1a38c43718d2f1eda4c7c20b840308623c72739c10303e526d636186c10d8a3dd47bd86e319b226d41918f6d1e3d390603d80790d861b043628b550c8601cc90585c11eda39cc7208f111dfe100419183e5198939060dd807b012e01e403286c30d8a0b44066873f10f61fb477c84011f063c9c20b8433064639044b391d981fa038277cc065019a1cf443c87fd0902))) (q (ReplayFast.packedGroup 6 0x1b3c2c586c31e463ac471192051e4a15ec8ee460b80f2037c999441d808e4bf203cc0792491078e36086c5153e2a241a88a8a80f31b1403c80a1051e01dc3368677083a11dc23a81e30c1637720f1c079083a11d423b86c501420a3c03b866d0cee078c6f7860b929e135220ec6c501420a3c0148f6c83c7025c20e807901421b141458291051e4e749c692ed262e182c4a781e292b71b3c22886c30d821b147c98e811c2210cc6668d5306b23232305c0770c1637da4a7c033005205d40ad460b80ee37946fd8de31ba60b44023843301d610a697d80aa80f301e4924841d88523a640df89b5083a399a214c1bb03721e8c73c841d89a610a220ac95b04a10d5e2858f9306123c3a03cc079249109f65448353154109362268405011901e603c80770d9e09343748e991d3e37747478e671d4201b4080830903c611d4070809d04fa1052126c07906ae078c03983d308ea131436786c3049a0404070809d08a210747aa92691eb22674715441d8d861b14191894912ce25bc4b18f9308220c24785424d80ee1b0c3628de51bb637bc8e9824c86af01dc36786c31bce3c6c7908eff1ce201b4080830903c611d4070809d12ae254c13ec4510822253a0f1c66d0cee10a426a4079a49201e403780770d82078c081827d16aa190c07084d3003a10741ab8ddc883b040c037816d16890d5e03b86c30d8a474c1ab8dee84fb078c03b827d23e2377213ec47703c601dc20e827d23e237fa20ec07723e237da13ec47525da115c0f1807906ba4b1c285827d10f61cfc3f18825019a10742ab857723c91076285847525da115c03b8dfb1bea0e0c4db855684fb142c23a845700de1fb413e816d0c163d647a98383082e10cc4d98e2a84fb1d7c2858077145a37ba0f1c06f06ba01dc36786cd03c61ba474f8ddd1d423a2408080f504fa2d5407084d3013a10542c58ea308a210442bd899e83c7078c2668b5483c701e41ae92c708ae11dc23a827d0f96284c0f18ecb01ea1072509cf7f01ea3b0a0f1c32306be4bb436686cf0b161b0c362850b0c16334443d87e302ea284c0f18ec11d8e0e0c4dbc47d07ad1f2e7ac80f51d79182e3af850b14590d7e03b8de101ea37ea03cc06f06ba4b1c03b8de71e423bfc034835f1e5211943e5816d00f226dc06640799e423ca42328eff00d21d043a1886910b61f94414860b00f23c92305cf211e5211943058e90936f26dc79147cb9e420d7c79484651dfe01a4748835d258e3ac43e58f2908ca3bfc034874110d21f94650807989a63c7c1c1807907bd328679484651e4a142c6e847cb819a03d4791460b8f963c6a1afc0771bce040403786c106be05b43058b550c86038400e8b4587ca022a305cf211e46116477f806900ee379c1ae92c708ee11d430580cd136f03ac71189b3809e4c82305cf211e3e0e0c7488f250a16116403b8de7258e1cfc43d87ed082e10c42198f1d1c460154990435f9e4601dc6f381011d223c84037835d0d9e1b0c3668eb101ea09f496e80e10b163c94285835e86bb0d7416682cb1e0d0d761ae8f1a84fb11d4976847708ae4b1c066873d10f21ff4305827d0dd23a6474f8ea11d123a8c3c6857b0822120a13ec45708ea4bb4066873f10f61e243af873d10f21ff423b80d505d20a4413e83231eb23af47ae8f531ebe269e1fa92ea84fb09f4009820703363c2c2858f0e8c171d0c42d882908ae3c847488f231e4a3ac4285857b0aad10a623b8b5480ef3b6403b424188ae118473d8f5280ef01dc9954179848205e478a425988ea13520a6c383253d01de03b924880f33ca42e48efe80ef01dc03c8259029a1e3220ac6cf0d86027c04e80a31c2a11444ce8e9e86bb0b4477f414d80ee01e40a68259a4f23a620a6c07700f2096420a814d00ee01e4214835d1cf649e474e435d8d8210540a686430b822d14166827700ee1ba403286cf0d861b145aa920b0c16027c04e8e8f1d3e3a942288459082209944b189a706ba341a305c6c3082a05345aa920b00e610a436086430b822d14166809900ee01e40328cc101c226d43058103019a1cf443c87fd13663c2c7c184011df126ce20a80770dd210448f3848108023e3c2bd8ecc88531b0420a814d0c8617045a282cd013201dc03286c308b60fdc4db89b5019a26cc39e874110f221a43fe87e5253612047518f81085e027c214441580ee01e40788259a4f23a820a6c07708ee26d423a847108ae037406c8b45059a026403c80650d861b14066874110d21d4c12c8ca1082a3a8411e81ad1d02041c08b814d1cc5328603b80790d861b1474e81ad18f700cc129441580ee01e403286c30d8a26cc74f823d035a39fc0838117029a397a12ccb4501320b3403b8477136a115c03280cd0e7e21ec384847508e2036420a8c7b1e1a09647bf4415813201dc374807900ca1b0c3628e9d1e123dbc0d68207082a041c08b8019007e397263dc07708ee26d4238845701b201e436186c513663a7c785823d035a39fc08392ca968b01dc03c8b45272249e47484b6ba5461c925a2cca100ee01e436186c1168a2d54321807307a6482c2e08f6d263e3c8c77f8f27013611641688401098a26d477c4b45994201dc06c847108ee11d463d8b4516d626d416882589943039407892e684b3026c22b8065019a1d0443487e5136609649724b4580ee01e436186c51d3a) (q (ReplayFast.packedGroup 6 0x4e4496386670d8619d436086c505d24a341488de30b76080c9bf878b10d21f941ec85c10c8611dc8e98b510bd6334a3a1c0771bf6040c36786c30d8a374c228843312c633348e981cb08ee4be238cc00b04824e4403b86cf1bce3c8c38c8053009e496c02a8ed708a2388c78e84331e4e16ac570471980ee4e446f3810300e21c5e04481831e3109069958241249109ee3628719019a01ac4b6860d1ef5090613d800b00e201dc3608477085a190c2e087171bde3d541208f590f963d4c7af810100d60e0c1fa83d90fc221e43fe848108621dec7a8471780161b0413d84770c8617042169391258e06ec3a18f211efe284c7b78f83059a01ac22d83f50e2d1d0e0dd800b0d8209ec23b86430b8210b49c892c70c16040439c82e905221e0416683230f461d7c3a18ec71d823b34075838307ea38641ec928d0fc63aac43d82030f124dfa3a1c2cd052210b439c81010d82190c2e0807101ea039c3a1874f0fd6013c1c18203011a4dfc1f68791273e0f623afc2910ebd1fae77882b31c711e8e21684770d8a019c03588991cfa075497c475f86460b3439c81bb019a1cfc43d875f0f124a849bf47818e724e440388eb11e463c9c78f80f507ea01ac1c183d90fc221e43fe848108623c743bdc055081202323a2c7431d8e03ac70c474381ea039c71c473988c24c1a305c0771bce0d7c6fd8df51c060b3422c806b070610761fa92f284f7002c9c892c70f4610747aa8f5d0a1649247ae84631d7a4e442168f590f963d4c13d857b00d61436066874310b620a42ab441d80164e4420e8f2106463e0476186cf0d9a1b142c58f7f0af62aaa20ec41d2491141e3858282883b1e8c0059391258e1074080842d0a0e182c39c82e9052214347a3874501ea3ae23a2c0cd0e7e21ec3c4875f0e7a21e43fe8f4b0a161dec7588f1f134e3c9a286c10105d20a449c887390a0e1e8c28680cd0e7a1cfc43c887b0ffa1d7c3c487451f0e3c8c285877b86464dfc009819a8e8b1e8c9c887451e4a3e3c7ba832326fe0fd41408013090210440cd47458a161e3239cc2cd0ef63c94791850b04f5182e22b846124e5143608080710c163b1c073850d1c71182e080807101ea03ac70c850d831249f2283c6cd0d9e162c362806b1e3e3dd47b98ec1064615ec4b4442d88ea39ea20ec0771bce0c8c4cf441580da014c046435b8d8226741a88c9286af143428391ca851701dc6f391d3085a37fa126c0a10da21b14953828a817b1d0c066400b80164caa03cc05323c5002e362807901ae06bc0058e991d3e3a3c04d806905a202f43aa8ea7271a4e7414584651d1a38541488047049a10a40758ea0849b10cc75040bd9d1e0b440348e9f013606bc06f80d70d821b143218ea51d42170422c824d271a4e741478e8d1c2a07fc12f80bc849b3a7c750845901be1b0432185c11d4a2d5404d8e8f00ee37740d7835701d6093470a43579d22081c168806900ee377468380cd04be1d0474b8e8d10d2014c906877d02e609441848e66817b03ac315400ba49202f47838f5500ee37bc305807901a6036c06b86cf0cce19d43628f591ebe002c13b938d273a0a3c3f58ee10b761144010843304be02345b684050b563d42005c0bd1eaa3d6422c807901be1b0432185c11ebe3c1c68b806900ee37bc3058097035e0d7400581cb0f9618ac12f8ee100a60f948ed400b86ba02f41ab8e79021e01e47ac8f5500ee37bc30583d324d2002c715824d809e034c06d80d70d9e0932005c459012e06bc075843300150d5e05e8f551eb2116403c8f5f1e0e182c1e980970d9e051c0e381d50e723af43e5926906ae09dc9c6939d0fd63b84228843304be29021abcf0700d201dc6f781af01a6036c1ad83ed07f649647a841e380d24e9205ed2490c1601e40d780df0d82190c2e081e31e163e0c2668e7f06120d5c05e825f25122cfa1abc309021e0b4403482070829078e03c80df0d82190c30580d301b6035c03b86cf0d8a10741ab938d273a0a3c228802103c61d143c08de48e8b0c247428e6d12b6097c1a68a3c86af107403c860b012e034c06d80d700ee1b3c1ae8357129e26cc19187451bca013c126c24d01751d160e580df0d82190c06980db00ee1d141848ddb009e1e061f2808c8e8b081c03480df0d82190c2e081af0d9e1b0c362899d18e231ac128844d08261e0402d882b0e8a03341af840523b526ce0e58f231d623bfc738845901ea4b224a7c6cf0d8a11444a78323133a256c1848f0d136638824adc6c51d0226cc708494f9e463bfc7118e7108660c245474357883a182c1e9807900ee1b3c0ec894f0f1a474c9028357009e0c8c4ce91e10899253e367895b08a2253c191899d06ae1e324a7c6c31e463bfc711920508660c24646441d80f2182c06980db01ae199c33a86c5038e07544a7938d273a0a3c2dd8021083a0234202878d0a164e247c78ef50b563da220ec09700ee37946e98dff1bf637841af8de300d20b4423184330839253e03c81d5038e182c1e9894f136a0c8c4cf80d301b6055c93e49b58d9a1b3c2c586c30d821b147918eb1240a3c942bd8c9f1b420d64668494f83aa1b3c0e380df0d82190c1e980d301b611444a78323133e055c1f28090936710cc552499f8d9a1b3c2c580770d861b148e98dff1bf637842bd8cd0933b1b0c3628c7118d61044633494f8d9a) (ReplayFast.packedGroup 6 0x10aa12ac07104a9095e0388256851f0284147428981420a22146c0a105191be636086f88deb1b0437a433f8d8a0cfa379c6c10de51bde36086f68a4f1b0c29345298d8614a2295c6c30a551496361852487d701cc1f5415b80de056a045c06d0115024603680908177027405d40b9813a02e22dcc68d0b7116fe34685be8b7b1a342de44bd8d1e12f2046c06d01191ad634586b4868b1b141a243418d8a0d0219ec6c506791d0604f91b8834f027c0d341a5813e06920d5c09f035514b6361852c835310340d4473f80a6476a39ec05523c11c6603891a880ef01dc6fb47178dfe1b7a374c06f038e05bc0ad4667852208ca305c0970216064a216c8610f310d7e077930c86bb071c0f9416d80de071c0b6815a8517096c171427b8ffa120a129d2d30f9109062ba849d0a5508f69b5876283534acc005417d8f9a1fd20bcc05324190336398808990f21d72005c0891e86022479c800b01120d6c066818d047a1ba404f86c30d8a09ec0d5806d18f503360058dcf00da1b3c14580d3011a1024226408980164d140d4800b031a01dc066939102f202249a88def1eaa3af47958067036605f404d80f31cb204240af828b03a20d749484089801601dc12081a9019a4e440bc800b0112094a1aec463267d0a2e93c800a84a7026c11e80771bd24c3c6ed8de100ce06fc9a08dd70212057c93c81d11bfe118c94840cd8352002c11e818d00ee0a2c06693511bde3d547838ebd1e5606cc0be809b01e60b1472c810902be49e40e88f5d0ee64a42066c00b00ee0334120c0891bed033600581a9019a02260c48dcf00da0224069927882fb045c0be8c83249903363c6818d0dd2104c04d8f01047a0a2c04f80770d861b146f28de9261e376c6f08309037e03343a088690ea606b499d8dd6835b04240af814a8353002c9a28241001606a479c80771bde373c1af41a984824e44038800b031a1b441ae81a90dd2497c1298257057e06b401080330b8203f4046924d07da037c0d781d1080e3d0c0c686e90f1a027c04d8413085a019c75c8f471e7e3d2c07a8f3325d510b611e809f1d0239ac7418e7d01ea4bac0358f32835b09049c8800b00ee37dc6f381ad0c1a38121aec35d0016373c120835f80e204040c4808886bb090400580771bee06b470280772722379c3068465059a08f46ed80671bc206d404d8dfb06be033439f887b0f121fb40d4829104fe005c10184191bc610cc9468dd2835b01dc6f081b501364e44038809f0d861b04362842d0c161704321825501be00cc0d6424180164d14120435b80ee37b2120c00b04823d5404f86c30d8a4df403b8def1b9e01b4080808901363af40c69351036608f4145835d1eb21f2c22c80cd0e8221a43a98f3902ba06cc03b8def02fa4eaa13dc27b0f190906924800b013e1b0c362937d048109ee2088e770cce0d6a120c00b0482040403686d104f60ba415f804f2642139c046466786123c121adc35b18f10a0611391c884f7002c11e824102020d7413d8099031a1ba4029920d23b605741f6866705d24a341488f430e8a1e341458413082239dc0df80cd05021cf4002887908521ff42408e388ccf0904029818924190a2e03380691cdd0a06066873d0e8221e443487fd0ea612040a583091e1909ee036823d1e423bfc75893251ce23c8c04d80690612116407a80cd0e8221a43a9877d04f6052c0ae815f1ca509ee03486c1020e004c926825101be4b7a120c18d0dd208f404f80770d861b043628de51bee37846ed806905a2026c0da830904823814232860d1bce4d249c6939d051e0a446f18dd30066039c0238429249a10440e88ca50dc637fa120c09b00d201dc3628dfb06be1164066874110d21df4120825103fe081c1478de6848301dc36085c10c8611d470185c71be9002e005939104823a7c3aa842d1d3a01ac230838304f60a047498e991d2e01dc6ee80ff27223a4416692c700e2060c03c80891d1a007c01d804f00aa0a4c1458e151d36399c0748435037e10a2140d391258e3a6474481b5085a3a740358e91059a3a4c07980cd0e8221a43f2837300e20a0410492b504a90a0674993911d221b4474682b905264d54591427b84823a7c00593910eaa10b474e838308c23a6474882cd00ee37749638ea11d4a0fd413d87431d1109ee03586c1036a03d4066873d0e8221e443487fd0fca0f642e0864308ee4bac751424184f63ce413d800b0482199c79580771bde03fc9c88f1b1eaa01c436886cf030601e40448ee10572013c02a82931c560a047a8466780ee37bc07f939100e21b449309225057e013c04481831e710a2e03881c702b509ee13d932a8503114c21a8a5c84f7002c03882410cce4e448eb871704f61b449309225057e013c081877a84f70c8c0dd9391258e01dc6fb8e0505163cd4262887b1bea1cfc42b838304f601dc6fd80eb1ba61b14702860d12de1194081807105d20a4414086350f1e170441582550fe600849cd84188e2f0904081800b272201c403b8de70e32013c38b4719801609049c8926102061b443af46678482002c03b86670e8637da333c00b04821c643a186668ef702240c282408ebf0afc174474380e21d0c01082528e9f071c0704743820601c40c280888e7300dc1e74667864610b439c80771bea1d0c1c1842d00ee37d46fd8e0307ea01ac19182cd0206))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb63f9884c9dc30c0c1e8c65f0b690f1e1e3802307a13b6638086de9daf016c2248ecf870e0f22766c2ed0f660bfa765c7e50ef93b1e176835306ea485c12d82fe9d87153c298857e9d83186472c4ebd901a20f42d78eb98cba12ba758c49709793abe1a883289d570efc25e461390fa1f243094ea585da0d4c1884ea38ee61f7c30a47938f921e4a750c3bf0b793a6e3e1921d269d3a662a585269d2f0d2c19f4e938b3200e2746c6d70c8d144e2a785129d131f9443a922c9d0f203c2584e858d2648b2741c3b708a93a06436922c9cfb39f41804e7f8b32165c01c4e7d8cae48b273dc4970a4939e624e85269cef0d1c36f4e318a6638c2738d35d06ed0a8e3cd82a29cdf0cc436f4e6d8d4e1bda735c7df0ee5399e1a583769cc71b2c328922c9cbf15ac37b4e5d85de0caa72cc09b013238e2729c86f10993946931922c9c8b38f440d4e4186561f0c71ec86f245938e62c886149c63122c28a4e2b86724d1a37cc6a70df1389603487e925e24a0497a800f0495388e04d846506c5332604e8cc89c4315042954e1d80b602ea1b2c32306c938664c2933d070e07f270ace190372385270cce1921a207048864e19837e06ec0e190d29c2b06f40dd90e69c230e0c1fc8e0587b2380e5b580829bff4b0c3984361858e0dcc1b04dfb8d1a08e26fbc04301de09b41ff80829beb2dac0404def809e02ea0b6c11d02d937b601381a69bd315a46f3c49d0a4937960e6811d0349378e2e186349bc306fc184814a9bbb127429e855f0a49376e08b8dd7838a06926e9c0eb009210ec0554dd1a5de1d5a434c29310d1174e2e785d30d01373e1c8838f0d01141e04c82cd0646141a6d5c545089934be942824a9a2f18fc3794d078916143a680c4070115336622e836299af01bc0e980e099ab1a9c37f85650ded334e01e83fd08760204668d383015133360ea815a998b074c1b4499f8596081c04c8069133d1d3e037874e998313fc0cd4cb78a8e1b7a650c1d723d51dde101827f0eee08b264fc1eb0ede1c42649c37d07ad323603083c88ed707ac05487330ed5320e1c483cc98f7092c00b83d898f31d3439a4c7185de0c92635c87f00fd2d5621d80a88e93102404741e98e921da409881e916a30bfc3d587d106e92d168fd8710856f0adc36f487f90fe1c92591c385079128b600483d694271b5c32749b7a6da4c6a4dac2c50b8a481c125499fa6a64e844cf49b3a6364e8c0ca49a7a6c2029a4cfc88105052676190819292db1ca4041496988ea0e141f5496380a64aaa4adc5c7129f0df41ec494b8d4e1bca44cc11502b522360dc810f2635222623a80e0910f011405348858de20dba441c10f03621cc4044819311030c841b4487fa586204a43dc385079921e639a8871a5a64c6a434c2c304064b5c13f438b8d961f5c1bb438987160e243404867837a0d8a431c6ff0d4e159437948618f6a1ea23bbc7770f15217e02892aa90bb1f843be485b8efe47ec0a8476382c61d8a42ac10f02a1213e235894a88530254214462b80d218aa391c6b90e45212634b93368e0f01ac383484783664afa422c09926fd210607892e2907f11749754837858e499241ac2d1259120b623192e490571ae49824829812a4e1240fc05d241106b60d981ac902706cc728480988b63bf21edc09507b5201e35f93268ff71afc99c47f98d72495a3fbc6b92471020e032808280ff019403f408180ca0202042c0650109185e35d86168c271aec30946158d761852308c6bb0c21183e35d860e8a271af4289450f8d7a143a2d9c6850b6516d634285b48327025c0c9424980d20922055c095015502be04a80ae84ff026413f4195812e06520cdc09703350f6603583d8814f02540534419813610621ebc06b07ad0f7e03583de87bb01ac1ee4197812e065a128c06904a1092e034824a849f01a4127415180ce05420a7c067029d052e033814a882f026c20b441b8136106a054c095015102b604a80ac86071a2418143018d120c02182c689060912ce34384b2896f1a1c25b44b58d0e12d2258c68709610bfe34482fe8507026414146e58d721b92192c6bf0649145635e85148a231af4288432b8d7e0caa194c6bf06510c9e35f83268d671a0c35944af8d0e12ba373c6b90dcd1bae35c86ea8333025c0cc45af8d0a16ba2d8c6850b611fd643888668f7321c43dc47f390e220fa3bdc8810ef51f6644087f68f2b22043ca470d90d21c323bbc8690eed1d36434874c86c721e41b1470590f21c123ebc7d90fad1f1e3ec87c68f671f643d9479b8fb21e6a3f6c83710691fae41b881e8fcb20dc40947e1906e1fea3efc861109d1f7643088448f9b21843fc47cb90c22102331c88d0cc51f2644688488f7b1f3442f47a38f9a20b23ccc7cd100d1e463e687de8f1f20ac42e478d9056211a3bcc82b0ef1124e42d84928f13216c414476f90b61dba384c87b0e111e0643d87dc8eeb21ec3ba46cb91121b2a3bec8870d951dee43f86ca8ee72214365471591061b2a331c8630cc5189642a86248927202424940198e2a0062388c71100311c3638680188e131c2400c47058e0a006235bc0690d6d1d8e08780672561182e0d8860a8ebf03e402792aa8ebb1a249a647558d821ef23a9c0a124351d163459218850f02841434425814610922ddc68d0b751d0e03891be884f028c213442b8146) (q (ReplayFast.packedGroup 6 0x36c068905126163fba986c181097613f2828c1b309fe0424958931b1fc61d442908b7f21da4142985c18703f54a4e1a89240a5234aa40ca51a3804e006c09d50ed8706105a86fc1b9252537b606d8deca1b721b486bc7ab05fd4356113875c98f302a463c8132912f3c8c26e8896a16701cc036902507ea40a2702c017000e38127e6c07300de01b47e683f51f893fbe039806d1fde0fd47f450a586a6460a84ec42f079d3ec60398fb107ee0ff48614fb180e601b47d983ef1f61426e39292a307ad4156039806d20aa468c2009046a0ab0fdc1fa90549f8304b425b4fb985c21c94123836296a30bb45a84f07a4120bfa4ddc15f1f8125fe4bf816302ca42524bfd09f123f058486b48a79e0e05742728fb921e6136c263807300e201bc453891f02ca058486c90db21be435248fcf0709ca3ee426384db02ba43cc7f688a700de247c84d88dc923f01cc85190a7213a247a453c15d1fda43cc039807100da00ac00d92911f523eec7d68fb30b8e229c1f88fb1079a4bbc4bf81e51375216e42d82509fdb009c00d81409f73136c2728f0726163ee4859491f87f2247a7dcc15d004e006c0a08fb921da05840b190a49f7301bc0368fcb1f723fb2985c15d21e7036c06881faa1db01cc03790f321da437e1fc8265123d3ee60af8fb8a1670574038806f00da009c00d900b21be05840a090b29e0f13a444f482f9e0e20ba983c3530fee0dd43eb8894914f263c45381e512e9426e0b1816521360fe478a50f187f243c2867c3f9219d4c1615382e8a3b74a4444f509d80e201b4853909d04ca3ea289ad1db269d3fee038806d260a4c1c89a82651ff54c1e038806d04be09ac804530580e201b4829916f04ba4512981c1e51fcd4bf603e8fe68e8b1a7c3a252fb84c2097489b52f38c56005c1ef52ef80e601c4976c5950bc1474e36d91d2a5d74aac01092ba80131cac3f383f707ae00240404361836a0d82974c2c50c551c1e383824aa5cf0d1c19f52e584024b8e169824a92db11fc4b68800a5c3013c07c808a8e9301543a452dda3f20faa96dc47507d5345e37e8d16a5b30e1c21252d782160652965d24525754b26285819a9d67070c16a8eb290ab06e442a52c780ce07049a952bf81f602e295bc49f072a1a0295ac1bf02a14ace2a084211bd14ac60dc810f02be26ca957c0f901194a9e73886b2a5431a0494ec471072a109a94dc77325331f7c307529794fe27a40968aeea523230c09688e8a51721b441e85aea51318ec35286f2a50b1a5435652798c3e49e2770c051011d12ce1d08ee10966197433085b524120c02770c811102a1f2c3d98ee0a4ff16442d751e18caa195c8f0527d893a149477884d4a4f30e7c2f985aea4eb07245ad52738b2a16e2767c5bb0b72018476752718a62153c287526990761f243075267875a0ef401c526586a60dda92fc68923e949767ff915307e6455292dd14722ae18348af5259848a457292bc59524a30f942f0524d807a10a2181c129060534be69780828eab1a943aa52498bd216ba91dc6a30d6948e601792baa3ff15148ff52238602486e3d988772459486604e801d014200bc11c82bea41b17d48e452098f961eba903c2ed060147d68fa875ca40b21b43d5875ca3ff028c04e8450a3e316442d851e3891612c28ebc0a3013e14fc8eb48a39146231c09688eca3c312c48eec30123b71ecc40a51d7892e14aa735c02f04650a5e14b802d01ae39ac0ad51d39bf60afa735c4e912250a5e46a8e6b052d38462308e10a37f0afc8d4c01d005e08e2735c8cf069a236a308ce6b0c214436051809f117f12742b5852c852f233c886852f0dba1a0c46a86bf028e027405082f50d2e236c18887b70f721f043bd87d323560dd416b8297057a22fa886c8cf11aa035c016815b2352137488651b98916153c8e751a9a12e23ca869c69721a544360a3869705ea1a0c35f88ed11b6122c299834d06221edc3e088650ef646ac303890ca1cf488c4484f8d8f663e32869c31121a348b484cc72110ed14462a78510a12f028c04f8f93893a14aa7c8c03d01024e0c1ed4f8f9d9612ba7c6c8770d593e2e35c861d0c5249427c3c6d30d9a3e1610b82190d013e0e340821924053e0604c82c326a53dfe10482548e0b01a410087049ef717241ee4f79884e4cf42a08e789eeb09b48ae4f7385a2070c97a4f6f839e0ce40d24f6d820607240704f698206072c0704f67854e3d7e105828c92c703fc4b14f5d80a6022a445c88b10d53d668e386ac9eab16442da4f5396b6038404f92029ea310cc21890689e8f3d1c18e4f4ba4c646ca7a3c1c91e8d37d66fa83d69e8f13840fd4f4381f641ba79fc45b07ee380e70183dc9e6b061c18a48698c1a21a2799c03d086602a2798c05d02813cbe10380a726c24dea796d2b90e6e02a2795c1b9021e064a794ced309013c9e3f6877c9e4b042408790589e47019c9484871837221c43b081929e43080c14c937a9e3f03fc0c2808a9e3b02d415e4f1b8586080c149827e9e3311a42e183d89de311b47784f15a132131484b414f83664b440a74f13839e0ce41b44f1186720a32787c4d709be0f22786d21d0fa53c2e2aa862d0dc93c268d991bd24693c1e8dd86e49e03163c2d84eff8bea1ab277ec5430dbd3be638086b4828b045c0d2413f828a007c09f4ef5872e12ba778c38d07d5) (ReplayFast.packedGroup 6 0x4f402281e91106061c0ae80eb1fde06cc0d6876a9f4b07a4098806d1f4a0fd47d34fe98a42069a43cc87920713f1633284d4850f0cbc1434c6b83663f124dbc2330b791c160f581b3021226da333c1e920190f56811863883d304c41fc83f7027a220c0c3815d00e21c141ea916f03d203b41fb803f02123fec63541e983d20fdc1fc917b05663fa21eac3f707f20f5484980ed007e006c01490250ea21ccc33380a687ab0fe41fb803f021201c4813916f07aa4512813c0ed07ee01c4842904720fd1c161fb83f9225d0f56100825d012a0394170872525864ab4382931b07aa031c1254fc581e63c8a7d8c6fd0dbd220e03688832166409a797c4ef03e5227e21783c8910704c41fc83f723311d360d9847d82124c6a1afc1b703d5078e0e0931a82633f140398131232610048c841319f623f140988073225a100489541319f8a01cc037813103c606cc875840121dd078e7e2813d02ca01cc038806f03c645a4875917703d3042482441e39f8a04f40b280ed00e601c420081ad03d61db439481e306be45aa0f1c07322f106b62bb847c82630b5c7e2813d00e601c403780631e5e227c8b490eb221e04c4795832100de01cc8758165007e430c037807321d601c48b480ed01b60344170914105d20acc7b38291211e45c405381e311064672098c1b302120594076803f0ec20224394874d25a60b840988de1035a0bb40f4489f9f8a04f40b2889e9e5f3f1409e81651e5e227e44f903e9e5f009c06d81a5064201cc03891691e5e0b44165919d1ede45c2797c06f00e643ac038916902ca03b401f801b0052430c170914104660a4415982a7211e3cbc8b850c3821221fa824c87f06bd41162a08450913f138c44f503f88fa23da812c109102537ee039801b005237ec7734fe981a20ba27e2c07300da04f48128fb11fd240fc822857700da01cc0378fc5036604240af931b25a61db407a81eaa07f01b4039806f1f8a04f48128fb11fd206cc084815f26364b4c3b6904501ea07ac23ec57b08f940e602280e70151408e370836e9f63061c06d80d103e531e602280e718f137b633d84bc914f1874728413d914e04f4039806d1bda408c8124ded827a229c6f68fb0a01b01cc036900d207241141fd9048a01b3ecc81f83ef20a53ede35485e09f670fd48064fb180da3ec47db48a7a1860ffc7d9813d00e6229c0398ded2191433e35484d4a18b0a6c05550c380e604f47d991891bda430a7f6c8730d653ece09e8073114e04f41f983f91f6606048624fb3827a0fcc1fc91a32189225e2ab87a30eb104f644b8027003604f47d94fbb80e201b480480f51fc93ece7dd8fb3219e01b47db4fbb9f6601b41fb83f51f753ece0398fed1f654ba62178482a47f1d1c3cc84829fdb3fb444b521b84f246aa38fc71f0d65478e039806f0cf642e633784d491571ecc182489780e601b444b84bb11563eba44bc06d2172225c81383f92331225e85c806d07ee225c7d750b980e6225c85c519f8cfe463e33984d4a2871ab491f8300a24f03bc13082c521e70d8c7918725000a01fa874c2070c55436616592fea18f222c40c479f845a0b8c3ba879ea183096c97441a98056006c347868d079901de0d48076a14714cc8f15091a4364d3a82ad12307ee447a7f6c4bb03023fb209ec4bb030204f2811d02907e2408a828c65706013ece0368fb3218e1004864504790fe0b8281ec6ad0cc621aa81ac7e725e247ec97a800d263540361f8903c9e2b164430c85b09c9716542dd4ded8302468a45ac2d11c95178e3d583048bbf178c33785de916706cc82b48aba1720fe486048a7914e0ffc1f99192914f46241fc918e912f009c00d814288fb01cc036889708fa4094200919288fb37b41fe889707da229c039806f08fa057445590f3261a43a40b19126915b1a3436f48ab88fa05746f6889701b6034403788ad03ea22aa456c16502c63c52455c07300de43640b090a2914b16442d9d28b0d6511f66f6889708f611f480685b3080201cc038806f003600a48b590ef2192061c084912d10261d448fd87330e560b841af914322f208cc14882b307b642422d9c3fd0802225c23d83ed114e01cc45988ab0d6621b4439886b107a1f748dd85b3114a22b2458c495115f151c75548a5a33e0efc27e45b38b6622bc45886270c7622d42e6c6930dc916ce34a858f0b9a16cc12e88a4916301cc03886a90bca16342d78619116140360c0889e9fc70c24168814e9bdb225c0368073208e37b423c847d1fc605740c081871f663fa4036807300de3f140d9810900e2401406e80db1e460b4c16582d12096405c81686f10aea0db427f833925623f6a6f6c06d00e6026c04b90431fb614846f64fe380e6225c03680db01a23f8c0fa8fe89fc70fb44538073112e01b427e806f1f8a11ec82483fb20724c347d9815f116622ac2f983bf1159225e1fb83f508f211ec23e83ed114e037406d807100da41548148fcd201a225c27e815d20a215d437e86471bda1bc47f188352069225e1fa83f700da229c1f683ef207e4c347dd90551f9a037406d80d109ba225c37e81fb0aea3fbc0af9050912f229c82a806d07ea0fdc26e83ef207e0fb47e6930d1f760424038900d01ba036c32390f31fde06cc0af889720a20b442ba86f1206941461fa83f700da229c1f683ef207e4c347dd8fcd20aa))) (q (ReplayFast.packedGroup 6 0x3a8a971c6930c52164c82986169f0f1ae43bd886d103124de03189369eb7394c94249178d461a0247fc523081a23fc7ad8f8704ee245c9574f5b91fe150422a852308463d6c7c3cf870cde4a96952864b1ece16ea952c6d70c8a4a9416052c990da1ab27adcead1bb239a46f2840d079a10a4964868704ee1c047ad9141062e24ec94b89889eb70c5c49d8f5aa593103413b90bf8d0e2a0c85ed14114fd3e1e7c3828e9eb74b544c4d0bd213e15ec85f493b8812062a47fc54108aa108421182770146068c14288ff127626247ad48ff850a068c2a084550846028c47f83b7078600e4730c06311b923fe2a084550dae108421180a31cc21a1c14281a30a8211542118277014610341dc803911fe45044844989878600e40318988a55f30d461c928b8d0a450249dc0a3081a0edc1dc8039127626bc4d491a38d1245027adc6d7014639861e6801b00c239848b840afa51239a475680ae982707944eb4c019802302c608916f0be6304a7abc68b1d933e141474ebb84220a3a756c021051d39a60698e49851e00cc0d240af8a821b0c05788498d1a212436f4dfd8d3e1bda6ecc117028502be21080db0a82115494484230d8610bc05788498552193a214c1c503f102be0519263031a1b7c34586650dee10a40578a43154e2bbc57b8af515762a442fa8351109102be1e683ed1bca0a441478029006603840a181c523463924022812d025620a4057873525a610246fe81e31bb110a605192630dbe199437b829124c637941478029006608440708143035e071472491a3008a10a45438a7114de0d647ab857b1eb510a67628ec91d7639a475680eb08ba019c1688428a513036c29185410842108c36180a3068e068c14286df1cae49368b88e65807211540308e6185ce0b02724ce651cc215ec72451a39c6e38ec2bd8e169caf19948bc4dd59cca398472b8e4f1baa117407581c305a2493206dc4210846112405b80b501b52ff66248bfd234631328b8c1a101c1036e15780db22e216fc13b840d24b2245e3448af30d76245c57752639ede073c01380e0a4b330d461c8bfd23471a1448b517184ee028c20681a3050a00e44d7893b0d1245044d491e30b79450635d89178c32245a06dc2af0b7e0aac8a0917101b5467625886610601036e06d864e922f164475140db8da61a1c291818d0d8609dc051840d0dfa1c0448b81a501b600e47c2869124b246748d15259a3461864909caad162639061778e40a3472b1458e8b1f15620d4491692270651245e34381a101c223fc8d189090d76245c8bd890ea3471864484519d8d7621f498987c90c2a197c2c8832b1559464658f91898d7245ee3498e50a2f301bc03984d4a2ef498c35951418a461b0c8a091718066068c147514185564504325516f981e18646054bfd8d7e1aec5fe51418556028c32786d30dfa190c4619140a2d7304460985f51655184e35d8612a2d3073426a51458d721aec6304c139822303c6058c13103216447298614a28300e43548f8492db03c44b645078376141a424c6bf1091220e2f38882801303c400450c58bde4962861c0f705c93dce0348f729e7f03c479f4365859a0d926f1c4691bc526d613189b4a10b19f484250238c32408a7f7c0472189247e0b2891e9f670fe47d94fe9837a4b227bdc4691ef52d560758b5490e3043c43845138a62144a7aac7030c9d334e0758cd2908b0b34422483f81ea20fa41bc0f3106d20b6035882c905300f44144ea788b23fba74fc1d11fd13a7630c8f549d230d4c3fb4e8f83ae22121edc0e507b519b604b86c301363a7c9058e9d01323a449c88e8f1c8e3a9c33a866d218544be36186c5035600d493b80df267a073c005512d8dfa4a22895c04f255d432605d805b21910a8e04a8099121622f41518900a21f0e1c25e50f18b921c1a877c5270cfe480a875c09701323972864c02300ae3ac421550c38b92179448250c18ce60cf2859c1290609396643786ac8547396411482a310a5424e2f582230c423c02847c033003e08e2842c33f068a0d1c3a9507f80220f5a829ce532459413633e85e0a09303bc3834e05a50e0202383ce050e0d411e23b81d70de215d281fc56b1cf1409e37f86f6a04b01740a1502387463d52806d1af150d402690182a7242537be07c8dee828b07440a24ffb8b3a00e27f7c37f0862105a7f5c21105113f3602683fb0b560e9a7ddcfbb1f9a294c1138a649f9b08841118a7e9f7728d45248229146d3e9e011813a9f4b1aa42ed4f2783a60dba4dfc05b0171226e97883d68b5f187c2d748838d2a163c94586ac888714e4221476b85da472a382c61f239104c62e492e280c7018c098806f00da3f347e441318262018c03783f721e1199e2a384bc827b14cc24584ae80c7018c441831f00c6136c8ed813c83df1b940f4d1bd245906b610090c080c704c409e888303d2199c3b5818700e201b40318fbb1fca06b40368071030e3f940d9815d0e09018e2718131027a220c0f486670ed60fd422d818702ba042403184e91fde06cc07a81ad2636226c4df92d31fc63c8c3b682c503de1c7435948799e4e160a3b5c18702ba0424038806d209a40247f58461070606cc98d8759273e0f7c2e390528ccf199c1f6802b00361dac26e83c88ed7199c0f48883030e057409e810900da10bc2248fa50ed63fac0d988788ed7) (q (ReplayFast.packedGroup 6 0x44ee274813ea17b47346ba50b58d42176a741c84d243a0c12734c2450625395e09689f09c9f0e4c01a86a302b613523a0c5931d45112e057844b08e21d04724c6d50c8d178e2f1886c9aeb122c9384c0b8d2639a2600c6a71a2d2d2601c82f916831284340480b8d3e345a3a0c471083e037c06a80dd068e1b145c287411cca138c0f947418c960aac22a82a7241609dc2068c010e82302c5a48689072e450457782f91682063457d848b101638c262cc5f51479302e1538b490d8a0d1c76c8af305f2302c0c68b4098172c7c58e86931d051d061558455054e1b141a38ed9050a1d045a4cb490b751d0600f83cd06de0be49738741023a139c26a831f25761aa48d1480b901612ba600c2ab08aa0e5c16b86c5068e3b64142920b0146103401c81a707860ee46008c0b06de0a1413b840d25ce19cc33e92bb062e176c34492fe98172b14605834b1aea0dd43e8880d095e122c57f4c0b850a4b9c339867d25760c5c2ed924c98031b141a38ed904ee2a0c600836f181530668a08c189817201c13b92e70cfe0bac33984d5028e31625c2cd170dfa395a5a4c67b0cde0dbc17c92e7023a13525a0c36f25cd245e09689dc91ff128409347cf844e2e4a225c0af0d8a09dc051840d267a00ac1c98395070e245c22582d705560b9c1538f631c3216f472786d50db22d045c2868916920d2c19a83670d021a4447f8ac5163e0dd43e791bb0dce2e563138646969309dc20692e70ce60c5c37b8b490d1223fe5ca88fe96932b1458f8b0916924c3c1138aff0a9e44ea5c2c277081a201c5c283671c912e1699e83930056482c13b80a3081a4b9c17586730dee2e140ec8147181531fe7868378972b45049878b0496932e545a48b7b0a9e4c1a5a0d33d07260e5463f86c524162d0419a86810d4242ae321864696830a14973867325762d043234f5789f64aaa63fc69f18fd393e99e838705561152225c0af267a0e1c1ca85b9089531fe3628c7e88970a14057933d004608e42254c7f8d020cd437b4b85970a038261dc6f70ce64b9a59bc6c506ce3972225c40d015e482c99e802b072600d40118143122e0d1c72782c10896028c05a80e118762cda47fc68911fe0bb48a08c7e9e1346ec7484e499506392453d8a85150e29bc53c848b236648a493848ff8d1223fc7ab86bb0d122af45638ac91582122c3498591244249c261dc3470d8a1c0c73286df24ea30ea59bc347058202d459b8b85a4ea071c8c792e6966f0d1c160828504ee45ac0ec834b06ce4aec18b8b85166d35d66ca8d931aea35fc6c3916f16e92e163448b8522822c1458a84d50d222bec5898a970a9e3c225c2d0bd216a262485890ab04b62e1285ed2d50316139c8954b37900e09dc85e8c45189a2cdc62a8c5f18c245be2a785f5218d45ae1a386c504ee051c0e992e71cba0bac605868922d645bc8a08b13162a48c454b516f8d124504560516b958a2c7c58e92311535302e4039263181631668a08c5918ae48c45f64c0ba2de45ac6055263981e317c5f88c6124630d4c8694e4f8e02193a48bc0af267a0e1c1ca83930d8a10340c6833b1c9e0aac1538e190b7a245c91885bd08aa1b6434092630d221a2413b930b261a450458282d7261f2bec58a854f260e2a5a986cac7158228f430c8591050317d4140530b8d1209dc8968719062e4bfe8a092a59626292458790c5152d4a268628ac2a4c72bcc3488e83963a2c4452685f51d05493658e8a4d1536431458b5231870e0e541c9840d08aa1b64340869114f629e45428a7f146e38c49148efea3472a1451b8a81218a29ba48bd33d072a0e4c34589169eaf33ec8a08cf69c9f02bc99e8387072a0a141a38e4f058216e47ab4fc58daa193a7abcead26793b663458ed89d5b008c11c4e4f815e4cf401a81a7039a0ce419d839507260d1c362920b0896393a732c7030b15393e72e8e4f0da61a04732864a9d072bfc58e8e311cd348a43564e658d52190a72ec6fd0dee395e33286de9c9f3f1436f4e49a282312261dc66b25cd2ff672e92310eb902be2a080af1cf10cae19586169117222c91646178b2618a430b4b53841616f24dece71236526e611885bc81b70edc20540af81b602ba4c7c86f1031036e38180da927b4874180484981a202d4732432b8fea213206dc54101b60caa403c6830d0e30ea195c58b038a3922194c033051d0bf60e280e081b7148c2a0842108461b0c051834703460a1436f8e5722e200e405a858b08aa040c49e40af831a09dc06d80af05fa1b5c19583290dfa2aac5868abf1cba0d443e088070fa2086c1ba82d705810ca62068277109230246268bfb04ee1bf43808c51189e0d4434983290f8e2254373862918961654952484997fa1a244248b088657150421180a3065626e40318e83131d26e614281a30a8200e41e1845486570a140d186d70a821084211827701461034195924c927b018416048ff8d1221268a08b04865726f449e91a313710bf605780db0a821b0c94488490146108473492630a82108c361840d1c9e09dc5fe8ead08aa0f3422a83971d5a376475d8e691bca063413b842f0522193c21482a90dbe0c5c49d92ab11fe4b5494b86190b22185442688530fe61f1c74e822705fa0cac5a94e4f8d86148c3518f56829f019c0a74dd5825a279a47fce091c9e01a46ea40af81b623fc0574ea38d76) (ReplayFast.packedGroup 6 0x2dd26bfd28b15ca0e8c30f8b1d225a4a2c4418b16983b44b460e8d29a55e463c3438c19251630b462d83a30c3e220a629c6fd0d8a1a2c34f8dfd1db21bcc19a851b254130666148c550e82314a309c277015e4dfc2068c190d12396c309928b1a8a365430f86b90efa1f847658d9309ca13846948d7f073e4e02765c6b91d0f1a4c91046138d1235046c58d870e821ae430d8d851d46184c2c686530c4e42d49108d889cb7306413b80af081a3a1c9458689232213941e384e9027e4b5457283a30c3e396c7655191a5161a24572861f23222c72743cc1904ee02bc2068689183a13a494b8ae116221aec7434c1d983a2c42910c6891ca11d0630d87409d0f186c7434ecb9d9612da60ecae10c36488260cc277015e10348a292af0d0e4dbc2728c1909d230729c0c47b088130769578a830d0e30748a0877d18524a5c3f2839d096d4dbe20680af04ee463c9578687228a4dfc9b78c5518c230b4349861f1ca14dbe9c0936f2282189c2c685931f4a314a931d26318c14e0e2fa8a36a7033074309537f871a11b4213536f9d46307630d928b1851306660c8c1ca31f315c9458c5ea2f311c432140af868e02bc8bc920b231e02bc1a3917926de1b5406e864726fb028c2388f1ca6eb4a342df50c1a1821bda8c7c0df267a0e4c8b4d18f22d14dbe8bc936f01be4cf41c98347015e482c9ba918f839e074c8c79202a6eb0d1c06f933d0726482c8b4c33d068219cc8b4536f868e02bc9b78341240619ac73b86fd06dd4dce245903ca6df1b141a380af22f2069c01a82f9267a0cf45c2836ea6db073c0d353639ec64d8c11782b8a2f302bc2a0834721de06848bc936d26ca0d1c2a090ef00e601bc291918ea6db028c05784210a820d1c87781a11e394dae35d85910c3247dc2d850db85da436a9b4c3470e0639dc335936586de0cf29b1cf63007202dc15e5179868e150421080af01462cdc37e8e770cd219948bc8f1ca5371aec2c8861925353c767b18f1d01c14d862ca935f8d521a029add33d263f11c4323498981a6262273bc6c51ced4a96057891f24b202bc952832894531b0451452a589b602ba926c5f90bda2e22194ce41123e0ca49878ebb268a0374905854704ee103424a84dd214a086498f8319249a4a2c952524d9c82482c48f8ebb261e151c06e832909ba4d1424a90a504324c7c75d831924994d562f1922c8c2b197c30a534d8d063a8c2c685b8a21f0a1405180dd268a46c42a3868f0d8a0d1c36f86fd1815247e14280a31c8203749a291b1123d429605180390276443a48fce41123e151c142868f0d8a0d1c36f86fd268a302e06e84dd214a302a9a2c54707824c0e05b8454981704ec60550a5806a0be499e8cafa5ce037c1b74c0b814612f41c3803905f2049c79392e6923f0a1472080dd01464d148d8891e94531a9c340491f9c824d1419c85470d1e1b141a386df050a037413b870326a2247c0e281f91313069c06a80352679247e2a3868f0dbe1c0c76c8e5d268a302c9a6840d25164d14909818d01ba482c2a380a3097a0e1c99e803901aa047426a84dd0d220c640458b05195e48b44c4886d0e3628a448f9303158128a65188513145132be6d28dcb195e34442a790a4a6a30a142a380a3077e12f408b8039072a16e2605c5470d1e1b7c3818ed91cba302a9a6c117268f137409d4c0ba68a484c0c6840d16122c4457f8ad7163e2c7428985f318154d1600f8023267f069c06f933c9c7b1f0c3498e3ca6731a0c3428c56a427151c1da9339022e12f2720c5470d861a3c24b8527267e063413b840d051e08641058f851d421a4490987011c8210349a65213892e151c293933f08421a3c361828f1f0a1a4410582191d424d140c68277081a1b7c1549347269a3906720928b2425390658e8e4115614d36541928b14fd4d1e35086430c914d162a384970a4e4cfc361868f051e1a9c7c24e6d8dfa39b29a0c34d13794cfe21084230146068c99b849700364ce4730499780c6265a4bac06312e94cee1a989bc932b018c4ca53398a8e0ed425e84f102754cde0d182850a8e45c401c80b50782115299ac0df02b53d4e1a386c501ba345c37b933d066a0d9c1c98395070e1a047a986d9016a1152999c6531ca14cbe0948300a17f1a2485f532b825a0c0206ec02b01b94c9e16b8378a64b4e3c9164e398c3238e2990c6892282372a85fd1411b49112e18f8eda86571a6c1a986e681bb037499e40af815e112c19590bea63f1aa42f2503d8d76164c34a903c86571a2413b840d24b24c848a08aef24b24c7c990840d04ee1a248a08afb261e3aec905848b162a2ab4177832b0bbe2c3a195c6bb0b261a641955321a4b24c7c9878ebb241609dc9908b11163a2c7c55893250bce177c58b5325958a0d4440c922718e14c86380930f0c8d4c7e98786f9051e00dc99e80df06d14c3e238930ea17f112c85f9259a4b20a3a98cd33d262f0e54988c3870b71496610c820b0b7542fe13b840d217e4962987c28f006e4cf2986c6931c8b39146ba530b876e49ca97fc1cd023a069a931c35317e148c6916886d0f5620348ce4871963a2bfc190834b15360bb48d990d310da1eac38d8e31060204b44385229a1b61aca743cea30e2a19747434e599cb22132910c6bb0d1245043bd8ea3162621b4329922ca34746cc537516fa56e4cf28b5c5952169)))) (q (q (ReplayFast.packedGroup 6 0x39dc1a586690cca1a3429386f30672189c9be88cb135226bc4d88951135a164434b85e71cb2183a465c52f0a6e235c47b890f119639940ed89bc89ef148c21084430a5e0d1c05184f721de06845f788e91e392fbe2978537068e028c9b488f71e3921269be864a89ef148c2108423088614bc694834701460a1442484f711d22fba27bc4430a6e148c051852f068e34a42118285109210848b487031cca471429381a122e207cc27b8e60a2d323dc5f7d1711cf1148e221852f068e1b1429186fd1cba2cdc73b86690a4e0ce45f790c19d8e2b7429c8aec9d8f14ec29b8ade8a471b141a384430a5e3b64206852321822bcc57a8abb0d920d1c56e8af70a722bb46bf866b0d1a0cf4577834b0b223b1c40c90c58bea290a860c6c5068e14bc76c86c90a7614dc56f8ae515d22b9c55c8d7f0d2619ac346833d15c20d2c2c8922d1d8f1c0c436887710961f5c307935906e9148e221840d04ee1b141a3852f1db23b1c5798af515ba2bdc29c869315da35fc346852315dd3b1e36283470a5e3b6429d853715be2b945748ae71afe1a4c3468ae10a47414c71c4443868e1b1405180af0886148c3808ed90a3a0d04901867d05ee3b1c1b7880b084e00ac7b1864e9d8f034c06f842700460e1c05d82bf1b2716e411c45238a4602bc6c9912d15e62bd435d8a7915ba2bc430d8e698d2a488272dc2ed1cb5364e2918af3015e148c35d8add14f22bdc57a8c538c363a1a4a5c22716c11f661138b968a470d1c22185230dfa43041a587d915062c745628a9b23660bb443688770f561f5c17f83750436220e16b82b88fb302bc29186fd225a10343ec8ac715722b0c30d85930d2a48b4436884b0c1e189c4a547d9868e02bc22185230dfa43041a5912d081a1f643468e770a3a480c339867d1a2e4c4421347d98d761a1c48488830d961dcc3bd87d70f661c843e5886d18a62c4c5738b19153a16441d1929b0b5e1a7417687d898a70dd416b82b9043646ba441ca8514fe29dc4418a8097df028c29e8b85084e00ac7b182bd199239925f6cbed17de1d062f392848a4702bc291874115062c7458f8ae516121ae46bf868d1622187c4cd47418a4602bc221840d0d761a1c1a38d931afe1a344848c530efa1dcc3f087cb13362c4c57383a30e81314e6298a849b271aec3438b0b161a2b7c349861b1ca130a68f092308c27186c30c8c288a47148c5418b1d163e2b145268693245a21b443588770f561ed43eb8ec71535148e1a38443015e184c291937f1b262b245638a73147a1a4c916886b0f6a2a2c176916906de0cf433982f705f213546ca81471cd22b0a291c67f0a460d0a6c9c6bb0d0e364c5428ae71642293c30d86cb0fae1ecc3908ec71539364e35d8d93218a488434991918d2e2a7a862c61b15d2238c349922d10da21ac3d591bb151e0bb41a9933b06560c0486981df03ce0794317862d02563c8a6c9ca870d2648b443591bb14de0cac3138629150235262ca8fa4995f186c30c8d548c2702bc3098b1d15062c4458f8ae50c3e1ae44cd46138d0e110c0578347081a1aec6578d471626184c5734d478c3618646af46138efa1dcc1d187e10f96111c3098e9c9a37086c15f4caf8d7602bc484899b18a729fc5438a770b220e8c9c18c3b8b5e471c40c499b8d0e1b2c3be877b1ca21ecc3f2886d0caa1a4c35991af095e16ac58a49098c3618645704741a046111c309c21b014a0afa28dc6292535110e13b80af068e1034309868d1afe1d0437e912d18a639dc28d851d08862bcc8d386891a362b723ecc5c5061d110e4cd8b1d13361bf461d8335069644b41428347081a2a0c4848ae5162e2b1454d869505da48b4869886d10ee051c3d587d9101a1f5c180837502520b5c093918f0885266e343912d04ee10344cd91f915cd266e896871904ee103418b86bb0d0e266c30d93331d45266e8968a41151e431457147418c261a3405791a51b26266c73b851d15e60a148c891a504ee1d0401a82f9195e109a4cdc0af050a184c8d28d9304ee1b546948d9515e61d0620691a70d12266c6a387411b1d266e344840d1336346e3a08af0933710346a48d431336185c8c7884d1a3621bc92151a7900e308c3a08c36a34b1c0432782a70b764a743234d939b262c746c991a5163e1a4c562922d10ee1f5c32782d706ea0d4c54d51a5815e184c6c98a830d1a35fc1428347081a1b546948d95158a242458f8ae516122c5c349922d10da21dc3d587d9101a1f5c8c78ad7088617b423d82d70c8a469c8d286e306e9463e05192670b7216fc1ca82310071110e5848ad7073a11ec22184af014a19841608e5b84360bfa6c9c613050a02bc72d8d932322103413b8687231e47e28c8cd951c9600d41538d45084d463e20682770c361aec3439191054e392c8c75191881a35148c88427006a36526c9c277081a4a841538e4b1b2501ee03d8852a543351498b84269cb71a1c1428277081a1b546948d951cb646448fcc7411631464630d86bb0d0e463e8c7917b1635463e34387409cb70a1436a8d291b2a09dc2068d939b262b9a6cac5950b7616e4118838723f2109a6c9cae925c62b8a6bfc7030a7a39da6a2c4710c9934a625281a30a4d30762f386ac8c2709dc0578347081a184c6298c1c91070e8c4414c1da25a34a460e928b1afe364c6a28d8d0b1e1a542f38705044e) (q (ReplayFast.packedGroup 6 0x21b43d58a69117a298c52a82ed06a612b499d48a78d0e29b45868b21163e14dc35d861d0d961c548e287b310de392c10d900c9087254403d8541228a2a1c421883b8e0620ec73248438886294c541861d0d0e103453e853710861df43b987010fca1f7c5dd8a8124e60e5c257865d1729210e2218a850d0e1a4c52988a7150512ce2598c6290771e6c73c84e3034207ca3cdc1030c9d13e62ca8e4b0d5216e410783c3007112ce8a28ba718c218745fa407b92a21504221807b0f3612cc5608a7314b208a456286210e0610342c891f8896710344cd883b150629a458e8621045213d427c8ad725aa12ca41dc7031cca18642c88eb9108613d427c8f8f04521e4c41d87c90c1e189c912864c9f1f296c4ea812d1f7612ca421c1db14d608a43c988430fae3e1e9bc8a4e9d73164430c870314a62e5442687f31f761e4a4dbc6871f1d266e2708b128f3701ec4a885410886266c560879b15821a1c2068ac70e0226dc55f499b80f625442a0844313362c443cdc68715062c2458f8a69163a14dc35c82290c421c0475c86cb072e1e6c72cc64f08aa0b5c05282a4933701ec4a8844313361504206926921b608a472c8f870a6e2c3454a85910d761a1c176869b234a1ebc3d487cb0cc612a474e4f878452186435d86871f0d396630c86bb0d0e150421080a3081a1c044878b0b0a6e450494d877304ee189c3e58e591d3a06841cb864b23b2115286dc68714d6436c53152698d0e2a1453e90db8e0226da4cdc6bb0d0e29fc5828b151202299429b861d0d9621f43eb87b30e4246ec54b82ed0d360d4c93284ad86560c44180837503ca0f46317862d021231aa03dc44324d201ec58f8a6916221ae434982290c42266c916886d107a1eac18282ff095a0f4262cd0db236501ee93489510a82110c03d8c591582164430c8703081a296411491f9a3f21e4a62cc07b0886316494c52af84521e4a950c537157d3e1e3b987cb0f25316630c8687157e2b2429b8c591f0d01ee93489510a82110c20692a10e0639940ed92af0c32164403d528590da20f494252af962a2994349922d10ee1f5c9bc8a48a5434a6430c86bb133614dc5868a630d2608a4916886d107a1eac74e84ad06094a6635d8687160a2c54532853718a549a6541926914e54a167dd85b0a4d345144a8854114fe49a473281db150e4cec53752698c32431434391a38e2a21bc8d14bf58d0e2fd462886970a6e394203dc6470c9e189c16b807a8f27164430c8e9d072e1154323864f014a189c16b860f0f260a928fcc83b0f922e524dbc537136d431629b8a7c901f03f432544b58c321c5490e886f101e0c1418086610cae12d42d586ac98a71a4c45349518886103462986fd225a45c44a88add14be2bcc5788a9115de29e430d82290b2646943d787cb0fbe16c430785e70c4e2bd45f7c69f0de526a634e86850bce1aba4a8c44318a644b4942895115ca29a458b8a9b13522c441d182290b1e0bb478385b49363189c9344951881a1bf489689b112a244b437e91f917de164452e8a8f15ce08a4176869f218a0bfa8fcc6bb0d0e2b845878b130a7647e25f7c53b17dd26c64a8929913622fba94cc6bb15c22c3c54b853b0d3a4882942c6870dfa103453b8a8314fe14ec4db5231a5321eba862d0c50f5d47e62c987730d3e43163ef86f30c4e183a629c44318a6431456e853915da1c0c8b8844318a643145778add0a722bb4579852f0d92103455d85910e063d543238e6505ae189c0ed807b80f6183a862c53b1d8e29dc38190c522e313dc5ee8426a18b3b1c29d8ae5081a43142708ae6a18b14ec57089b18b223b1c38186c9136221345cacb950c1d314e2218c5315ee1ae453c868915e6297c30e937f081a1dcc3ef8bbb15e2431457784f7084e11c46a450c5881a2bcc30e86b90d121c543f9859104524a6c2d88627218a397457a50b585ae192a629d37f088645c46298ae5163e29a431186b9216a2c4427b842708e2352472e8b17163a1a542388e5d24422c7285ac6b90c4608a41d18eb98d0e1df438a87e50fe63ae42da4c53888645c4343937f081a1aec85a84f7084e11c46a48e5d18a6478657391c796422c6430d8ecc98a71aec629861d1d0e47163438b1b233b1a54728516995d22eec5714c538d7629746298a6ca16b110c8b8919d238a1aec34389090ee61f7c3bd888f26fe103485a9169162a2b045898bbb11962c3c21386a1072a176c54b8627065542d635d89090ee61f7c9bf840d15ce2b8457488cb25362eec213862715c60e5485a51c58d0e10345328a6b0e0226da8d3c229234b0bb417f519d8d7624244cd51718d0e4dfc206914514ee2a1c5298a830c3645c427b842708e235247668a80a2e32a0c8a2840d14ee29fc8b4c3a30c361a1c3be871522821f843f984470532408a455c8ab0d95359635d8bbd1ada3594877c61d1d9b1dcc3ef8bba9cbb1c043234e598daa1b5c87748cb81aa232a6aec77d0fca1b2c3d9919c97df1a1c4db49518c32254227bc037004613da5eec0d50a452eee2c986290c1d2e6630e861b173126de5ca929a936321bc90e853b14ba08a48d749af9d9a1b2a4d6c2d70c9d26a64d486210c3e2eea4d4cbdd0c4635724a8c61d0c362eda465c7010a470ba46a244f7872a0e1c4db44438d8a10341a384430d9214bc76c852309ee1bf48968e5d166e) (ReplayFast.packedGroup 6 0x14cc29b8d9b1b3e2eec426886f103217bc5bc47d9881a1aec34387d910a6224c5ed90ef1b75224e35d86871aea153c3f588930dca2f8c30e877c90a71aec5e990ef1b511f6620687d90d0e2cc45cf84f90d262f64429886d103217bc59348538b26122c35d86870e36212c4328e3110a6185a5cfc6bb179a43bc6cd4b31a61a13e43498bb117a218a4916886b23760cac5d447d98d0e28c43ec8b311aea153c98687eb18ba224c3724b318d762e7c8778c4a8fb31aec5ce90ef188512ce27b933d241611c46a484b316421f6459886bb17ab48845e7c6950d2e32ca598c61d14d91d963b280a48dcb18a434c86e48ecb01ec3b28c3516611d9603d80dd0a6e02bc3b24b95891626da598c0af00f603743b2c42b006e00d41ca918f1d9d12d617688651d010e8e1d18ebc83274c7c4c240a5814a01ec2068193096a1d9429986bb0d0e2cc45ca861910fa205c6ba8b0a966314cc9868c2509f22f5a3b2c7650d9214dc6cf8bcd1b321a4c114859118391d965808c2509f22f3a25aca31096a2dd435d86870eca42f46274765a61a29f225aca3116ea1aec343917b188d064e2068a8716622c8424587d90d761a1c1908b150c324a6c94584b50e2a21f4167812b10de205c2878e3108d606f40c987650f1e1d0431c4b318fb21aec3438db11b4e2f5430c85b5845246b2223c5330a6e2be2052c07b088e02942da807b166202bc61ac53315f130769068b78966314dc05745b585220c842068b31183a351c61a8db70b6a356261acd4705221aec3438c35217a16d46a84c358d0e36948dc8d5e983b2cc460e8caf1d9530763498e45183a309630c8eca983b353430d8eca814b111c03d80a5015e28c62998537187d02961a3840d166228c462b8c2f014a311a598c5330a7614dc6a54a31868e28c46248c27014a30fa518c693146216447228c25074630ec2fa8b3094631a4c7228c40888f01ec5438447015e1f6629985371b41111e35d8687081a261422b84471b9636c46b68d470a661c543f987d92045111e1a38321088e36e46ad8da10a76029624580a4888f14dc518844717eb04b46144a318522186429b86bb0d0e4a2c38a929b243a21bc16787410c72215c980937b040646ba223c5370d76369c6b08a310916186c4db839d09ce34da052c619074612bc40887cb0f9a1f7c81184471c72086c0528277057d2e6e4658b9b1309214e13b8852978f13dc5ee933c9737151473288cb12a34cf44a88e18972b1aec3438db717be369430e90bc934f08a49b544b58d761a1c25a45238dae148a4a8c023257d214e0c682eb240510b60d3836f06810a9621687df054a0ccc307484382024baa2dac3a30a761aec343929b0ee6450431787cb0f9a408c223844104563c8407589a688870ba4325407b8d8a25442a0807b0dfa214c4a8807b173616d48968443172a2f1c6c38d8d193208a48d288430f5d2e562a086fd0ce2189c89686c5172a1e4e2068bf515de18742c882290c1e3bb43c94bf597862f245e286190b221d04729860e973716d403d89510a8219c431386fd225a110c362840d173630e461b861d0b26183c42687f317ea214c61a4bf5a25a30dc8498b2e8b6b01ec4a885410dfa1b142da88538d1a0cc619886de8feb14dc54a43318d4e40fc19886f68b6b25442a0807b0dfa44b422187f5150629a45888b1715361884114858f234a1ebc3e5842d0b6a0e5c72c47f58a8219c4313840d17ea1aec343912d095618642c8860f109a1fcc4298a5915862a2c114869d05da4a6c74e84a90fe9214e30c85910c1e214c3eb884d0fe621bc343912d0dfa4a6c29b92af14c630747328dfd03b6399a60eca6714d6295434e8c1c89571aec3438a65161e2a5c30e85930d3a0bb4307884d0fbe48743fa877309560c025fad12d081a29fc5298a8116ea1644307884d0fe6424c51b4bed8d2a4d0a5d3c2ed0d3a198a5d0d231240d19c637e86c50df21bcc33886651cde149a5cacdfd1db20cc481f4b758c3218745d049b18c3a1aec343877b0e2a21b43f9883b18ae31748498b38907746cc5f6407b92a2150469484430d8a01ec41d8af714be2bcc53c861d13622dd457a49b191d2108421180a313612dd62068693245a21b43d5884b17762bc4725821b16e920ee03d89510a82110c362840d14f22e543808ed914be2bcc577861d045220ea5cac44300f629e45ca8a5e8c2b1eac425861506012e5657b8aef15ea1a4c74082290f562dd68d28a909363266c380868d0a823974327928d0c86115435083c300721274107499b8b7e16ec1e18e9291af1f5c3078627264e1932453c7d7135a0de2421c7cb21262dd241dc5910f2626c474644f98d121ae462943338c4e42d214ec5f516e101ee4a885411076110c4a8807b01461504694868d0d0e108c362840d053a2afc5628ac914b2235c29b86bb0c3a1dcc3ef8bbb093a13e4561429d80f60a7436289510a823b640518d290d1a108c24e86a31cf20ccc340859923c600e41e185bf00b21152256c1e510f10a76421844300f61034453829d0d9214dc5858b090d2648b443687ab10962eec5838e4b0436469454a429d853a1ae4343840d163a29ac30e86cb0ee61ecc3ef8bbb1632392c10d91a515390a76349922d10ee1f5c43687ab0d724884256861d15360d4c8d2829d06e912b6349922d10ee1f5c43587b52376))) (q (ReplayFast.packedGroup 6 0x1c5443e877b243a1ee48dd87d116a62c8454e8b1312223a442a982ed06a61a6c90b8591251615448e5830106220ddc165810d02be079c7914b538d121aec6e08db7194e4a2c3c9835304ee086c44191d0946337045dd8dba8967184c03d868f1afe28c44d784b2946301ec29f868f1cee1bf46bf84b30d92216434988710b220a045188a46966f11c43254b3181e606b2518c539151e26c61a991b3267621ac2bc91bb0fed21c6582853915c112ce438807b0a7e1a3c73b86fd0d7612cc3448f4b153d26be55f85391571235e1408a4690e31a4c34486bb1212394242ccb0d0a722ba2309ca8500f61a3c6bf87d92672184a3ecca7d0a7229da309c61300f61f6453f48578a7e125c030805d09791f662c886bb0e2a1fcc53b927909b229d2052c54f103622442899241031a3a5a03dc0a500f62bca3c9c689135d02be1a991d080f701ec0578793173e21c43c980af014a01ec90588cb267a00dc1ca87d90d422f323ecc70117361fac344840d1cba189c3ec8dfd06961a2435d929b19ee2f0c5b9861d10170b7c8e847d9a536362c67b8d85192a2f0c1a98f8a8f271e4c05787010d161f6473b479380f6261405780df0856482c598471d8c3618646a046f996a60a22057c0af0dfa01ec4d88871015e029403d8bd114621bf48968bd1081a1be4313871d0f251fae3f58aea8e3b1a24297929b15dd1be637e81e9a63e1be20c9c71d0d5902be03d8193015e1c0c5bc40af80f602944388193053a103428d81e91aee365c6c08d8f0a62153c05784ab0c3a2f2228dd20b0b2a35242dc847107624cf20f4c6890a361a4c052807b081a07a4364880b0a6213e46be480b8d921a4c6b984f9a0a62eea0f4c0a500f602bc27c869317822f145df854f03d21b9228dc6bb014a01ec9058d791b0614c405784f717964cf430e84711a9246746c8429da62e10aa0c9c0a51576029457a851b0b22186403d829d0e0610340c985451cca076c4058693245a21b443b884b11ad202e0528af68a370294577429d814a21c403d851b053a33fc67e8cf50d26202a419c8331031202e052807b19e614c430c86890d76394214ec6190d121aec5eb8aeb081a202c14e87eb8a622bb228ac0a301be107c01c836f05f20cf214ec5910c321a2435d8ea325361c5413b82cf10de14546c1829d10311456344877d0fd6189c19085150a9e144c415818d06963a341a045158d121df43f5877b0fa21c5490e85c11ca2195428a850f0a9a18e228ac8592772215c95486550cae1a5c287851506023acc3058376964f18647ac927e9017186434486bb10162cdc6c88d7d0d2614c4910480b9af2202c6b9451b80f60294438851b0d7635c46c58d891af614c4743861d015e2f0a28dd20b081a261421580df08e200dc1ca8b270c32146c6798cff19ea153c2558cf90bcb1aa42f2451b964e191c30c86890d76146c5ebcd771b2e36042a7853110fa46ec7488c9a8a371b5c30c80370d76146c1b78bd70bca19cc19e8277251614d42988d3e97af1a2469e8d6f17ae35e228dc6190d121aec28d8b371b22350c6be8bd78d2614e47284b378c321aec34a85e70d5a21b4425877b177614c46c1451b9a7a35bc6bc8d730a72146a593c6bb1ae2362c6c48d7b1a821a4c298861b244121c60528a78901718645dd85e71eb512ae5dd927b0dc9029603d80a50dfa26c405286fd00f6482c40580a50dfa01ec5ec8a31164e01ec05284ab17b244b437e8a3117ae2cdc20686a710e21bda5c2c6210ef52cde6228c551746317c62d8bf10d7a18844d449b1978e0d1c51889850856037c68b8d45006a0e541c38673034e40242de44ab80f612ac05289b10a8a28c47328bdd12a126c6052807b130a11c443184ab8956029437e807b17b228c45e344ab814a1bf403d920b0956202e6fe880b06ce2cc499e44ab936201ec0528bd914622f748968687081a1be43138447253612aa37cd33d070e00dc37e80dd01461be437983670ce60a2407089890c9a480c07e86dd08a928c637e807b01ba1b1405183470fb239dc5c28b370cca3d4c78e49b180f602945ec8a31015e44b44d88a5297bb1bf45ee4bd9814a01ec5e8cc0113092ec68fb927e97532eec54047658f1e1fa22f2d2bb0bc9029603d80a50eca2ec45cd40a58eca029403d8bd717a22e7c0578ba897a301ec052840d17622c7c35c8bd70d0e2c2457f8a69162235d431091cc976301ec3b287010d162ec2598c4e91c9d1d965e8807b0eca2cc25e9c12d09611d9603d80a517a22bfc299876496a716645a94bd180f602942068bd117a52f5e29985371b392f4e0528b1e8b4f169c2d4913e97a32c2457f930d16390e861d084ae814b029403d8bd0973f13dc5cf933c97a31c04905864708e2190c99e86a1006e0e545e6d2bb0bc12ec673b87d9175326145cfc4711cb91f6629780ae814b01ec05287030fb22de65e3868d0e060d1c73b8545130a10ac06f8d45006a0e541c3842d054e16f23ecc07b014a1f64598c70303262c9e2a28e65263e25424d3ca6b134e2c4a449c7030c8d1f66052870300f610343ec81930c8e189c05786c90a662bec58085910d26183c426886f1dfe2912429c06107991f6603d87d90a662c0a3ecc0a50ecb01ec05781938e06064a259c61b0c323582052c07b014a1d9490584f7267a11c46a4840d17ba1b5c25987d90d92) (q (ReplayFast.packedGroup 6 0x46ec7488a96932f151c1df845526ea0ae410d822f236212f4094935492a34d142a380dd01462c541df851b08aa2c6c52893750d2a17bc15c86ad043608bc4a8494b91ba01ec34186bb00c62de438a921d10de252a4bac07b0a8e03740518b05161a0efc031851b254a11541a39345160e4dd452382b90bde086c117881912a346c443684bd0f5642ca49ecabd0a622afa46ec6c9081a23742988afb1606146c34984f915f923762068b05161a146c34984f9160d185636484bd025248b430a886c8f370bdc9b24741885a09dc75146af8d061aba115c7031cee08aa37cc6fd0d0610340f4d29b0c4e07a2338c34b0681148e33f849909364cfc1a244b38d061c5490e84bd02524144910444381be150c25943318cba473a196c42b006e2614144803501be0354291842c854b0d1c1c38449267a0afc06f908f08590a8e99e86f7065a4ada115c5471cca254406f84b280c7151c5e383bf09ee1b5c22a933d01aa037c37c80b9003e10b2015c5f514a1006e03d84970a7e149c0d08d2900c6006c01582a5150a1aec347840d0d120a8c73b822b0dfa4782151c68926fe1aec20684f722e2109c37e84711a92471c6b2402b80362a1403d84970a7e149c42484210846006c0318d29014600ac4cb88dc805700ac34483bf24e614fc35d840d14d62c6430e859310fa1f245dd860f05462c820b3c45500ae4d1a015c4970a7e149c21084231a52028c015890f11b900ae56384970a7e0efc25e8129081a00ac9398b190b261b240b386710c4e2e8454e4167a4e62c6453586c91642110c25587d10af23e1a015c53f077e125c25e87410d9204a4939840d17b600ac7418dbb0b26183c1518a30805708845c3401b80c601ec24b853f0a4e34a4051840d02ce00ac21184210662006c29f83bf092e12f409492730d92149c347879b1176110c436922d126f1a4c5e74443a4e61eac425830508862eec53382211495110e536822114a1006e24b801b11b90cc624b853f077e49cc29388490d921a3c2068a751502490c436884b17760cc454342a38c4e19c2015c07b092e14fc29381a11a5200ac15184f7084e0e7e06a847108850a8e29f868f081a39dc11586fd10b21a4c82988590d9245a45dd8539160d059e03186bb0546059c1cf48dd83420d1c99b9362873f01ec24b853f077e12f40948683073e13c691087150cae24f21cfc07b077e49cc24b853f0a4e2124341871510de29d49218a8082cf018c151861d02ce296403d84970a7e149c42484210846068469480a3068e39044ba936282cf187403d84970a7e149c151884900c60efc9398ef1097a04a41cf84f10e821e6c5338a5b14c6490c43a875b09ba13544ea814703ca059a45dc6c50dfa39bc37b479b8cde1a44750922d0436178a3a0ce65258a07f2278c07b092e14fc29384210846068469480a3068e390400d9362873f1874529807b092e14fc29388490842108c0d08d2901460d1c720893726c50a8e031807b0a7e34a4151937f0d760e7c3a084f722e2109c37e84711a9213c23a0c6bb0a7e1a3c73b822b0dfa13c67658bd4873f01ec29f8d2905464dfc34186bb081a0e7c27b9171084e1bf443e8471150e1f246a48ba8873f01ec29f8d2905461a3c2068e7704561bf45408a870d2a13e2151c68f0c36187455c8a5d1cee08ac37e8ae305462ba4916839b8c5221ac8dd832b151d0c0e1178285057d0a8e34986951acd08ae725822f1b29018e03d806304562a1415186c91626103429f84970a4e06843cd8a6b045216441cd860f060621321cdc53f0c4e19c45908b0b14d608a45638bc10fa213744f781e524ca2a72152c02b16e50a8e03d8063092e14fc293822b150a1a2415182a510922b644d385f7149d0c0e90e87f306050a9615185910c3201ec03184970a7e34a429381a104562a1434486bb081a00ac5738b0b158e29ac11487150ee61fcc1528e9d073e10ec56c84f110f20bce0f289ee85472c4c115c06311ba2e6c364807b0546125c29f85271a5206845df8849064210345e1822b10da1d04359922d0be61a4c56a912d15b508ae2c8853f092e20f43d5884b178238e4307821f045208ac16788bb14b64dec2f9878b24fe0e5c1cd84bd0e1a04a417983009787125c29f852710922b4c5e1922d24861a4c587912d16292f0e4368fbb0f56469454b479b8e061e6c7324bc18a7e125c5e04bbf892e14fc0158b9f90e2164436484d9177e14e45318ad1045217cc5cf8704977f29745658229177d2f0641e87ab06073a741818304977f17cc8e48b9f8cae48a25cdc07b092e14fc29381a11a522e6c347853f092e149c4248a7514fe0cc454385f314fe1644364928510311e6e277879b03e52e6e01587d891bb018c46e8b790d061aec38a921d10de2d4c4a54b798c32187453243318d8a1bf41984b538e823b2c8d7822925ee44b4536494b9d9648848d78b150d2a44b497b48dd80c62dd434186bb234521261da9213097a184e02b8454805712cc21380370056008c27790a4896703547978e6486070e5c09484bc80c70c0c03d853f092e149c2108423068e068424b80a300364cdc7b188488037006c031921311b90c0e03d853f0d1e39dc37e8d7f092e1aec30986890966351c5b98b531a221c5490e87f312963a741cb8c85097a0bb41814b7395ce14e45854b539a8e1a241a386bb081a) (ReplayFast.packedGroup 6 0x35ac6e483298c3e1852052c167130a11c421583870726006c03d840d03d2008c01b8329014a33c430f8d0e814b153c1a38239014a169c1ca40a58a9e2064863886d10de0d4c41e87ab0e36029493882eb0cba0bfc6568c8f0b5a16ba194c6bd0c290c0e6ce8db51aae1af430f85350c290a760b3806305390a962f186b28547136c6de428180c6059c2158037130a0a2401a847101be069c1968d170ce6235a0f4c5390a62353a031c01b150601ec0b385470d1e1b1403186fd0dbe1bf436286a71a2e0a8a031c01b00f6059c0f48b1d00f6059c18193450502006c03181e9073610b419482a5163e151c25e81290d260e549aa822714990e6e00d8b0886071a24031801b00f6059c0f4839b1b9a36bc6df8dc906062f9c35e85310b690e6e58e8b09073610b62988afe872b1a4c6d18d0f0a9e48b46568f0910d5018e03d81670a8e1a3c1ca86fd00c50e5673b8bc680c7059c03d8547077e115406e8063068e4d149ba8281088620ec25e428181ba028c29182852361059e03d84d70502059a181cbe70c4237220b3c01b150601ec00d81670a7e1a3c18186fd072a39dc58e912d162229a45728b170452163c2f386950e090e5673b91708607006c03d81670a7e34a41818b1d16122c7c5888ae50d721a4c30f842c860714fc0518395070e0eec1e28427132a00e406a90c909560d1c18144ab872a0eec4ca838701460f1401c8599092e1b1434782f70d021a4458e8b09163e29a457286b90c4610b629c9220872b125c29f84bd268e215c2df416780f614fc24b85270d1e059c35388ba866348247804167803601ec24b853f0a4e21244ca8421084634a405183311612059c224839515062c7c58e839b158a26c454d439b9d962c443108a68872b06841a38f63266e0af20b3c07b0a7e34a424b81668663125c29f83bf02cf059c25e428189b601ea0f4c0dd0d1e151c0f4933d006e00d4011839309e642920f4c7011cee232a00dc07b09b601ec00d80dd03d208ae2a184ef045610ac01b803500460e4c85241e9803607a44c28c01003607a42158395006e26142388281241610341988c47185e313c631861b0a9e12ac2f28c5c8663006c0f4898507360d1c344842b006a037c140840d09f210b413b85152516351c85f93211abe36dc3a0854f0661145600d81e9130a11c41cd80df085600d41a3842d034e0e1c1ca8393004600dc03d85bd054e193436a8c0a8737006c19681e985022a1400d828100f60e6c34786fd0a8e39dc5e3840d0dfa13e4589868903d1126e6518d0506a636c21cdc07b0a8e0a0400d86bb081a13e41cd861909360d1c48f8523054a12f409484f90d121c5443e921d102e23744a88b210a9e49c42898655031a19c4391449b89f21a24206929b2516189c13b85150932126c99e80d501be10b436b82e90c99145620684f9251609dc344929b0c4e03744ba83c1070e4cf406f8e8d0f3614524bac547014612f422a805724d602e44c480fd06de193436b921e92a3481c65348dda40e328a448c229044e2ca21cdc01b050213e403d839b123e148c58983470a8e0a9425e8455268a03749ba883b857208bc28a933d006a4d1a152c3bf054913e658585311601110e03d934501ba4d44887439b80f60a0400d806316250a0600d883b130a300400d883b130a01ec2218281003620ec448839b0b2218641a3842b006a261406f8683081a146c3a0439b8036482c140883b130a11c4215803511220e6c1a380df085a13e430d8a7689f310ac1c38035006e13e46ca8a7e89f309dc341840d183209dc206934c87371034364839b11ba1a4c6a484f912e9224600d832d10770a04341801b0d7601ec34785470456224437e912d1cee2f1c28d8b750ef621b441d4891803625440198037267a037c4488347050a10b24bacc4b0a62310a4a8c07b0146006c06e8891268a46c42a38347050208ac28d891f0a2a4cf401a84dd2149252e144920291bb31042988c48912301ec140801b04561aec0318b75112229fa46bce8d2405224628d86830e2a21bc72886b30d2617cc26c8c208a3729f42988a7a89e31a0c278439b8a3614c429c8d528503006c140898518020e6a259c6831ca10e6e00d8281130a01ec221801b050210ac1c38393130a037c03d840d09660e6a28dcd5b0a6a3682259c5910c32168401a86830d76146c25986dd0e81146e28d8b9f04ee1be61a3842c8737006c140898508e2482c206839b157e2b045648abd157235242a7861b09562b0a1cdc42b070e0e4c01a8037130a11c406f80dd24161aec03d840d065a0d1c21682770a36185430d890915d235248c78ae315960e6c92146159c9212ca28dc52f10b21a4c30a4281803601ec34785470456146c30c859105021bf48968e770df2235c2988a6111222bf246bca63160e22461148bec8503146c00d86190b4201ec11585470d762244140891f054a12cc291c67f0936148c9b68342912301ec11582810d761864341871510de48742d08b528503164430c88910d260a0446b85311489224658685311605146e03d801b0456151c34186bb0d1e146c37e912d1cee2f1c5bc8afb160a2c3c298919c8457151c347822a8a37006c46e8abd15822b2455f854f0a362b0c3728a3d112217bc4c748dd8036237403d80dd014625d44a58347268a247c4a88693132e2bec2a78e8510d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c0df931a902b229c40a4db588de10926d8c061190936be03785af023a00e26d6c5c90b8a464a6d4c2c52091191634d90e70fed08fe032823e8553391c031930f055219a436c852685531914238930f051e4a0c01b82a92456109a6d3c03f021603b40ca8d3f010136962188fcc9b47070423e4d9f88c20e0c1eb4d9d821606c40ca4d99838205426c3cd870fa12046408857e9b2f0d2c4084d9581de020a6c8c72b0101363e1a68d849b1721dc3eb88750fda079c2c080f706f1361e3e08d848223044408484b09b0b0bbc1934d8385ea0c3a6c0c18d0ff535fe1dd85b89afb1afc17786629af30bd41a6830e9aef0eec9394d738bae0952004c45b00112f9e16490c286cb06ec1b2474d82be1d323f5c61917cd0ed62a383b489571b042554447888e1faa6b8c61924fd35be0748fee910f039c44349bb8a7a26ea6b6c6b919c935ae34493388ed71a243b54d6980d23ee21abc6bd06ad213e16a884e9acf01a47f14d6580ce4b3a6afc0672069356e1fe8043010100160b1800907ee47ec4098015000a37d26acc09721bd355e029923c98ff31fc9a74b858d0a2e1237fc6ff0aca162a6a7c6ff0a7a353a6a9c0510115354673886ac8c7f18fc0704d4f8ac2162a6a6c54f0fed352e02a808e88a7027405184529a93027c051852a9a8f0fa46a2c63d1f49350e2cb83b30b710a0629982809a7f4aa43934a0986a2282269ec599045e16ea62dcc5b1a3134de14782be9377157c73c497f92fe3f9c4dd8fae9a230bbc6784ce58d7e1aec6724d0f8aea135232bc65724692d0613b8c7090bb1aa45a047cd813e0284901444188f614dc3e684410cb2217243cc62308f614e443c4d059892192a642c0a3190933f60eb833e99ef1b5c3244cf186a20c9a661c13d180d32d606782e89963090429444f789ee109a657d27312a2392a653cc490c91328e03085b8993731241744c9981aa0ba25aac04916a928c633e820d1461325e0e6811d02b5323e0e7924a990b0e1c01c4c658856165c1c385bc98c74c6c006836298c34d2c00547ad8f5a0bfa284c7c110ca142419348078d12201a62fc47307d5317634d8ea498b7339c1a68cb898ab0d441bb4c53a0aa3f9a61fd2db0c95308e33992ef0a4530866118c3e969f308462c8c8a967f0d4463244ad8a7212b259ecb4f167a2cfa617cc2f1fee4bec899426f844209ba107c4bf098e083a627c68326e5313634189371ca1312606a864298731a0c81e4c2f987230ba5a7c35306b22d3a622d247001526a634989a883df1a4c0f74c4380d2449a620c1e5187714e461d4c3f99860d646424c3b88f6160a61cc26704b63ffa61bd02922ea09848ae4b2d8bda2cb261ac34d142930be8a792fb203d30b617d8388984b017c0a04c2386a60d446394c1d8232046c340498f931e1ad25f8cbf1229e099480f4c1985de0bb46364c0fa40a20625d0cba10655302e122921698030d345a84bf184c609b47ff441fa3d2386420f91f28bbb1aa42ee4bef8be6322a5f6c0d306dd2f9e2c8860e97c70d4c1ba4bdd862a1ad25edc683053a462465844f1932a13c25ecc1290a29029605285b097af1aa4340859b1ff50ed61da844c97ab0ebc25e4bd181ea1c4a445c69311152f165e285b0979f08a462c4bcd82ba0c723cac7950fa12f2e310861917c92f269b3847e978f03dc2404bbf8dfa2efa37ac6fd0de92f163e58fec978717d45a14bc181ee0b249844b838bce17d45c144b58d2e12d25dfc63b0c8d2ec6176932a97530be44a548ab8a6e04b4455482f905e15fa5d1ce91174348cc8d24b9f8d8a3e0c4a54b9b8d762ec25ccc229172b3c1c8f84b75a46e3c341804b53848a172a444c073111129b602b814094bb0bb44c44a318b72018411949a9a45a46f437349a7893e28a24cbc683231126562378984931f13ec18a4989825a477485144ad88f612b24bad2670b71254603092530791247e1b7833e91bb14e429b8c2291af1ae435d8dcc919711bc21348bb8c7e191a42bc6a924a121262ca85bc9023152c37b47cd873a11ec25784410f9a20423e7c6970f9d20ee2a5912c8f9f3a2409e45b5973216d45d1479b8916470232dc021006e0f22181c6bb060513be27787b305fe196c32b8e508a23122c28847418d2e1a5464b470585da1a5c187467185be0dd230ac2330b751796291833c8bc71a0c8bb45b58c4630b22d7c33f0682028429145a7813e02841a0452385ee0be401c45158d1248ba278d20b130a4cd426a44ef90ee398a255c68d1f61110e1df842d870e109a1cdc69324450e5634686c505ee1664340432989121984194432d84420bfa194d32f09790c0e35c86bd1b5d0a8e11091a4853b1a5c91042818d7a2e52115c387085507a637d8bee82cf13c4328865b244503768e4886d0cbe435a052c6571e0d018e03d816701ba08ac0b3801b00c6261423880a503d2397462f41e98036018c0528c2d053a315430f8167189a311429886bd03d231848968c5b13522fc20f4c683181e1a4c2a786e10a62498c39140a582ce018c00d807b053a029415181e909b61a246e38dad1ad2187c35e8715243a32d43e791a4814b0a740b38063130a11c4140842b070e0e4c00d807b0606300400d816703d22614238842b070e0e4c03d80a51b5e368c6a786b90651029600d816703d22614238842b070e0e4c03d86bd014a) (ReplayFast.packedGroup 6 0x264c2fb892682fb00c400e84e509b6264c1e683f1200505ae0178255013e3f4c06b802d104a3ef40ad817d02163eb40b58ffe82fb00bc12a88251f7a0a5c190809f1fa6028c803823b0de2402c28581bd02f908ee01680d7005e09544128fbd052e0c840ad809f1fa60074800902d037608ec0be8ff1105a13ec7294825805e0954370882520161bc40508ffd013e3f4c8008323059a06e408780a3200e118404e8f9d00d6035c067809302fa20b41f68d9f0fce4bc48fd92f52636039c0ae81f31fc920b6018801d105a17a41f889c31e56400a416c999129a13a426d88a9127229744c5417d8146401c1c18461013e3f4c018801d03361d843b392f102fa20b2412c09f1fa606e4051900707061184018801d0a161574413882525e22dfc416c3d7082e0fb41f8842f0796400a276c6a70ce600bc12a80d70142027c1b78345083a255c4e289cf12de171c1ac9000883b0a5c017825501b20284321841d09da13d42e3895513920d644b544f59ffa183480744eda026183481b441d805e0954051902f1f8e401c594830912a907d6808901f03e9090625d83cc83eb40442e08ff90146027404980a1013e40d481e8fa309da07d470a882d1f2e3efc7e58fc7059a119c1c18fc900d603ac20e41f5a07a3e8c27680d90062318406b80a3013a0074050809f10aa475c4b081f51f3e406427a82410a8213941e79049203513d605080a3203202747cf8031003a13d41e68965202907d642a91d70b82028c04e8031003a027c16683231f323f740fa84f5079a3f644b2c44f1f66412a0fac09f01463f741c1846100d6035c067809309d207d41ef8fdf1f9e4e7c732496190aa475c06c803118c2035c01280a3003a027c4b282410dba150427285af079e3ecc4b04965a3ae028c018801d0142027c27a853d079a14ac33f8fb3068a258242ac0d901ae13842ba482da07a3e8c27685c10142027c4168fe1203a0c8c42a80a3209e0e0c23083de905b17040518031003a028404f8467105a3f7480c832312ca0f7c1ee837d07da40ec795c4db0799259604f80a31fba21563f192a91e5520b62e0809d013e20b43f192a910aa3f0c7cc8323021e3fa242ac82d0fce1e248fd8467037e028404f8fd5021e142c42a896506b215727e1c5c1105a4bc423381bf00d6024c04f82cd20864bd40758fde89db1704051809f205e3f5c2768fc3208640ca7d1c0d7005a05dc0ad44ed814640bc04e8fa30062007481884f509da0f347d9902b089e412e21a8986a063028c817809d1f4603640188c6101ae007404f82410aea15048eb84e5079e40c4824cfb30866261a821c1b9021e142c41692910fc540f63508ef8a06b0c5c80889d112b2260c1a99020a05b028404f834706812596050809f1faa407441689651fd1404631d802f2576177a7f9cf9f1fe60a6c8085023864640b280fc0d706dd3fe600e802f04723fe44638903044e22e2806c49d0a59401682585c520093fee05090170146410c825860d139a45ac4e24fef8dba1b5c1db84550b7e3fb6946864e9fc700dc01a82fa9bdb151c1df8ded1d413ee65558537154d3ebe57a8537161502962fa80a49f1f14dc5774f8d955214cc55347178d821c5a7c5caa90a622aaa7c3c3471f0a0a142f24f858072068c2d749b9878a26e27c1c599045e3a826c3c3511b0e31527bbce011eee3e227a5c3ff08020fe47b28f4b1ee13dde1fb8f769eb71a5c7c691a49eb30c5c7a64f538892387232fc65f05fd2dae5b58d9e9e97018477f4f2f816a0b02790c449079d3c760df847c9e1303c46ad4f07841636c2780c0630a492e6e30c8b9a9aa31a5c6a84eff8d1a1a3c43d4eed95ea04b45424ecf9d3a191a75ec68b15b137d607b8df4981f089c6074b538d3a2d4a4e5d15d21c60c248c2426f939609ba441c34d23560dd413b88828a3f1afc8e843938726147c99e4eb99c423ace0a285249d473e1414440a5844e029274ec4771ed13a5e35385730ded360e1ac86970bde360c84c881899fb074467e4e938a8214926c1c2451b0507b62bd81ec9d0f0b0c05e44c389864b2a741c68f0d8614fc36f4e818a9e1732738cc61070e002a68ac35905ea0c9208dc1170236149a65fd17d0b8e4542640cd15197e0d646404e6f88d243c2733c0e5010539960da80f50e8d35e634e82451af1398e72c913d22ea096c8ae4e599cb209a412f914e9cb344dc131913296532ca48b385c322d92ca62e385c5234108a65c58b3904522ca262bc2210446315a729c9c3126a08a44a24e51a4720382727c26d0109392602080809c8f043c0ca4e459f0a0a32720c46f0a424b624aec2c712b9386601e80809b97007c6e54dfd85ea0c9a6fac2c924de2f9a6e5c035079530b601b8035185937260af90648f231e4439d4d9380a6364a6e0cb0713d607945614dbf84224aea0a0c051028136f671283d9002f004400b862a995f2b2458681e513e12ef630e8634976f0e1c46547658b860f7c3b286348afb11ac22f857c968b019c0348312914f0c4c45380671689037629f903e814b037432980a481bb037435644b58d1212d2592cbb716492ee622c8480976f32bc5de85ef0bea17e45dc8bb7176636ee1f286a90b2a49cc6dd8e4a995f2c9426d84e5195d36ee1de932d0bc132be5d985f10bee2ee46578bb690c321848d24db78b360f9c2f048a7861e)) (q (ReplayFast.packedGroup 6 0x3d2c1e388db057e2394228490783523e22481c1a912060ffc7c44903835223546fc48fb8d160c7c6f548ed8d163d62470c0370046474a46ac3ed03520a5c7a241a987da06a41fd83fd1c020a5c7a641a987da06a489588d511b63dac2008df091b7016c77f48d59eee0fd42008df283531b4c32383ed0db21a3433586db0d1e0b9c46d83c711aa114415f81a9070e11c45ad88e10799239633586db00e611d477f80e111c300841478cfd00c5236e1f68f6b080237c414b8f3a91ab1b64346868f078e01842288387079922e67918d5f002a0f5a430c861227a457412e902890c32184132825f1fed2186899826b1ffd20961a181cf0679205e4f58af1025a2a023cdcbf1186d1be65048a0a8d3b395c5434615946208d2277c4ef13a5147e1a8835318d913d629b8a4289df291c0f28a3c89db048c0d243b586a62cfa16ec61f17650a5e0808189012108ee080809380aa0232012c02f003a033c01286ab11c2024c14882e90476249c12a8233062e396211dc0930d3a0a440bec01d005e13b2049c8b911c213bc27f809302fa08ec06b802d014226044af8bbf0df108ee04e80a111aa0d1c68d80d7205a20b41a5836f05ae2efc4a08b5112a905f600e802f046613d2049c0250bf2238434e8093121a186c4128993083a268a049c69d09de00942fc83b511c21af43418093138a392c0be8942812723840498bbf1302009427785f9076a238434e86bd0d06028c050802f013e09544998993083a25044d191f50476104412f914b06464412049c32109de00942fc83b511c21a7435e868301ae0db404989c91c96086c8fa8946812713bc01285f9076a1af4341887d2626205c3bd888f11c21a743498f0b0f36236c012861502ba13bc2fc83b503221af4341877b111e1f4419080a301260d4428f8c5524820b74635850b052e43923cdc79b10c226044bb8d7712f52186051809f06a23abc373860d22151e6e3cd8e3110c20d44757860d0dcd238601285ef0d3a24a427785ed1242107449184110c36164c1da86bd0d0621f43e4860f1776189c49688c78dfa191a451c49526bd1a9629a88e4876b13fc1da86a490c325e44c0930b12ed2096470930b11c913be479869d118e13bc01288b90bde241a277c02523ae20943418e4b0436243445c85f911c24c2c472861b09dd215605180a1013e0d041a286dd0cfe14aa350d1b3244e46aa30ac8c70c2a1a8442a83b5814623cc4128535076a239242ad1d7104b23b429d853711ca47fc47d46a18d422382352c5350a62261c8ff89908d4300942fc88b88c2b18548eb80250d3a114c479890d11ca1af430d868309de39a410d8e4b120d1a7601289030bea22e230ac025114630a447644538a8e0efc22944fb85de262227ac025123617d42f789311c9624ca276c2331c951076051809d076e113a012c02512250aee36180d901ae028c04f8cb0804b0094018802d003a00bc15d84e525b90aee27486a104db0c5477c423b8d7e1a2404e80a10a3e47d416b821b057505ae88d816321c100960b58913117209b4135802511b623544678c01118d009611d86fb0d3e009406b80d9019e3944050809f131e10741a1882510a91076067801d005e107211dc02501ae03640678e51003a00bc1b7823b205a10761748233083908ee13684ed0a9608ec27a893909ca240c2fb88e089eb25544e49307130108ee2e0823a89db028c04f900d004a035c06c80cf1ca20994276836f0146028404f84f521fa452c8a4850b12ce25f41a6895289eb009406b80d9019e394413284ed052e027c1b78e1500ca028c04e809309ea441488190772202118c1fc80e5059a053227ac0d706de099401280d9019e394405184f522c6458428583f909ca2632276c0d706de028404f914d22ca13d4883441d84ca09b4135913085331cd49788d9e8477139442a417d843647d20b5c16b02fa036406b8025019e394497686a1122505f60be8cb502d605f420e80d905321c0427d869f09da190c11d8ffa89f7263c42a441d996a033c00e808d255613ec14cc09d014225644e3892b062e251434e824505320bb4816834706960afc187821b10c10a6606b8369005e09544ac898312e2271c1a68cbe82fb05f420e82990d4a20b40178255019e007404692ab046613ec49583171cc50a660be841d0d4a20b414c8614905b0274050882c853300740178233053224d4499891b0df61a7c4c785f1125d1a9606b83688c2b107411d8906883b05f40b5802f2576035c97686a506dd0a6604e80a11fe60a647cd82931f410a6614a82991fe905f6489816b02fa0074017809f11aa40b4842861484770364321802f04aa08ec802417d82d605f419088a9129224e420e823b13892526050809f202e408c7ed423b8b8e08ea49cc5950d4217849308e4a915313a418a874490ab22e448385f111c105ae0be816a905b0d1c15e48258ce641320fad05d0b5641a20bec913019e00747ab808c82d707d47fc816b0476171c4e3817d0ecb0364321423b81b2190c11d44f58646257c4a4835312e508ee01782550146401c05084f482d700bc12a80a3014205ac11d900709eb13d480785c3138908ee2e389c702fb171c0518031003a028427284db13260f341f89015207641041658461070618343b2416b82d6171c4e089c709ca08ea0b5c02f04aa05ac0be89c68477) (q (ReplayFast.packedGroup 6 0x1c2c42240898aee161c7a4845d01121c943fe92e9047102267a481c1258611f2037c07b02a61a3c037892f1ca901be0d480750252062c03780890db206a40ae807b055600a403286d31e2e3ad410180ed1e8a162c0ea817b08ae11dc2398f4f1e7a0f1c1fb87251c9106a6347815300f629b475a892102ca1994014408980f600a40a9868b0d1e3ad4076808914da24840b284fd07da3d1472481a90e5e4b0c3cc83cf107e3d221e7c4c90e9a39d20d4c0410ffa1c94076868b0d1e13f41f68081107e058c7a484c91ce90226014808903510f1e167809905221e1c1b1827f035e06dc306817b1e9211bc7a042398d1a1a3c7248d5b07da0f1c79d41a982ba3ad4076802900f60aac78b820300820b9c148807f0e4e1cbc3ba8799045a08e421781a91e761ce47a08f4508b212041f683f711b63cf211cce1d1e7606a62d58f4c80f701ec71381438d160c5a03dc1a9089601ec07881a900520104345829102ba0c7c43f80a70e6a1ca4041808984d63d3203dc68b120606a414888291c6d00a60d4807b01e2050c24382a711c21a348d4808910a621fc0ae891b005238b46ad872f0f32120422b845d08b638ec6fd8f688053214c36986470286121c34680610472082470f807b0db21a3c15388e1079e1144014887f02ba03c48d4808905ce11c471f874f02f63db41328e0f035e22d4714491b8d1a1a3c217891b00c20f3a48dc42f02ba03c471684311ab638cc392891b124f11c4213491ba546390c9bf845f192638ba429c07b0286121c15388e10d1a46a4044815305ce0a4448d8853087619a40ae88288cd31a2c334485381e21a2c3478f9107b6057439d831f1e62214a48dc0f10d1a1a2c3478061079e10bc7c883db02ba1cec18f8c2510a724843cc8161090239d422b874e80f7050c24382a711c21a343478291123601ec429806107da0f3c2178e3701ca3e4203dc1a9028638dc48d829101ca01ec7c8491b8d16240e0ae831f1e8901ee0a1807b1c6d21fe345831f1c4d01ee2178143090e0a9c470815300f63df421a8f648cd30c7c79d407b8db21a3c3348427119610ac06f807b034a149a243c1431c3606a41bf815d08970a44414437f8d16112a0a1c2b310fe249c0a183ed07fa236c7714143924e01cc43f848705660aac76a8099013a022403281530d1e24bc726803f0286008405b805b1dc60dfc23a8e9d1ae63bdc6648ef31da2240c0d7845d059649b21bfced51df64dfc22f8eeb06fe246a0a1c2b305ce02ec77b892700e621fc24382b3013a02240a986d30286191c22e8e9d1de5249e43f8487056601d40a982e71dce0fdc77b892708161a3475e892d95a624a62fa8a3e924f0fdc22d82b300b638740a1c68f085e12040a188011c9a1ca401f89028e73016c346868f0e71246e21889310c1a1ffc5bf841890ff0acc7774487856603c47774089811203b40728ea9251a385a044c1a90112054c346868f0522121c7778f651d8a4a341538061123638dc470909d1f21121e04481530522121c494887f1d7e249c716487f854e238436c868d0d161a3c1488061079e10bc228892d1c2e21fc7c8492d8d1a018411c80290d1e0a9c47083cf085e054c148891b204a3e44704803f01021cbc3cc883f090224b471d80c91c2647cc27f8da6925b20fc2408e3b08ae07440bd49299c3624a441448e580be050a243c0890d1a1a3c1598ee300b6121c39cc3871e41121e04482b31dc6016c754892902a61a3c7758487010200fc0a18e4c890f1164392872f25461e6441f84811de610bc26287391dce38d477b85c10b8e095476840898522010c472892d05663bbc1fe892901021ca43978801011224c47754089856624a4040872501123bbc1558ed502a61a3c3cc883f1de611bc4998985085e02dc243848102863a7c2bb845f1c9a3a2c77d860b208e0c8c76f493389fe14844998e8a92531a2c494493383621a3c6d38e4d125f015c0a1492d85222394021839702a61b643478455125a38dc70d83fd054e246c47080810e5e1e6441f8e3b125e11dc4988e33084a13fc2908e130362369c8128e08926310c45dc492f9c86117c4658481086238ca496c153052206a4021868b124e3bbc6e987350e520204494c15d0895249e414891b8d1e05740b28f3112412396021868b1d523b1494683fd1c2e374c39a8729010221fe0ae831f1d691ce6346868f00421ce20c0c2d304ca3ba20bdc68d0db60b9c7b18b5b013a46fa0a9c68b02a605ec0c0831e82f7246c0bd80f11e8905ee0a981151cea246c346908f1db605ec75a8163020e21fc493417b82f61a3c09f425982ba04fa0a9c2590d16054c18f868d211e3b6c49086658d1a1a3c94b89d7044e274a12cc91b0d16054c18f892105ce05840b28e7506ba3ad20a9c91b00ea19ac345866904b2054c09381c5062e062a12cc1550cd2009c0168f630cca1b4c17388e504b2191a493c1a91c91248e07880ed1d8a061c7a249218d160c7c72a491b85ce007c483890d003e244e273808c921b1a2c18b8dea86bf1dbc1af4907a55623ea481c68b0102020c0ae826b08952396013802d0cd61b4c33491ed03aa074409348d5a6ce12020d4c2e707da06a448188d51f123d947b883f9012637e2429c68d0db61a3c15f88e110a52356483802511aa240c0d483ed0db21a3436d86d30d1e0b9c3238df91eca) (ReplayFast.packedGroup 6 0x2524708846720da0e4c838470f8ec641620eccf9501da076482c81d112ee0aa4838846b24c24174423835d9b7e026483041d992ee06bc7ca809703b241ac2e1846907f20aa438741d983b6051c0c681d91c1a38241ae92ba92ef0b3c490497380e60094070496385a6099422b847308da18e4838906f20da1004078870b0aa61212384c0f1047d0a4e16790750586418c1498708924336fc83045fb8a3a0aa613586e88307040c3a74079855241940c1906b20e601e482e85fb20dd060e07f90650306101c048410fa0be043c831907304c60aa683980ff030a02444b1906f080e4174154906a821f41cc07f8185012241bc203810f20d50aa6154892092e30fb41ff83eb070a41a24b7c323033509460df80670612216c97a92cd263a004c128485b801a003c42d48ed898a41c2149c0990bae41ac035907301c6035406980cf12de3e5407f894d20de416c831845b05860a4c1349309036e23b4838496f8bae41ac83980e300820fe413580830e4a1cb44b787a520c60b0c14982e292df41bc4b7845b08be41ac2eb907492df41bc02085c112de3cfc835496f8206416c07180650132175c83a82cf108e0d8c82b81b70f9125ae837845b08ba1f24835470982023e54081905b20de038c4b5905f0e1225bc12a470981c604047ca906f0206416c4b5905f12e241ac384825492e3040c82d81011f2a41bc07180048e13038c0808f9520de040c82d896b0e12417a4b7ce0d1c12116c22e906b06ba41c24b5c09902c606cc165825d108e22d422e845f20ce41c44b3ce8f20e925960ae81631237056c82b488185860a4c440937a82db07040de81b720ae416482d816d12363e5238cd2a30e861c6483585c107ba25861fc907292bf0b5c0ed84070209255e22e8edc92ab1714839495390021ff49698c62929b01b408080e09293026416692f491db06cc4764947852e41924a1c3ef20d201541f68941910e023a49ac3d91267171c839491b9246418c07b82670082020c39292a31236417c43f89349237248c83180f704ce0104041872d0f4a1c94951891b0b8224cc49ad07508e2367c8364933a0c6099c07b82c90e320b8c1499060923738d48368471123641d23c6c0ff1e863e54491826700821472384ce091c1a0854109837e8bfb007c78f42a986fa248c22d83d70b5601341be87e30f0236947e6906d085e0aa22fdc26b04d23e54087906285534e7c39787e90f1a248c28e8f950bf6043c2389063055217f228ec0f101050aa62e3905f00e24e7c39792f1004a116c03580f71bee14747ca80ff01c206bc0e492f5058e419a087c73d20d206140bc905d009a17ec03680251d3a0df4491845b00d639cc0e281c720b2415c04b810f07ae1f8c3c087091b4a080c83682a920c117ee39e906906fa061449190750bfe170c78c90630fd205e43c681f50bf61aac18f9064925f03dc242492387ee0fbc7ca89218e7a41a228ec5c1012e416404d906d0132418470485ff0b8e41d482f84710c863aec4c28feb0dfa147473b428b85260a2a48dc3f7121b11a41ee490788de0e4a481c09921d123ee8308f1320b123b6264905691c3098c83948db8bfe41ca34ec69d1001221e0c4906490ff03dc169826107ee39ba429c1cb20e1210e07981b7104920ae01290728db31b6483090d90f061ef431a860d20da148490546d988e6075c0368b5b01fe416c0d986d89053117c83748258b8a098c3ba8099012e003c8309059136a0ce414892828eeb0b14034862b035a4c240ff820720ba0a4483082871e220a3419a894a830317143ba81808f93134c83847758006003c697470b8136116477446d989a6415a2ffc6d90bfe1c2c5f34739a4c2417a2ffc5ff0e17098c13486f9a0be1ba6930905c8bff1b642e183f5059203dc22d806b1c0e382c17186e907b21fa4978878d0f1e20042fe85ff1bc618e45de8bc7090a14e45c2887d111e1f2476092f506aa154c92046e9859203dc36c82e30b860fd422d806b00220f743f492f10f1a1e3c40092f50bfe18e45de8bc7090a0d542a9853910551b662e183f508b61e8434ed2f107b919a60bb90648ccb116c837416f8cca416c374816f023a41640de81bb20e2419c7a38bed0aca07da332c1b120b213460bb8c96899f0244243c17320c9112e2e4837d08d20f7a196c6711e1a0cb2214c6fd0c7e19321e7cc8119c60d3465943c799020d4c1a88c6e86ff132c260868086bb133c268924484bf08e461a8a1884731be450641879842316a0bdc4e7063d05c61a3882482a71a74513407b93aa297c0968a52809f1bf474b40298052013c03d88fb1bbe061c0148deb00f7013c36c868d0d160c5c75a81850e7a210c4b1875f06fe21fc33488ed1e063d1422a85ab04be10ec5b6404f8052054c347890d00de1a2c18b8e550522013c7138029121a05c403d8e7482e3221c0a1c73502834b4c3a6404f80522434173804f1226241a044c3e31a8901ee0ed86d90da605d4264807b0ebe1d243348f490b16389c7a28455087615ec56f407b8d16062418f406f82fe0502014c14300f600a40a9868f05ce01bc497817112420d7473a81f702c23d14078808882e301bc0b8868f02a601ec037892f05563c5c01482e702f506a601080ba82f7395473a82030132057403282911e8a248c04481f9085206bc0e581c91d2a3d2479b845d059a)))) (q (q (ReplayFast.packedGroup 6 0x1d9c08e90590376090c82f8069012e030c4b580bc89a741bc22d84d320d505560aa8767848e41ba225c5d120c1055683a811d20b206ec121905f00d2025c06185d925ea4bc40aa84cd20d6112c7bd906907da352c4b08f948bb3047c08e846b08d241c4907906a8ba30a3c97382888ab317442ec8680865f0c8414740c38186090e01992ba818b0fdc4a18f948187009c0168033001a417c16282cb20c641840618f630511030e82f82d120ce0034121836d05a641d4238906d08ea41ac1c1847720e2009c83782cb20c20b1483182d120ce032c06280c3020e00d400f802d0642148c19c832f20b23fa43b092f120124174100870d00823e544a1893484870b4c83a847120da11d4835838308ee41c483782cb20c20b1483182d120ce032c06380c50186041c01986e105120a3c15383210672417482c82010a163fa43b087670e1a1e8c02085591f2a15ec121497b88e23de24abc1b712ad258e2e282d304ca092c3c187990f7a258a4bcc60d20c1256e123885383aa0202427c2611b29211e83588470b8641ca423d06b06fa116c1f6883587b220ae9788801107d1dfe051877e83f705740fd477f88de00344a6840a8eb311fc217829723a9133e23a84c3801a20ac4a64487858a03cc0d9820104961dfc9408789098a41c422e92c70af6026c836920b052f13fc2ab425180da0034080882b0c7e0dba0eccd5f07ad055e00682c9029f2534831400d82ae0a5c7ca800d07da41bc069814f02ba022c02a906907f641ca0a7c2971f2a00341f680d3029e133c82b414fa0de117414b8f9500f2416c00683ed048e20d483581d920be121c0e7906705a20c2412885c11de241b404d814e890f0a5c7ca800d07da076482f8487058a251c8314487a0b241bc22e82471ab10a5e006906f03ab1004839400da0de003422e8157a0e220d4087c4c520d500368378247035e055c087905b001a3e540ea906703a6073c0eb90571e4a41c414b931b0eb20e3e3cc883e852f0e3c8378247106a41ac0ec905f035e034c0ae8dc9080e3d7414b905d035a418a0ead06f048e055c1c7810f20b6076482f8069035e0b44128905703aa255c838425183b2417c837824705a209421c7d06f048e076482f8097018641640e681cf20ae0944833400d821e416c837824703b2417c1c780970006003482c81cd039e415c83381631c0a37821c7d06f048e055c0ec905f035e41cc13284871dd1043e837824702ae076482f81af021e07140e48f9520b2419c04b82d11dd2093e1329072848f03c407a84c2848701e482d41578b8220d483582431f2a101c03c905b106a41ac83781d920be037c06983eb1de2008c1c2838f20da113c045809b1ea205740ab90571ace419c0e781d720b214b4838850b1a39090e2e0883520d641bc0ec905f00d206bc06f824310a60fac778838520da026c7a887128487076482f82d1048e090c8338847109e093a429c5c1106a41ac0ec905f035e037c201907320d209940c0804320ea08fc04b9059039e013c321483583b2417c41a905703a6419c16881af039a416404b906f038e416c07a81d520e201a44298f9507ee255a429c83520ae256c0ba885292ef0fbc649495ba0de20d482b81cd20b2025c0d781d920be01a40e3905b01ea074c83382d103aa41c41f6895692270fb4204907312b641a2429c0d3012120d6837883520b603d422d81d920be01a40d780d3000a3e544899067039e416404b897712f2356497a92f107ba0fb4429497992ee41bc41a905b1226419c0eb90710af6116c07a81d920be0b14831897907da4cc41ee4979a0de20d482d845b01ea00144a38f9492ef0764499905e922741bc41a905b08b603d40ec905f05a224cc1284835a0de116c0ec905f021e07140e48f9520b2419c078883490a70574048448785a2419c4238487109f4a1c04248478392074c82d816320ad060613282d303011d8e147933d06423302387c0f301de130e82d80791f29121e0d781d3039e244c82b424f8392074c0e7905b0e1e415a0ecc1d90ec63e520ecc1d91c1a3824243824f20ea095c2ea84c2890f221c0ec81c720b603b403281d520e2074c8338487035e01fc3948dbf20c2252422e906e83b34aec0698021108e3e540ec905b109e214a0ecc1d920ad213e104905d008208448308099090e06bc82d81c920ce0b34839906f080203c422e823e83b33e5424380ed02c64aec104905d008201fc39292c303b206bc42749139e4a4c6a443c0410dd11d8e95d80d30042244c955448781a61d8c82b82a92576008424392aa8ec7034c95d80210412221c0ae92ab0ec63e52443d2bb042608547068e0906fe4aec01080d3055202341f6807920b636fc830809904ae17040d7906b20de03d422d83dd11721f9c16691fb20ce213e98d81cf1e49211e44392aa855341cc1548f948ec741741359072849f41cc4148627049e417c3b190572576095c10a84cd1f49093e2e2826505a606bc1279057038e416c076818107f21334835424f85a6058c82d81cb039241c48338309049e1e0c3de884e8ec7058c82d80670ec603c483747638392419c16a81cb20e21b8c23581c520b2025c0d787470f7a18e41c9c5c104ad07668398f950552076483a8f9501da419c0d780df00ca3834704926120ba010412b92bb1b7e01fc2e085d50bae4184394924520d6) (q (ReplayFast.packedGroup 6 0x3c8a0ddc1bb20c6048482b81c10186041c006876702aa3c8c128815d1ce6416a0aac13120b200d40198099013641840aa906c84a306ec83187670242415c0e080c3020e3c8c966816306123e5412890668377048482b81c1018241ac03380c3020e007c38781bb1f2a01e482d82531e461d1c0ae939f0647244c047425380660264830828f026241640909057020e0c8419c906706123664129836083771c3c09090570382030483580c304c20606499801682ab11c414781a32679005e712801707bd04c6098812120ae025c060906b0186009c016800d0ece0554070894d02063e5482d906f02c6116c86f415582aa41d409090570372025c060906b00ce030c22b84710e8e41b4837939f037504c60aa90750242415c0dc8097018241ac03380c320c61c3c0c08747273e04c4238906d20de06ee1c180c507ad04c6831870f0242415c0dc80c3012e019c0c087470f46090c82f81310612419c0aa9075001a2214838836f0242415c0dc80350dc2157427f850b06ad060609090570486417c098830920ce055483a80c120d60034233888520e104c6060906b0cca418c387813082ab1d9c09090570486417c0aa830920ce030483584690372030c04b806726a61e3c2e4800d07a90556060906b08d204c60909057012e06e408380c32599030609090570306090c82f81551f2a093c01a802d004e007c090905701820c2483380c3026217040a8800d06d2148c83782471206418478988fe82ab04c41f2801f12810546262814ba0de11748384131a0de23b4123803502620fac0909057038211740a584071f29052e01a813107d60fb409090570186041c0a5931b1e4647ec0018d908297048482b816320ca3cd482d41318182048482b80c3020e007c01980d508ae11cc236847504aa41c4836906f20ea417c0e0809b048e0c2483390651e460574098808b1e8e3e540b1905a82630fb420381311f29030609090570186041c060845708e611b4838906d20de070404d82472599030683788ed048e00d406083eb0b82128409090570186041c7068e0903821174966809710b6416482f81230ab103060a891fb0e56101c7ca80c120be052c831840302aa41a20a5c0330302052a060c4071f2a05448fd872b0eae4a041f680c3064606ec83180c1029506ee1f680c3049e06ec041432384c2213c0ddc00704910546090905702a2060e0e088ec82a3048482b810702a1052e09090570186041c013802d001a03844a680e3020641bc7ca905b02c606cc0a58d6523f6000c3958852830320a46b9907482ab37dc8394131830241ca090c11d20b20cbc8358121037a1f22090c02d004e003409880e10376416c7a1812120ea060c831845f0646038c0aa90670486417c08e9059012e0d943ba41bb824241d42ec811d20b206c41b281bb20da0c8c0168027001a04c407080e30486417c03480970186041c01a8033017a4ae4481876320c10d9609090750486255482f432f824241d4191802d004e003409880e101c6090c82f811d20b2025c06185c908d20d9482d81b11c4a4bca0ddc12120ea0c8c0168027001a04c407080e30486417c034811d20b2025c061810700661194197906b0b920d9482d81b1017a132448192b920e206ec830436581c601e47a18343924639bc7ca432f86861b84090907508ca00b4013800d02620384071824320be01a408e9059012e047c061920f20e206f41974343824241d4232802d004e003409880e101c60554833824320be01a408e9059012e047c0618107068641ac907837120e20c840de87f11fd10486006815520ce04841b74343805a009c006813101c2038c0aa90670486417c08e90590186041c230830700d2025c0de80bd25720dc41908fe8824300b4013800d02620384071815520ce090c82f8069023a416404b8121018600d437086f120e206f44a1906d08c60cbe28580bd0f121572191c02d0262090c82f814d861641ca098c15520ce090c82f811d023e03543b38323026223848318cc506860ba2098c7670646418408e9059024204c4835847308da11d4838852d20da41d4285860d16f504c6837824320be1d9c191906108ae01a408e9059012e030c098907508ee11c4838906d037a03140a64131840e115c08e90590186007c09885c90f06240c9cf81bd065e41c41c1846f20d90c8e191816f20c90c8e191846f0066018c147432f88ae03541ec880907da3e540ba808a8647047482c80970186115c121905f00d202f495c8107006641b414783211fd20c1e264907083770cbc7f44155823a416408f810700660d2c0aa8935257206ec23b847112c241c20ddc935257205543b3811d20b20d2c121905f0242047c01680331c1a382418385c10ba641ac839830b089606ec0618107006a0c8c481819b08c213fc1abd33d20d90c2e006826304ca418c4a68f94860f24d495c811d20b206ec1a5811f020e00d4019896b060e41b42e891f320c213fc4b74307806a05544b58767023a416404b80c30376090c82f8069023e04842699353274224d49dc92b90696041c0198e0d1c0e38242e8864320c21b84376820706460d9442286810a0e066c18583070b1a18741ab496b823a416401a811f024224d495c834b020e00cc838894312c341b47f483230895250e99e84270a82149a269c4d320e2118c4bd906c926b) (ReplayFast.packedGroup 6 0x1c42ef800d1d1e44b41b740c980f23e54038905f04ca01cc835876720ce0b4433280c8818b01e47ca80c504ca09ac37c40c5818a41d4012800d0262417c09280e0826304c4012800d25f20fa4835906f048e055437441318262055a0aac0791f2a0fe402084571c0504c6062907500f23e5400682d3024a2d6c830876721b24ab4392813120d611a4064413180f23e544b880791f2a020c0219069070a100c1f5412585a601e47ca84570ece0324835847308da41bc838906d08021c2c4b181bd0386081c82c906720c20ce47b3820120b903261fc8706818b009403c8f95001a41bc070824708ae11d4238847720d641b48388e3501361fa49789281018a0324708804120ba3dfc82f8f7321b2419c8308f67050e0ce419a9008819301e47ca826504d6417c7bf905c818b41bc03c8f9508e241b423a906b1c6a4e7c39792f1013611dc83884570802091c32080c520be17ec03c88871f2903160068f7306de419a03cc00d00da41cc01280c920ea031403c863d01c101e6839810120c6055482f807904d21ba203cc0c520e60404831906f024a41ac1fa845b0b8201e482b813102d901e6839810120c641bc092906b07ea116c06285c100f205b634e892e80f303140aa905f20de040483180e30b820494835907300f2416c0b682c3124105b60d983f508b601ac0b692a306c600441ec416d83660fd422d879d05ca07946af83dc82ab0494835907320de0fd422d810120c6038c06a80c50b82009403c905b06160b140aa816c818b04948359073004a01e482d825720be171c06280d501c60404185906320de05b4162845b07ea055609888b31b790316092906b20e6095c82f85c7019241d4012807920b601b400680c520c6055483780e120da116c1fa8477070620d483840c5a0be0494839802500da003413180e1018a41ba0a7c055255504960a7812502af095c82f4125a0e6032483a84cf20c604940b9905d04d201e482d8157100a1e9441b9067029e1c3c23a800d1c120b1414582e320c20a444af875317da0da41f58335134d05ce0a79073019241d4267906320de1c3c03c905b00a63dfc82f8069058a098c0ab88050f4a05cc82b81b3080e3bc4047906d02ba11644a94157829e41cc0649075099e418c837870f08ea054420383ea829f41cc0649075099e418c837870f004a01b400b85c10bae417c1628263029e1e843d3931d0f32092c0ff820120ba014c01c8151870a0e34834906d07f624c20a7c14f20c2032483a84cf20c641cc2eb905f04c60b142e0906f0e1e01e482d817305c6415c1488151090e41720a8c053272d053e0649075099e418c83985d720be098c16285c10e1e01e482d90d9263a1e840b99057036605444814125819241d423a9073004a01b400680e0819341cc06485c50726417a064d06f019241ac83985ff20c6251c064906b20e617fc83183f5048e01e482d840920d2049442392f120e220043bf893120d9032683980c901aa11b4837906d0666418c0a783e30e7e024c834844f1ea221240fa83fb1a3d053e31380c920de01e482d847320e215ec4498b06819341cc012806d002e0324261906304c609a482f905d00a6082401c83850722364a064d073004a0034064905f0666418c08092f8819341cc012815700f2416c0649071036e053c83381e920c61c3c0dd883683d30324838814f20ce1b8c2359073004a055c036800d02022d6c83090d90f061ef431c414f88d641cc012807920b60034421814e819341cc012815700f2416c0f480c9036a06c483386d920b107a6839802502ae01e482d84c320c61c3c0dd883720ce20a441241bb80d241cc012806d002e1e843ce931d1c46092c972906d03fe41741c68053007105ce03c905b002e20dc833906502e64ca20b6c2c508b60fd42e3892f10024bc498e8c7a82ab11c44a6413180f2416c2bd8306824b116c1f7894e818b41ac82f82c500d6091c22b88db20ea11c423b906d20e2026c1c180c5253e005c00681b70382416c82b80791f2a367c9cf872f010a04860ae815a81870b5c83a847120da11dc83880c50706026c035824708ae0824108905d20c20b0c0b6929e8183418c387847508da41d483682550412084482e906104d221a200bc0c120d6199483780170186416a00bc0c120d6090c82f8923005a009c00b9075024a41c474e9063024201e47ca89331b51048600b90750486417c0929071004e00b4061905b00f23a747ca826120c5030e00b907502aa1d9c121905f018241ac090905700ce030c083801f0366001479192f51f2a05749788322802f04948388767018241ac09090570186041c00f802d001a04c4831906f002e416c0d980051f2a2534080846f255641b40ae809b1e45005e00b812520e2009c098906320de090c82f80c3018241ac2e4802d00f23da44918f9508de32647bd825d20da1fa482e878f054e25e431a4017a0de0304835824320be17243b3812120ae030c00b81b320b601e41a14131818241ac121905f0b921d9c09090570186238400b81b320b601e47ca887f20dd04960dd905f024203042a5813120b2049401990cf04a906ee090905703760c240f490668377030483581bb20ea172409090570382030c083876710b64b320f4c1bb0a9604c482c812120ae030c083800d20ca3c4c1b7906103d202643b381c1179a))) (q (ReplayFast.packedGroup 6 0xb96322888f112a1eac3e087d705ca4d3a184c54b0af239e40c68d86860f1a6c1a982ed0d121ae43bd86cb0e4614543db87d10f8e153c75282e598aa4ac467842e38d1222aa162d2051d090aa629b922085270c5c2748314850f116c0024283836607aa12ec12d1575094e3ae8305025a2a9a128c4790aa220ca127c3b70b7d05462378150835706940d581d10a49092e01980370cb6266c1e6424988aa150499e844e848f0da437b408381061c9495686b70487090c66583531975090e1a6835919d908f606780d703f108e67598f92845b045c0e281a683ff1a9c37a41fb984232e20fac54f105d07a66638c8919d6363c60b41d58092039c79681948387014c04741bb8e06470a0c1c7031df9060634491d082e70f04333414d829a05cc34a8bbf1b3505360b9814d10c505ce0a68693112636820b7c59b07ce176a0a6c14d0d261a5c652415788aa11440a8c3872679053634a863b15f9052e01a8fa682932bac092c12d14f5043e24b8693097a0e5c59340d181e64c22065c23d0329030e1a986708183396c72540798daa1132038c45d03860d8a028c15d027e25fa00bc117034d004e11c825f06a60d64507400f80a23402006c0f519b1001e006905f0186415c003807124c241741498920801b030c82b80791f2a003482d816300e2038c007905d05c21cbc3cc800705a2419c169907520de41cc200883f1d1e41c2007c007058a418c1659061054e4842006c00700e2040c83182c320c20b2483a82c520be032c03c8f95001a1c64392400d80e2040c831800d20d6001c162905f0f1a1ba2006c007058641841649075058a1d0c82f4007800e41bc332906b08ba23b2003c00720be003403c82a8801b00340ae831520c90036009810f0e4a1e1c061905703724164007800720be052c0929063002e00347b790610dd2080c4404013801e001c82f814b00e2038c03c8f9500ca221c95e400780f23e54006800720ba080403880e3001e004c0608725255a09240688787029a418c44090610496030c82b814b1e2635a40dc905881a3001c82e82010026030439292ad0492003c03880e300f23e54032814902960d8a060c00720ba01e47ca80410026030c82b807101c601fc041816320b607547a140078026030c82b807101a201e47ca801702ae058c82d8f4302de1c940b69069000e1e0c940939f0182026404d90611e0e41b2060c0791f2a01c4061905702c6416c7a180e3258e41c4262906b07ee28b40984007802601c4061905700f23e540ab816320b63d0c0b7872502da41a403080070ffa040c831800f01c6092c12485c102920304839906b104a054420192db20e9001e03c8f9502da41a403880d1019e005c0ff8007007204c41c2906a82df003c03c8f950186415c0ab801300e2038c0328017255a052c1b1814903721adc82c8f6f20c1055e0a69063001e030c82b807100f23e540a58157038206cc838905b1e8605bc835887f12cd05be061818320ad043e03880c320ae06cc82d8f43038241c407180791f2a0214491810e82af053483180c320ae01e46218f94829b004c00781250297026404b88fa824b030c82b80710206416c0d980e300f23e5403290f2802701c406a80cf0299003e061905700e2038c03c8f9520ce06fc00790630206416c0b1801320be093c45a4013801e418c83380791f2a498482e804100e2030c82b810320b6058c83781bf01c601946df906112921ca44ad400f80f23e54007826704c205bc82e820920bd003e03880e300f23e5403280c320ae419c0df800f25ea4c74969812520be0c240b980132569049603c8f95110e030c82b9067037e01e47ca806500e2038c00783630e4a005c00692bd12ca416c7a1926102964172007d0670186415c03880d1002e026404d8003001e4184836815720ba082c6d8906902de049439292ad0e7205ce184824882df01e47ca82612576417a092c07101c601e47ca8017001a05b403f8f430249055e061905720ce01e47ca826706ba417c184891c829701e47ca826700e2038c0ea8082818b15ec2ad40c3802e0034334815a818301c4071818080e3030c8358071018a11cc0609070818b030c835800d02ad01c60b790610142030c8358073001a0384062807120be0b1438780791f2a01940a580c320d611b4836809b04c24c24148816f20c2383470484c109963a8a0b7d06f0296030c83580c500e2417c16280791f2a09843878065001a026410389031f024bd42e093a10f1e1ca40b69069070a05bc77892db20da41d43068df5050618dc1a8899f20cd05be03c8f95018a01c482f826120de1ca40b690690186100c835416d80860ff428e415792e641ca0a5c14b0186043a0a4c017001a05740a4891a818741bc062807120be0b1403c8f9504c21c3c1fb845b12661c1a038c07120dd03060ab906480e301c406282d7001a41cc01280e102da030483585ff018609520b6d073018a0b5c0b6906b0bae192a0b6c5c108ae01e47ca8401018a1c3c00685ff20ea11dc238907120da38d4978939f10021cbc497883f1c9e15dc0fd905a818b418c062907282af05bc0e0905682ab36fc93082be82630fdc28e412592ca416a064c25d0402010428e822d0ef21cb2062c0c50b82055c0628025001a17142e39075111241aa062c0791f2a0314038905f04ca249406280c900e6) (q (ReplayFast.packedGroup 6 0x2a72258c291068e00140a582e105de05a43e1886f096227642748e85153912c63e087d10f8e22543e187b9243a469462e921706560c041ba847d05a6096c6e8443f85de13fc54a80830a9606dc73c818d1b1e1f0c3e3921d0f7222541808c5d0656057c235855a887b0d1c002814b05c205a4364849d09fe1b741bb87d10faa1f043f68d85031a26ec293854b0afe2c340418a9485c329bc1a3800502960b840d58a8685c30b84186c4e915090b8617084e115090b860fb8005027e05a41a3814b06d61b74334834d13ae0c5415641ab8d360d6436e888b245a152c4368e790f8236020b4c347000a052c24e86dd02d22a2c0d584e1158d06ae36e800503560d1c0a5836b0cd207dc5648359027e0c5415689dc835713a45638347000a052c36e849d02d32a2c34b922d10da21ac56487c123760d643fd865b0fed052e36e86690dae2a8436481ab14e21b240b484e9154e052c61482e119cd052e544814b15610b8617082ed0d36488c55942e198d230a4639416986d604fc0fb816b05c20c64272830d18ea337c6658a15195e481c85381690f610c360b589db0d920b9485090a7076a0d4c28f8c6902d21ec41808661102a12c20b4c6c90eb61fb40b484010b050b960f28aaa85c307dc1b5909f216e32bc00981e50a3d06ae1b584e109c60c640d58be918d231cc109c16b185106ae538813f05da05ac84a90b7061a0d4c31d8ce682d72a9c09689da82970bb455a88d315562acc468835321a626a4445933b03821d34316862f03ce4b42041c34d05ea0b94748400589b60c5c1a386d7087e0dac04184d90dba00140a5815d09ae19a40fb816b1dc20ab20a5d3870c322a0c0d58b1f149a18d45584005829610f404184dd000906ae6108dcc800b1b741a386d7087e00141b5849d002606ac40f913905c2446c10990e11bca0454666852685c307dc6ed89ba8427136477090210da20a4407682130e4a1c9c961873310260f6c0839087016e04ea109c2e122a2095c95d8213042a18da0d5c4a7093a199c26b8669089207dc0d5400586d6136424e8eb90a4a14ac6ee84dd098a37940fb85cb12fe004c8bf911b21c245f4810846101da00148c045cba5c2411221fc56b01ba0fce35382cd8dee073c12342ada16e446c0af90e083570dac00990b722364384843810918f1052e26c84db010610f424e83470dba191426b84dd03ee052c25e812915ce06ac1568caf1a4a30c42f991290b5a0a92156ce8510da1eac552934f1806309c31c8a06835728846778ccf1ac218e46aa414b81061b741a3814b09ae13740fb843d09b619a432284bb070e0f2c02a831f12fe281c5108a251446284431a89f68297127411c81ab1b9612f2041c4dd010503a616882cd228d020e21e8083077e0d1c26d864501d2152c5748ae711162ae41a8835318cd03a636e85cb09ae07dc04184bb068e19a426c83bf078a136c21e831908860354045897f13c1020e36e84d9068e136c24e84bd09ae1374334814b03ee0d1c36e86db0da21b5c2df85b9056e0ac4156866f0b2a0c7c770927d18be15ac1b58f7f0f3613bc88e907b2232445c88f8fe72236445402483f301d2020a21ec49d068e1b74217869d087e350c26e843d097a16e4334823926fe232c85c443d8d3a10fc36e834709b610bc32286f90976135c33481f708791be625d83c50dba0d1c26d84d90c8a19a40ed834706d60c64047897f0026461487090b720421d3401f80ed23f61cac040840123011ade047897e887b10bc1b583192236004c4bf8def20f610f489144b793be2adc0f28ad0887f1a7430d83470df213a409f8a8325aa10fc25b87b1269e2ac225bc61b0d921f9425b8af2887f1b7436d86d10dae0e5c21f86b70b7d1c1e16187768df31be4383869d0c3610bc385821b18b22a6a385c49d0dba1b5c2dd8e4b1d1a4a742928de90ad642aa383c61b16391be630d8a828deb0d4444546e98562193a371c66924f91b665fd8c092526314235bc2b7000d1a7630f861b162119a62648de51cf119969498b148cbf3d8c67b465b831a3a62322c49d0ad6037435385cb1bca4dfc26a46418ce619ac33c867f1d9118ee9118bfe835706ac29540e78362039a1d1c61f07450f7e34c83de8c73079426543a18a6e0e8231bc68f114518d62fa8c0e84c309847ba460d88c243b2135c40104d517fe22d897682df1aa40b7400f82fe003a2fdc54717a917660728e188baf00f473345d18d5236da2e5c53f1cf5142635f850880db01b46ab44418d0e11022e4c619172916c622f8bc08b3718745cc45798dfa22ea288c5330a2115762f9924c8ab7225c23e455981f6387228ec05d2479039e07381ea8a0f11246f7426b808209ac28e44d38a4247ca267c3b70899132e62a935d1d09130e43687c11bf9121e34a84b288f315bc68b42738bde091413943a38a760e8a0c1c68f0305119e38185450b1511961df927288971b5c855416b82d640821efc5930c52172a1ecc1b7036a431a1eac6850d0e349a1c9c3b70b710e46767864e86e30264991424180be09020b1d11521ba058c7ff43658d2e1aba197c227065d0d8635f82f510c90d768638579254d032e6388cf101963c6a1abc45b09010d0e02483a50f2202a2197c6890ee61b2c3e587b30cbe16c2185c351132e3a1444588770af20c2a191c3510612222a185c7d718a9) (ReplayFast.packedGroup 6 0x2c341a3811115920d1c27f80050196044401386910106043c0f88ab4821f2a1c5648ab5153e1afc177829d2122157c4de92b121a5020e0888b2116161b745428ac709fe020c55981fb153901ce01386a90d22032c1a380050296044403986dd021e065c7d78ac715660c1c54e41978d72065c29b8c4c832f2a9c55d83231d95052e1a38aab004e0d1c065800502221a44354807316162c1c54a8d83148d01ce5868b2119ca2a1c1548af6804f032c1a38111000a127436e80270a4e152c039814b1642201c0888a87161a2ad45648af70d7e14dc154877b24be178c7348655111e086c58d89b71c9607a20a5c0730dba127401385270a963e4c065834702220014148814b09ba13646578683081a12745868a87156a245448c8ac913e22b6c35f84ad15d22c7c0cb8129097a22c41cb8b150be622920cbc2ef269e31fc8488b750f5e1ec43d98653069e1f7c3f688770c1e16048da85b0829704445904073804e032c039814b158d020e0418ab282971b74065834715661274293854b09fe020e5428083153901ce0398347154201cc0a2c1ab151501ce36e849d004e149c2a5834702221b5c03981450db22fec44a83510fae26b41ba414580e60d1c002830b14e101ce36e849d004e149c2a580cb068e13fc03981450a6e0c8c55388d111a62ac474281ef1116362c16a862d06aa02f426e92b903ee276c0cb81e5063e43d20a2c6dd093a009c293854b0dea0d1c5554073800a3b2a013c347000a127436e8d49031a01cc2a585690ada05140d2802702961a0c16686b905e61dec44785cd0c4e197a179c0cb068e044436e82f314fa2aac55f929326e23442179c693093a14e41798ab9096e137426c84bd116210f41cb8ac10be62c9c56242f38a6e0bcc5388a790c7213744eb42f38a721a4c24e83231f722a9426e84d9097a22c421e8397155a17cc5938ab0859b052c36d86d1093a0d1c039856d09da1a042c681450222001436e82cd10b22c3429b8af709b212f44588adb072e2c542f985b2859b0d1c0888ab5068e0444564834702222a1c0a58347031a044400286bf0d0621f498981f11b0907a62d5866482970d1c065811116420d1c039854b031a032c002814b09ba2acc5638a851b0e0bcc585414b8d72201c7d7877b10fa223c9898ab3158e0d4432b8cf0821f2a142258a8680e7127436e8525068e379426a937f068e044424e86dd0a4a379426a846d0dae01cc1f290aa80e71b741a38de524fa044424e8d6d0296067c29284d5071a01cc0c680cb000a35241668d6b0962043c0f48b1283f70c2418341e983d2157c5ed41e999b634240b48db8821f04446b681fb1616043c66f8d0b1952363c91391b2821f306436e89971d0a1a4c43692230f8204a40f485f30b063ee40878cdc8b0705a40d58c7c83f7044427f86dd03f6157c5598a9d158e2c8418480828abf157c34b922d10da1f042c18ab51b1e2b222c1c7fb13622a822afca89153e05a454541fb90fa1c54989886f03f6265c359829d17dd07ee2af8c7303f636122afcab30ff6363c68c44b1893a1b746a48525068e379426a8073071a052c0cf927d059a29fc1a3811106d637940c680cb000a127436d86d1062e4b2c54384b11d0a112c4368beb17f630243e0851f869a37f2258cbf3183e2ce42fb89ca889729c41858a72859b266c2ca8d3d1b6216e20a5c49d0dba14941a38de509aa11b40398d490db61b4427681a50d02112c166814a889711b4039849d0dba352494e865e859b0f94258859e829749f42e9865e82231b7436b814a81970d1c36e86d70d461384065856b059a40fa065c347089600140658a71068e001422580cb09b61a247dc8ab51542234c55586b910fa46ec3da8a8905da3a443c98353242e28ec2a8855303020e2c1228b3081971afc26d80cb0fb22a1c53e88c514f229cc1a886870c760e2c8e8887d0efa1edc44781e526261f9453782f51d221a6c19591ab06221544167811118d5032e26d84e509fe13a434486bf01962b7455d8aed159a12b44f140cb85de1a2435f8ec724be21f436585150c8a46ec98987d70256205c0968e570d3227741a887230dce4ddc62a81b70c52032a225c005093a0d1c36e86d709b613a42708d6d0896157c2c185cb0c8a12dc29b8b0d1baa147c9a787a90f5646ec98987d11a224ddc0c682d70a4e152c9ab86ea8c8b0bbc343925f0d96145410d87d7025a395c72589dd252e315411384ee8b9718ec3e889d7150e29f42e58a728c771a1c862877a8b0729e434485830d961f5c57b8abb15da278c2e5c351246d160e25b82ef15ee2bb44f1851f03ca1eb410d8e4b1486089c577455f954e3ee4538868702d6357228fc4b706a23ee2225d2b30895130e17782270b9112de9508aba89631b7436d86d10dae0edc12782b708a910f656d8ab715b212dc2658aa287e72c7430c8b1285c333e43148cfa82d338f46884005868e1b7436b8005029715ac1f9903e800b00141a3814b02d20b840f8c34d03e10b8636e86d7087a076c170843f8abe162a170c00505c22bb40028169087a0b8457b8347029607944f18a9109d206ac57a42e1887a0b841a3800502961b2427f843f195e13a41778b21153e30a486991b32562130a21fc43d05c205a41a380050296127427f86dd087e07940f381df096236140c685270a96020c4ec84e91116))))) (q (q (q (ReplayFast.packedGroup 6 0x4469a787b310ee46ca087c027068e2aac0028347004e3e2c0b48135021e0d1c6148aa6821f0d1c5508005068e009c0b481350dae3e2c08782e509ba276a087c1110696043c91183010d221a4c3d881e1156906361da8cca82d3001453d802714fa0d1c5388a730a3604d435581fb150e1a9c0c781f713ae0c7c0f2818d02d1063e0028a7b026a29bc8d9886d101a428c26e8a78831b427c26c813e82d307bc5df818d183617e459a4135826a29bc09a8a8b034a139c0b486a7000a009c0d284d9088e063c0ee86bf0d061b5c57689e303ca079c0f787ab0ef61d7410d85a915de093c579861b15b9079e41887d103ca07a491b41dd834a04d409684e713b105a60c782ef0d7e1a0c0138005052207740f388f5161a0d4434984cb0dea3a144d48555058a05a40d8886d10ee14043e0877b0a121f5c19282050c024ddc16180f306e1079e0028027031e077409a81fb153d00ae0158b1483bb0bbc47788f115f22c0c1a884cb0dea3a142a8816903be079c43688770216091c0ca41a5831e0bbc00281dd03e204ac0d2820706a2132c37a8e850aa205a40fd81df03ce21b443b8097032a23bc123c7c10fae4ae41928e8726ed081e56d8b030916081c58a82470bf22942123c48b0d6648a4436821b101a04f41cb85bd0b2a2c7c61c8b1a840f17cc38f83a0834b001409a8a9303e204bc0958005004e069426e8447031e0bbc35f81350916081c35992290bc621b410d87c1101a1c6c875813d072e16b41238399073a094c54c884916221d54896834b0a960c94304850e84a71acc10d886d0d060a4434a8c3910ca163410285bd11fa1c34312424795a616f456b859518722b52103c207177e084e56a85ef147d081e2f685f9177e292a0fdc54f0de907c60d284dd026a2a420f7c6b310ea1fb436b92a703d3365c2bf41e18fda20420eec1a509ba009c5768027034a13745688005088e063c17786bf15f2122c0ee86b30bc621b4406813d24520e5c10d85ad160a16f4584859518722c1a0eec5f9148d06ae3d1877103d506960d581a503ca04d409486ab004e13f436e8495097a009c0fb831f1a9625fc2668c53151906ae09a89d8834b009c09a8a94831f0d1c5448135831e04d40028347004e3e2c5548a710f9e1af42458c59053a0e5c2d684b504362ab40cbc58d0b79063e1a38135154200140138f8b0dae2aac55384dd13b646cc0f28875137a4cec3f6834b156a15fc3538e97031d06462c98b52831f152c1234135804e001409a893d0d7e1a5c0c78abd14e6122c62c829d096a48b410d85a30b1a21b4560880d1dea16f20c7c13515761b740138135000a125456281290d2e24f435f84b30c32186c55d8ac11d562ae209ac2f50d2e0a441a6818f236626f4869886d10d621dc0af810903661d343e0871b0f6a1f5c3a8875725a646ac6fe830f06ea4c043a587a50eda026495882cb040e03cc635827f03d6104c298850f09160a2c62c8134831f0d3417a91b3137a434c436887702be06dc084874d0f821f5c96991ab1bfa0dd43b6809905864ac40798c6b0a9a07aa0c6c5ef165905360e4824682970ddc9ae8818828b16e473f82310b7d049669e8974804f138c01340cb84fa020e0f88ac906b22a2a013c577000a0d1c14884e109be135c403802701961b84092814d0d2648b40a5886d10ee27944f189db114222744ef80830f8220343eb816b027a04bc1778351058a132c9bb8191073203cc0a2414d960201cc57a816b1565052e349922d10da1eac129814b1f1a084c553414b8d2648b443b87d710da1f043d582ef06a24d3c0b484cb0dea4ddc19289a9025a05240c781e10aaa1404164820311ce1424765860706e1049653d8a8514f229c453a869309961bd491681db0a9621b4406813d073a119c53b411186ee1f443e987ab10de39f2065c02709ae137c27080050dba1b5c0658a7b150e2a1453c8a750d4e159437b81110d621a548968a80822304441a5814c8197138426f802709ae00141a386dd0dae049457b8aa715ea1a9c2b286f70696052c065922d029b21dc3eb837703b6162a065c6950195052e8488695225a2bc2092c57702962c044f28aa9029a0494848414b8a66052c1098ab2829705ac0a5807282d744d4851414b85de14cc2bb8c291cae04bc096812b0d4e159437b88a1113a277c1a5811110da21dc3d5880d0fae0bfc09e837706ea0e6407987c1028b0c9c192818f0406327a088d243019744b440b402789ae13840028abd15762b1c53989dd0a662fd2002c3470196044400284d7004e05145648ac7154229cc4ee82ef04ba0e6a0a2c4e30009009e00284e3068e135c4dd818d0aee044427f8027028a020c0a5816b025a05a457b4145804e00142718347137606342bb811109fe020c0a2814b950e29c446288c11d0a0d4437a84cb10ee26a423581dd03c21f5c28682c926ed05161a38111000a26ec0c68027028a2ad48c89090828b0e6c0b4810f85da2a22041c9f113ae05a44ed402781960d1c00284d709c6137c4dd8111004e2c82039ceed13dd009e09f836b063230844f790b71bca438415681611bae17f48104005868e032c00280270d5201cc041810f0d72052c0a2844b06162a245578353053a0d742f684d9154505160878347000a032c04181451541052e0878347000a032c0418aab03562a52087c3470222) (q (ReplayFast.packedGroup 6 0x942df85bb078a14020e1c1c31a9616fa2e5c3b10b71112e2df83b1089517262fc85ed149516ce06a80df03f10ace36286cd0d9e4d2c1b6864f08a20acc94745b18c36104476644878d76121a2d7c53d0dbd16b601283068b532d745c481e50d2a26b4992455d9a1a17bc5ae45558aaa157229fc53f1701168e4ff85ef145d167e35581e08abb2e342f78dc48aab179c2fa8b908a7f17bc6d943198aba0c642ae855516c908e624b853f04710fa631e83e90bb5163606980d50ae9160e2fc85f3149107d64fd81f513f91606369864e8aff2d8c2fa8d128a3b0e8c32544b38bf229221f1c51d09790ed631e83e30bbd0d5675b84b2867714e429b8d40864f0b1c038430d893e146a16ec33b1599090e3da870483df2b640f78ad3154629d431a8a3e83df029456d418d831a090c63b418d831a0d341da8c8a814b0c3426d8ad905ba02940f78347064e0b7405281ef068e2ed430e8d3283df1bf418686c103de0d5437e830d0d8207bc68f861b1a650b7637e830d0d822b4c05285810afe0b722c0c6c10dfa187c2af8aca814b2b4c53a80a5147d15fe1a481ee8abf00140f745558bde34c22a8c6a71cbd153e093817300710d3e2b5834e8a9b15342a78433086242222a7d18b0876422a2a6d08d232e10d48c64527991e3a5c9254523872e0ca619484b4864b074c26a430d959a0c3419243d5893a3c02192c3d515a60c9419d830f0e2a487453a8a3f044e469454643078746193a162c307058909a6183826883f70c1c0fd42a9860e0aa2129c30704a5091e183824685970c1c165451d860e14720a2c307028905ae183816a824b0c1c0924391860e0e42125c3070495146e1838bd68a2b0c1c6d84429860e10a2287c3071f0d14261838f848a030c1c73f44fb860e2d22276c3070bc9132e183863e89730c1c74e44b1860e3212256c3070a45128e18385ae88970c1c4cd443d860e49d2209c3071ed10fce1838b5a87470c1c7b143a1860e33221cdc30719410e5618391ec81c30c1c0704039860e00e21b8c30723610d7618391b68647189c1a581fe861b138427189df061a2b645fa8a74861b14bc1918561225a0c321acd2db09a90b7631082dc86ab187c30c8d20869f1a9c371433b8a6e2b42198c9b70caa12ca197c3a325910c9e3108a5a864b186456b43238a662b3a18cc5f50bce2d9a187c6bb15ad0c363538e79192e49f2185c33924ed0c1e18384e51cc10c261be83a4860f398426c84df09ce23dc48791db11d214dc61488c285fb14fc75842f388b60f5a05fc0bf010103be07680ef26490bbe30d85e282f713940bd42e58d020cec72242d585aa0b946e185f71a710b962f885eb1a690b565b48b8b0bd22e3a166c67d0ce619e433f92cb0bc10b2e34686c5072a2d22162c68f183a12e428e42b788660f6a156cf8f16090aa604f82fc83b3392c1e64011917200440ec428b868e0cf213fc6850d0e362213ec459086611fc9b380aa84d346c425e42538d861a04123c4a5094600e2103c45f0909081635c86bf19cd01fe6ce8d3f00fd07ee05091ea83e3025c43340cb839e0cdc27640838196020c55a41ef8d1e32da0f4d1b3237a0caa0f0c1e1149e179c52541e18bd617d458c41a5a33636b48ae418f95ea14ec573416b86d6148c48f407f807e03b40b2807e82af026416192f48293183465e8d9e828b051469e9266827b11444df844c826b2f2c5ef861d1b8d044611390d50bd60cc2013c6d70dd2392a002c3470dba0014013810f026a055c088818f09f22c2c55986bf05de04f457a814902d606940f284dd13dd06960948c7f05ae284a0b5c3f309ba27bc0f284d915b22acc4588ae718762a7441c834d0fae48da0a4cb0b0d121df43f681491626136456c85150252137445889ef18822b9a0a4c6890e2a1fcc58c8bd90b1e125426c84bd15b20e5c924413d831e0d1c0878ab30d7e009c09a8b19000a13e40ab8149027a2c4c52785eb065d04f60a4818f068e043c55986bf004e001427c8157027a086c92f4149831e043c0028b010916055c1a38ab305de1afc09a8b190d121b7436d86d10dae05ac10d82b70eba1ea458e85930c36198c5738699164215e40a4416b831e043c0b58b13027b06943f2810f031e0014580813d03bb0e5c2df416b834a1f94002818f021e2c0424580271616187c1d08ae702d62b620d2c7bb031e0d1c0878ab3022204d458c8a4f1af22a720b5c18f021e3fbc1f94111800a2af4087816b02222b1a0b5c10f158e0d1c0ab8aa109d2245c0b5415782ae063e36b86a305261ad20b4c6851735055e0878a8482931b740ab4135800a04d40878b01029213a44f24149800a04d4522810f160213945678abd004e2be453d834715520bbc0ae81e500fa07dc0a48afb044e17dc2e48afe829305742728e4b09b604fc0e181491f5104d61a38027021e05a40c78531026a07dc0d28ab3153a27bc18c834d03ca48dc88d87d506d61fb441d857e834b1b5c0b486a917b9063e5558a7d1616279c26d84fb15d905a6013810f02d213a45854169821e0c341a3810f026a13a45278317177e2acc54e834d06d62c848c2854f174609a49834135958e13a45458a7313ba2974088c4db1575043e0b48135021e4d3c3d98877031e04448da8a38831f05a408781350222063c26c8a8c831f04d40b48005004e111c614810f1522) (ReplayFast.packedGroup 6 0x15e406f836f07da16cc06d801725560f84205839700d24aac3558317004a0b142878daf260a014443089f913e61f3c4fd40db800e06342bc85b304ae037c1b783ed068e01a200bc007031a15e435585b3062e00940a28035003e095c06f836f07da005c15384ed00d30f8c355831701b626a4445911b210e45448c080f5012a01a41698956802f00940a28035003e34f42df8d370a1e128c6d78017127506760c68007004a05c40a2801f017600d469e801302aa095c2bc893701be0dbc3558f550c9e284c32582bd0b66430436a862708ee0c5c92c8d291b5e139c95583e30f36014427781f482e3001c0c680130af207840aac63d076a3a3495d81a902a905660d081590a5219fc67e4159834214aa087c3a3054e05c206dc3c70bde2cf2009c007031a009408780130dfa2efc26f83710696036c1f481590a7e08cc2cf86090b4626f42d485ef1955056637e8025028a12ac1998035084e067c2a440db8dfa00941d184cb0c91004e003810f031a1aac0128331028a34f400f8435126e09541aa83e9027e0c6c95581f700260be406d83a3123e1e6c64b81a309de01441f1844703ea176c88a40db85f212840ac819d024d004e355831b03ee043c0128145003e10d49558d3d04aa004c02884cd02b2036c1d180bb0f360af451c827714761a8451e401386d607dc009860922350f1e1e383ce886b34f495d851a8663001c0c683e903c2043c1f2833109be10d422184878cd60b32221c6a919fa05c4142835d09aa074c64b833e886b07dc355831b027e15fc1b5911b216e13bc2fa929683c324dc0f0855486ab1c0c85541e1846648b443591bb0f6a07842f785e70bba2d1a0f0c6ab03c22c3a198c02501c10ace02781a6800f063426c818d09be001a02cc40309a9001e0c684b300b21bf435583e90b0615e419990c10886193c07e831d03ee13dc00385ef0d2a13bc2f28354800f04fc1598817090e0cc400390bb086a30aa0cfc4a50ae2067c29644438dfa0ba432743718dfa3a5c26581fe8667093c1db83930c9e4a342cb8248809f0d9c02742b386e22c9430e8d6280b3160c02c87030c9e326c449405980b2160c1f142338aba179c2fa8b5e80b3110c2c1818d066635fc1dd85990b7e0164119852f0bc108ce15982328667160c2cf855d06662a5a2eec353065618a42e287051505110e2c183e30b0617e42c1818d00b2110c2cf85dd0ab9187e0d1894a8c23068c5d445f9a18217864cb85e10bde1796520861b14990e7e547861b153501661cf824f00b2179229fcb830a7d17ce46e8c330a76309a2efc7f51521110e25b83330fea110a2eec3330bba265a199d1b310ee1f5c0f4833317c517762ee8bab0c322eb22eec61d0c4232b22bfd3870bbe17d42bf85dd069a2d322f4c05d0071177e59e85f5270d17765ab85f519c1172654785391529160e0c68dbb0965146e35492568967160c28d85f5152e46cc43687ab0965146e51c8a49179e28da27ac51b09ea2dc22c1ca350bea2992259c2a314fd110e5e18c9487d3139c0c643718c46186c5f0433186e221b4916865106621d021b8c80d0d061dec10486bb1b19084e2c9848b096906361b8818d04250dc62e4818d831a0dc42ca85bb04362a3462c8a7486e3063449640d183d20d4c068888a84bf4344382418d831a135c221818d004a160c2ca8d3d1a8626e412f8c230bbd0b161a3836f09d9097e22185830d560c5c5df8d3d031a16544dc80251a8600e41b885f906d6350c72592730b2a1a3c01286a907d239c41628681023e13740e184ef03ee446c4bf8b3d04bd110e2c1818d24e60f146a185951c9600945df86a9092a0fa4165844306d6002c5188636841317cc198418d89662efc725821b031a08243088e850bf221b43d58624831b12cc0c68e4b043649cc1cb8bbf0c3e17742fc82dd169e1a4c74285e910da19843d582ff14e917762ee86348c3f34f4725927300c2009c95d861e8c6b2d3462c8b3a8bbb146c3498e850bd221b433087ab05fe28da104cc3d18b232720c6c4b3177e392c0c6927300c2165410d82330412177431386110bf233a469581e9190d18465978c59168517ce32c84ae8bbf1b14725927300c2165434686a90be5146e29b8a46850314dc586418d831a1b14140437f893a146a0c6c18d0d9a0a062598e4b24e601842ca868d146208cc104837f1f6d06362598bbf0c6a0634355834906d635b4725821b24e601841cb85950d1a1a0c92a8233062e177c1048f390376177445682dd0c4e150456b82810c2118d62598bbf0bf2392c93980610b2a08cc1048a510bba189c59e89a88c4b321c8d28c148c3f17441e445f3871213ea140c2810c3a316452942818d06187c2f9829d05022e7230fc29d05022fe2308ca550c3a2a2452a85f384f226dc32e861081a318bc8d988770fae07a4235933b17c606dc06844b3896617cc49444b389662b4a307d0c514f1182627785ef1b81121e0b38817090e4c521cfc393076e165c1cf46018de2191a2f6c56b1bcd091e12385248bb7171450043e394a217bc58d42b3803e0f142ed8d430d1a00942dc867b0cea19bc1f140278e061a34449864f004e45e48f48c45056a06ea013c8930d1a49cc725863d004e0ec40dd82b318c117a674484ae873f113c1cf82488bcb02e49468d048bc3299c3118ae28bbf16e464685ba8bb7))) (q (ReplayFast.packedGroup 6 0x5c457091b310da1eac35d86970c322c9c16a82ce82e31aec30d818d06ca070c29787d902e221c20c6c6bb0319070e35d871d06ca17cc00c82b4833f091451e4183800e060a0cec21b1105064e34b86830d42181c1b0418d8c3614ec1b2410586a601ea077c6970d761aba013c0271536009c00386970d5a03bc43687ab020a2a0c8d2822114d104160138a4c81df009c355831d01de001400386970d5a21d43f6886d0f562a0c8d29207149a086c113812925aa2c446f68013020a0ca2077c027158902ee11391a4804f009c4ec800701de009c05d8a3914aa29bc35988770fae21cc3c282df26f2088413a8165054902ee0138007031a0324537802701761b245fa8a908177001c01386bb0bc614bc2ef80bb0e061b0c00288ac831b1aac18e81fd03ee1aac18e8027033a001c89241538c322a5a064ca6f152e032451c40ef804e2a2a064c5910c32089c5e2407d843604a46f6407b8d2e46940c9825b0e09009e01380070192054c0c6807b13ae001c34b86ad146e21dc3eb88730f0a294c53a82df00fa2f8c1398a87177e2a0203dc15301de1a5c356886d0f56481c10f82a309ae01ea0c6c18d02a703bc355831d033e054c4eb8153146e29d403e81c32051054e34b86ad10e61f7443687ab234a481c10d8e4b043e135c40b859316a601a4313825d10c6054a12ecbb110c62bda10fc7ab09ae274c5d88a42833f1a5c356886d0f5629cc0cf81fd800a04120cfd207122e097450b40ef8d2e1ab443686ab063a07dc077818d033e07f40fb86970d5a21dc3eb886d0f561aac18e91a50436392c12f837904b6099c88a8fe704aa0084047419f8d561a0c27784fd146e1eac35d91a5240e086c0948ded147e291c52088791469063634b86ad10da1eac51e8a7305462962077c1f70d560c74077821b031a3d6c0fe418d81de086c34b86ad10da1eac8d28a7281df1aac27e8e4b03ee168434b86ad10ee1f5c355831d033e03bc177818d000a0de410f911085df07dc34b86ad10ee1f5c43687ab0d560c748d2825f000a0bba12fc6970d5a21cc3ee8dc10b2601a41228b53195e0c8c12f42ef86f2087e16b825b057236fc88a40ef83ee1a5c35688770fae21b43d586ab063a13bc0028a3722220a4434b920706f20ddc02582d7058e0ae41608dbf0ebe44547f3820101de1e7a0cfca730d2e1ab443687ab240e04a46f68183935e1aec1778ab88193137c01380070d2e1ab443687ab0d560c740fb912509de03240c1818d234a481c151821b002601ea0c1c007004e0324355831d03ee449427786970d5a21b43d586bb033e086c0c191a51aee4c2c2da821e833f1aec009824f0632087a064c6ab063a07dc89284ef0192086c21a81831eb606320c1c6ab063a3dfc94440c99c960a440648d3d04a903262d083ed0b7e44f48ae8749205203248cc41058a86060c0828330804f1a5c355831d000e1ab443687ab004e067c94b920714fd067e26b81f7033e449215ac33b1af504163a4835a804f0ccc00386970d5a21b441e86ab063a3c541aa8fbb0d561a5c356886d107a3c546b88397020a0ad430c884b0d760c740138364856b0c7415a4355800e1a5c356886d107a35c430c87ab0d76135c16a82b583ee07f60c69124804f1c0c29780271b5607f4206875f0fd60d6c313864d056a00a436f4105844e041452140198d2e1ab4436883d1e2a35c4425861910d61ed43e087ab0d7648848d3810500310cce00386970d5a21b441e8ac11e2a29cc1138a3c8663060c33b835b097a13ac770432fa5620c420a6c14d16210ca656b89ed1612310457243198c3a186c5d742cf8fb20d9210fc697096e1aba082c619236621ac35d869705da0414910404d8dfa39da00cc04d1d82164435d869705da481c10f84b5168a0e0408680190e224e8424985030a0a1fac71c851f059e4dea16ac3650a5e0b520cec19d15150b5662c83970b4a0ca2119c6891af9081e18c82d481ef03dc103402f805e08ca062c45d018907a607a81e8850f03b4143430b839e0c2a18dc5970b9509fe341827e85a70cd432042cd893217ea162c6c509f509de29b86ae84970e7422042338042092a006c1b7001903160db80c483eb215428441ed8d122e9a0f4c1b703d907862d38dae83531afc92f41a18b4e13b20cfcac113d20794582419d952a07944ec418d982629f20b8c6b310da1eac41e86bb0b22148c6b841558e0639da0a6c00715ca0cbc57941058d06164459384a90cc5036e361909706fd02ee5488533152502c60a690268113428c761860b0a21021e36b82b880d318a40f4405182520bf2015caf10a6e2c1a013ca790a7629da00bcaf30a762b92009c3bb0b7d001e00384d90319001e003818d00260b9c06a80d30b5a1bf43258643086a001c00982e70c96189c06a80d30b5a1bf400b857f135200aa00bc01700260354003818d01a616b437e82e70c96190c1b78a130b023d5401286a907ca0b3419e8dbf050a17441ae850f1b5e343a00bc013000e06341738f550162021c08284e703ed004e009805104ae001c0c68579002e037c1b783ed0112093c1db8393004e19f42d980bb0516036c946806881b72cdc32786d5099d02ee98282af166e113a044c0130af20784028c013031a0ed495d859d0111005e0c684df000e0634009819d004a05c40a2801f017600d469e815504ae) (q (ReplayFast.packedGroup 6 0x1f42578397073249cc54c859318720bac178870d0ec21e2c3f7801b0d2a08ca00dc8cf000e1acc43a87ed10e61f74436884b0e3620341488a890d8a006c5498089153e1a9c04e8579009e043c8b7816f0851006e21784ff00362a7c128862907be105c3fc82d126f6185a03ec4890cc2122c17f8a930436150472584ab15322a7c31486e50ff2152c0e1808280f7005c35d800702a6178a034c0170b92001c00b86bb073e178a00ccaf30a6e2c2200bc019002e2a0c34b80070d5a21b43d58a690546293200bc017052200640038a830176168434680ef00d2151403d8155156101ee34b86ad10ee1f5c43587b510da1f043d58f5b05da450c025834d23560dd403d870680d31a5c00c800701de1ab443587b510da1f045418f5b04360bb48a18017017601f457980d115621afc1a6851f268201a419740d18032009c00b8a83017601f45798b090a6e0bb4003869701de450c095890b0d5a21dc3eb88750fda21ac3da91bb1eb6086c0ae809d163e0cac5f18c5d26760b242be8c6a80fb0bb434b8007228601f462c40bb80322c4434b80070d5a21b43d58a830176293200bc017003203bc34b80070d5a21b43d58a8303061b1c08292071eb6012c10d82ed10d61ed4013815d12162bcc034812b1c962bfc5268b1700f608741228c0b09ce12741a58313114e2c7c0ff814706f61a9c2b58358802f00640c1801715ca00640688af2820b0064013869709ba0532077c0191589034634b80070d5a21b44068019004e2a0c14e8209073a139c18740c19bda0efc7c1823104d101a624587cf096a0e5c0cb40198182001c013815d09ba01a400c84e301de297c53186970d5a21ac3da886d0d7609dc0688a5681df1a5c356886d0f821aec30e921b1f720d92068c7c1069a147c9a081b10225006601381710182001c00c806901de0644148815d01a2001427186970d5a21dc3eb886d0f8229f40828aaa81a31a5c35d82770d5a21ac3da886d0f56020c6a881df022629c446988d1156a01ec06841138f821a5c17a851f03260c44089848b1365064600286970d762efc255852f0a821abc34b86ad10ee1f5c43687c10322220c0c9821b09163d6c53d419194e22abc55482ed189d04160ce8f5a80d300640b880c1004e064408284e3000e067c0dd861d00d2294a0ddc4dd0d760d94034860e833f137434b86bb177e067c357861d00361aec5338a530426298200dc5410035041626e84e30d2e001c0ae8105000e1aec0cf86af0c3a297a0cfc52f088e006e2f6856b00350646013817100321b1434686970182001c356886b237600140dd80ef0322067c034893f18a20cac3148c4b0d5249cc725859507620f0c11782c4833f1a34362800503761a5c35688730fba2efc37e8579009e027410d8f5b1666312c49f859307464d5c5a94191800e009c0b880c1003203bc34b86ad10d646ec0c88069150e0d4c7488d4d0a9629ec0a5c063093a3a4a034c6970d5a21b43d58f5b240e086c095812f1c96067c7ad82ed0d2e1ab443b87d710d61ed48dd886d0f560d4c5f1814b0656485c03483d900f603cc317862d04022414315419f8436392c34b86ad05da21ac3da815d12322c6c61c848d14a2087412288a683231aac27380050d2e1ab44398785177e12ac2a08257062e027410d8f5b146e29ec53a8a81048a1f3c8ac83fd04e1027600281910142027415f4191800a15e402783a31e5e0382077c4dd02ba03bc082418da2563ffa082c6970d5a21dc3eb886b0f6a46ec43687ab11d629e457b920706a62f8c0a5832b07a23172077c00509ba05745df84ab0a821a5c356886b0f6a23ac53c8af114862bac1768f5b1872087411282450922063200cc0c1004e03bc2718697000e1aec26e801916f21aba077c02709c603bc00380270182001434b86ad10ee1f5c43687c10d76137400c86af0c322ab40c8888281df009c2718007004e05c406082910d2e1ab443587b510da1eac0778619033e29fc0f68105162907b634b82ed168a24040688b14833f001490c8579009e0e8c07080b50582064610d8f5b14fd03be26e80ef0033183c00c82ac82df02d422740c1804e001c06084dd09c612dc35d8a590c3a178a060c02709c60ccc01384dd0d761a5c00384b702de067c56486ad0d5e21b443587ab101a1c6c8dd80c103da06442e0927303fa0e5c66141ed8c52180c0fe8c091aea301a060ccf319ea0304740419f89ba1a5c0038bbf033e1ab40c8c8730fba07b46068191165507b643987dd10da1eac0fe81911479067e37e86a7096e189c0ff86f30696152c0f686bb0d2e1ab4357886d0c061c6c0cf8d07180d067e43587b510da1eac0fe819f0e0907b634b8c0519f22d643568245048621aa0b7c333000a05c42a084ab000e009c34b84dd096e1aec35686af10da21ac3d587c123762b240b781ed01061b9a0f6c6050c5234540fe8bf682df150484b849d02de07b42e6416f8c4e18a40fe8c0d0d5249cc2ca816f07860b2a0fed1a50436392c56140c1980a33fc06082e083db152c0e1c01b0a4905c601384e302e1063624788a682e31a5c0b886bb004e0574003818321821abc30d8a77236621ac3da886d0f561aec34b82ed1eb6481c10d804b1c962b7409588e314822b8c10e859303da091424688a683071374013417183061a5c00381710d76430448486ae82e3) (ReplayFast.packedGroup 6 0x6dc8ac845d03fe038c06a80c31002209c23f842f086610ec8ab9153052e4b62061c07503b607fc8ac92f10e5217640ae816302ca42c408a85ff081e454a033d15f00ce453c081911500d607fc8ac80c3107e20043fe80f7104618cc06240f783fe4bc448640c3a22a02548ac81ff0385019e04a806b22b211740ff80e301a60b2407b81c310021ff488a872906c607c407f81c121fe3ffc86e85d9023a0482020c00322aa456c033915b22ae0e0c07d9115036e03f48a7806b22b211740ff80e30082451c44d81568083455c07e80f922b2030c9cc8fff185e010489940c38706456422e81ff2135019e07e914f22b211740ff80e300ce1c9439792a30f32030c23f80f706f610bc493915e80cf456422e81ff01c6019c24240c383fe456422e83d680cf03ec88a806b22b211740ff88010ffa4bc4033907f0019019e07e914f01f23ffc8ac80d51e060b1c164915122be019c213929d06f6041440486ef25bd019e07e914f0586451c07c8fff02364562001d15922b61174001806722ae0e34061908301f203f47ff914f05920b0c12d915f228e20044938729023702d4224921122a630bc0b640c3a2b6456422e80c30e761e6412d40c3a2b6000c0339157071a033c0618fff020203fc8a7911505920b0c8af9147124e10bc9058d6f2072150489990b10236082c2f440c380ce455c8ac845d04d2453c08180c284d30e340ff82c904b6457c40089270e5210bc2eb82d907b5030e0339157018e456422e81ff01c6030c392872f10461e643ac40c380ea07fc1344067a2b211740ff806710021ffc3948b7f0e66030c8a780fd020604048418fff04d309a42ec40c383fe45647818f05058e0b24161915122be451c1359083086635bc899820b04e2454c03082611ffe03fc13780c3222909c675384ff0a160c2c87f426f81aa033c1c2840500720fac90085cf1839098613085d684d7451c8ac80f91ffe457413593992265019e0ff915901c611fc219908301fa24bc8a74003a2b2456c22e8067210603e407d825b1ffe44548ac81ff01c6000c134c4cd02c5000e03288010ffa1ca400680030101096e0ff915901c61212033d15922b611740ff80e3012a133486e80670382096a038cfff007a01948a7809522b211740ff80e30866065c23f896d05220a543fe8c2f228e07c40388f5f21fe0ce48a8425b86c614343fe84ff08fe10bc219826883ff0fb48ac80d51e063c140ff915d08020fec7ff9153020203e407f8385098a453c841911507d61334260915b0af606dc86e806704de0b1c16482c322a2457c8a385d3066a096a137d15908ba0254071923f0a1a10bc21984ff04d347548ab425b858619048a341ffa2b245541fa915c8273454c1ff915c822348448a340c3a07242c2015d1151ffe058c0b28899216100660038faf0032189c72e4019896e006409c85df0656030c0ff8005000e00ac7d740c3912a1f5c00c81390bbe030c27a402b8a5e111c3618ed8803313d437e852f088e1b0c00c82ad115a2efc015860f21823fbc16e85df048a17c4088834703fe096c25b411180320ab45df86fd0a5e111c36188ad21823fbc1a740198c1e001c7d78bbf0056111c361852f1db21b2400c81ff068e3ee408884f48033177c1768bbf005600642cd85eb09e9093633a831b0b7616e41db8fed0da209a411d824d057909a6361935b00ed05561a88154815f1ae4057426788e24a7421285b903c9097e2908db4832b0114085809700d611a416480bd272a4ae43998195015213fc2178424845308a412f8c5711222e9212fcb8b18ae2f7a12ed04523d21632064c0310192022212dc2a305be09ba129c537025a079c3d5880d060219845e94251953a2c641228a4e845f08c41178038848f12b41a242438e06191c94e85b9070e249a119c3490c2a0d12113c0ed0109089696d864683bf14d40ef421f892a0ecc1e282ca843b034c1b4421588b210c4420421387de0d5a0aac2df02a9020e00f80828413150c2c541dd8d121df43f282e31f82086c0ee41ff83fe298a100c547089907fe29b8a5e83fb1bf418341ed81be190a0f2c0371d59077e35d85b083ab0b342a741d3a6920b920e1c0f512ad06ee0d881d4833f027c0518528833b12c4123419781d609f20c9c6a905890646321851c81df1c0c07741838382156a0b8c21504a905be5158411144505a63608fb082ab0a843ca867082a71274514414d804202e2098cbe502d22f7a020c0410261051e05180cf027904e61408af6826f2b1c0f28b0a825f34ec69184111a5904ae64b891f03a60cfa089c33d06de0cf40e79202821f1cfc3274105804600dc05182531309006e00d8af481df1b0c2d740d1834e247a064c3e7090d02ee27880350855009e0138b92811321741868038810700d41e6406980d23ffa03ec709047e0394846407b80f617142e3919480f745542e1915e80d345541fb915880a30a1c8ac402796de10445be401b8a662c0200bc6a511e5001e00380171535001e00384e3004d001e03d801b00d2005c2ef8007002e009c1df807d04362a542988a6f15260144152407d88a637b475081370272140203dc017000e032200dc017152a1aec003801b0bc6005c30e8a548037005c5378007002e01a40c1807b000a009c359886b237621b440687ab0d1a2a4461488c9119a04bc09584e7151a)))) (q (q (ReplayFast.packedGroup 6 0x1242039154801b05740064049887601241be83a702221f6a023c15d008d00ae22f845d22be12e48ad400382ba00040018fff005643740af885f2161011e00092aa805745740ae80031ffe45642668749099245548a9915b07e220ac2ff40118ebe420a006c0010121000e0ed807502c6133403a81db02ca42c40b1811501da05748aa813f094e12ec8a9925d06fa04ec02b9083068610ec8ac400181a6019c000908301f2000c0ae802a8007000484180f91ffe03f48a7801122b6019c88a915903fe00348a38003055e30bc113838f0e5d003603280990586070a001c001210603e47ff806501fa453c008915b00ce44540db91590af61174001867d0ce619fc0718f03042e0a340e9833521fe454404b837312b90006008915b00ce44540db91590af611740ff80e3012a01b423f87ff0ffa200c399876f03d207ac054815d0002011c01e800d22663ffc0bc914f05b602b2036d1590876454c038915901aa10bc21992d922ad019e008915b0006035406983a10206420c8a7807d2162019c3b080a705220a54036914721fe06f410b828d02162672053c0670e6a034c06a83a1210603fc7ff803d00e245640718dd3056e02ac8a99157085e4b62033c07d2162034c06a83a1210603fc7ff801122b607fc97887290bb2058486e84cd22aa019c6cf80f680fb03fc08180710022456c11690ff037a1e6c00180d301aa0e84841809501fe3ffc01e8103229e4564008915b08ba07fc03e82c705864544169914680e313fc8ac801122b611740ff80e3018a420c04a80fb222a03fc0818fff229e019401e807100ce455408284cd21ba02f472390ff00da032c0539151064e1cc205ec03d00ca02543b092b90e521cdc05e85d705b2029a065c0cb00050416008806722aa456c0e080c7899a4372038c0fb222a040c07f80c5210600448ad8105018e01c407bc0f722ad0416071915903fe00448ad845d0aae1e24401848481f7031484191590022456c22e800303fe038c06981db0af606dc08e90dd01f6454c2ab88270f464b4c3b8874d03d642c4082816281f710ec5e48b54818b4564008915b08ba000c07180d301f644542bd80c5023b047c0db815b0aae05740d540c5a2b200448ad80fb222a15ec07c80e321ba058c141876d0e520312082c40902fe3b82036c0030cfa19cc33f8f0305220a540824011a2b200448a9811d00da3ffc7848725254617fc08d411d823a01b608d801122a603e4841804922b210ec2ff87e30e6601b208ec4c90022454c8ac84c522aa035406981630742420c21d820a80234564008845b023713148aa410583a6451a062cfff03fe1764113908301fa1e6a008c00322b2031426284c922aa437408d80111ffe00248fd81048023046c8aa800303fe038c069810101fe453c88a81b300220b24161915f228e1bc419a836c823705743a4815d00063ffc0b090b10232103a082c88d019643fa062d151019e035408291150826453c16380c5210603fc7ff803d00ca025400181ff01c61314264915521ba06fc0088747047e05849cf8c2f2162367c10681190a2a455a082d15103fe038c0da81051ffe04048a782c7098a13248aa90dd002205743a4410581864562062d15901f203ec7ff91150187131408d915480df11648ab406d81f2420c07180a88007000c0619155023a420c082806d22a60404325806b22b2116c21d80c522a207fc071806f208e15dc0a4c1f108fd031607f91150202453c04a81ff22b2038c16381b50e2501be8ac843b06fa07fc27f806f21fe14840a4915680df456421d80ff222a07fc07181bb0686041c08584a700de42c2036c10501fe4454080914f023a420c8ac80c322aa000c07180d500aa1024036842f0866455c1c3825f079243fc25d81b121620654062915e80db0414080914f023a420c8ac80c322aa116c0ff80e300da44cc46a8d6e80db041400181ff01aa034c0678f031e0a102402a84c7099212fc107838900da1a042db80a519060f2c12084d703aa136c2ba81a303dd041608e908322b2030c8aa845b000603540678fff02ae4454209914f02da0412105d15901c6084c0f8c80125e217fa0cbc72904c105b62178003023a420c8ac843322ae10ec5db915282af3ffc08d9158824343fc7209156823b456400180c322aa03e47ff80fb222a046e264828721b9044695185fe81871314001d15901aa034c8ad845d000615ec88a80ff0742040c7ff9083229e030c082c1ff22b2038c79482608187000c033915501a603548ac915b0af644541d09083085e10cc9bf915680cf034c06a915922b615ec88a83a1210604148ab80c301a603548ac857b222a0e848418103229e019c06980d522b215ec88a83a1210603fc7ff845d03fe038c46a83da820b45642bd91150206453c06980d50742420c07f8fff03fe019c14c82b680cf0a4414d8041852a04448994003a2b2456c22e81ff00064554020908300ce445407f81031ffe453c01e80f722ae10cc038819705b225b207bc0ff1ffe00f4081914f22b211740ff80e3018611fc4b687ff185e1ccc1ed8291052a0442061d15901aa10bc21d842d22a5019e04a806b22b207fc0e1806722b211740ff80c31ffe04048a782c3228e096c40087ff25e21ccc07b8d9f22ad03de8ac80e3018a35bc8999211052202b2062c42f0876249c1c391528187) (q (ReplayFast.packedGroup 6 0x456c87f9151013e0e6c01ecf1324b5005686e9155001e455c00690b100063ffc01f80691b3e1f9c9cf91fb0e5e02fc23e4011a2b210bc0079157001244542198431210615648a9400980020024841803d22a600442178e1c8023010486e8011099a0054004908322aa010c034817525c1010e007915707064bc41799158802300448ac857b01ea003c8ab880123cd010600690b1002245642bd80f5001e455c23184830282200201ec0150012420c00891590af6003c8ab8003008e063200ac01122b215ec0079157000600548aa803d22a6011c2038ffe807b00548aa8009210600448ac857b0002010c70e401587da0024841801122b215ec07a800f22ae00041c1803d22a60bcc9788014807b003c8ab8383002245642bd80f508c610c423f880125e20bca00ac80100da3872008d15b098a0054008800900d244ac8414011a2b613148aa800f22ae003400890b0802b13148aa800f22ae003485883ed002313246cf804521b9003e00780092105003e020915900224454007915b0af6117407a842f002a09ea007c11b002244540209159085e003c8a9806521fe025c0d88067009200f4051800101c2075c8a880e9058e453c155814d0511019e1f7845b00d62f42032c049007a028c00081d101c101260209159001e454c1f7845b0022445407a842f22b615ec0a4403da2b2004488a80f5000611bc8ad803d036e15ec0f54045a3fa1d32020d159001e454c0018def1ffe3c2400a8724807b00543b44011a2b2003c8a98003002a1c947848fff030a004200ac00f22a64a8c96185ff002a4552008c0090021003e004800f210500ae5b58080802b131400a915a80134564075800d2162011401e804122aa00ac8a9873d0e92002488a817522ae4374219874d1bfe02a2015c45b00550106075800d216201140018407098a13348ad90dd002a04243a887330e962d54054813322a610bc2538055164500ae21d83ef005500f68ac800d216201140018fff19a6454c01e8065086600248ab403da2b2000c7ff8cd322a603ac0348041098a455c8ad8f330e6a4b4c00ac00d2162000c2668070801f00047a94009870e028c001800100120fb4201840922aa3ffc8ac915d01e2176422d80490e4a200495183d707ba005403d807508e24374264915b001e1d3c88a4009870e003485880030012010426284cd22b643740e0847d0ea247ec399872b0bb23ffc02a873d0e92445426e889f207100268ac80091ffe00f426e8748801303ac033915508b600348588045070e000c004808125721c94393872f25461ccc3cc83d7002a01d486e84c922b601f487f81bd25ae02a427f842f0455003e2bd800e80fb0e1c8aa806701d6000c00690b1008a0204397879908b61c9495183d7002a01d486e81cd0146000403e847101c101f68aa845b00060034858804501d6020439292a307ba01ec8ae4075800600248fd845b111a078c87f915b1a06097a01eced72106019c1c3915508b6000402a808b079210bc00690b100061cf40ba911521ba40e40d9803d0e61019e1c3800d21620fb403480550a0e1cf43a484dd0792420c88a8175085e40e40a190dc808313148ad807508da019c8ea84ff22b2003485880030002117426690dd030611ec03e804080cf0fb42368001085e1124841807d21ba024c033407d801a42c40018001038211f43a882a90e6640e488a4075898a0e1c2368f7880e3368c86e406f880e061404840479e123b4c10a404380060fb42028fff22ba03c403688010e5202140218bf0801b0034271804680db10bc224806f08fd003e07280030bb2003c395835f22b5019e266806880cb17640728cd0807b4a8c96183d7002a4c6a007c0f5000600f42ec87270e561ccc3b780a91e66039c2178120801b003c273800c80933ffc00187290bb20214841879b00874a34430400d801a04fa007c00f001a44ea007c00f22a6003427e91df02fe44547ff8049008501460038ad88093003427e817f1ffe003c09c4043808603b400180810e5e1e648ac80c3107e456a007c00f001a2392020ce1d2105003e08a90dd001a020c0079155008213f48ef817f222a01447ff4041800600047818f0509d21a8c6a98c1d1ffe16dc8ae886107f227d2007c05f001a3c0c782887b070a0f24217800f21fe239401981070232045486e80410b2a2172020c1b9070a000c77883eb18be25a48ab845722b62234285875125522dfc0cd841b06420a3c92d400f801a017c6ec400d89b2456400784db09ba0032007c4dd22b212ec8a9800f094e000c0008a1b1aa63ffc0218f090e4a1c9c961878106120e941d49155002a168405284c5143e13348ad855326364372007c00107de0ff48aa800f1ffd003625d91530252000c21b843b0872420c9708fff07fa28140b38a1c800745640ae80010006445402081f3001a05743af8003222a071c86e815d1ffe0584858804789ae04fa020c0031dca4452006c0470082437400691531ffe058485884bb04b1011e006915302ba00040a74041800644540e3815d000207ca015c0eb11aa02a2006c15d000200341f683fd01223ffa006d083000644540ae800d0056035c739402b80064454015843b01d612043ff873316a900360068fff229e420c023843b0e6a0f6c6b782910081011e8a781971ffd0036841804700a644cc8ae85ab001a) (ReplayFast.packedGroup 6 0x2a01cc7030c9e16240179225006b0ac412688ac805f138c01740338c521a6430d81df0936493a017c7030c8e3d542c485bb1c9619bc3468703244a39cc73b81cb016207b2015c53d087d003e015802f0a8200e401e813d006a1c0c37e802f0072008c0108701000e235c01586d70066201c00c80630a96134c4a582eb0cfa003c09a87150ef64874447822905fe011c5908e91182100f60598454801f49cc00785bc807300bc01a804900f100de5a58b6106a62e5a019c541005e0bf4309802f00920802017c541006a1c0c37e82bb005e0f041d7802b0dae125c01984ad0da6012406d8044805f00d43818019072e00ac37e87010dae014c1e9802f04fe00dc01080230772016c82280630512134c4a58341090e0d2c0038207007900de01c80370cf616740248045805600d42a086fd027a1494624804a806f00bc01c8037079a012417b802b006a1bf436b8541208a04f407e80d50c96044c321821110ad00e601580350dae00cc017805307a6150438186fd05761c0401c82370756017c243804480bf00d436b802b0dfa0a24089403380661842017c02b006a1c0c2a086fd05761b5c1db83b1078612b402f802f0c3e112a02fc03507860ec401586d7272e017c0d0406180f6069202fc0490056150402f813c809300d438186fd0dae012202fc0350dfa2fb2029c0350e0600ac2a086fd0dae014c960805508a20126031854105760122029c0350e02052c029802307860ee402d806100ca0c5c02f4065893a00ac01a86d70da61aa45cf85212089018618b805f098a121a02fcc5f040e464a029c02b006a1c0437e87030a820aec36986c300a619f417b84ad0c2a0c5c064825510c200fa029c541006a1c0c37e82bb00561b5c0a5849d0da6012471081a301b64acc321804b01721142025c80f04b901262b6842309a612b448f403d826a04c446b8ac71016293a01ac54107aa150401a803d0c9e4a34228403d8a821b0c01a802b046a22b492a842109a6241c01e400f800e3dfc01f83171632011c122800e807b08d430a921104661804855803b8d1a4d8201ac035007600f2023c007153900fe0038a4e807b150401a903f2566392c855403b8346027c22540358d8600f401a842300c6134c01d803f00c6241c12b92cb0baa191a01dc02b1f76012c0248541007a00d4031842309a600ac023832109fe10bc22a86471d1e091c01d83b900be01541c8839501c6014c0338061215a42a40328faa80cf43e487b8fd100cb10041328a3e80c3042c0cc92b90e6e02a483e90791f36099403f4053a15e444c87d90811b3a033481c404b805600d40248063008e012c07e8394809700f401a85410d86018c21184d3007e284c36f4049806a15b403140478a82051a022c317040e001c114913c8087114409e804181fa329a01fc6db0cd6480a01ec035007a1484031403d805600d41448219042e018c483803d0d86191c37886ed067e1b6c340403d805600d42118063051208647f584210c9e42ac42b8219042e00842a086c30ada0fcc07e863703b2115201ad045005615047b0813c805715043618347029600ac0ac80350dbe00a401e82c1057202d40fd864c807b00ac2a083470d8600d436f88ad029600f41579044807b00a4335834724320af414580b50736193201ac02b0a821bf438182bb208a0d1c0ac80b51bd20382015c14b068e15043618521084200d4015803d0dbd00ae1a3866b005233f490183f3016a00aa01ec4210296028c01e856d074500f601a8423029614840518541068e00f490a80390a2a4c0a01ec3470582021c05b8285007100d60a584230842148405183470066007c17c81f519fa480c1f983a3016a0b0401a86fd02d500d62a086c3115a423a015c347057a0b0422a82850a2900561228000802749cc725893900c22c8a001c0030b76392c009817b02e22182009c5bf077a1394127800700262ddc5c983ad1e1e2e1c5b7853b0c361aec59c81dd09ce280a001c003081216fa001d26100a6146c00a8003019e036420e92ab0c8639ac360910d0dfa001445684e309b21522001c00300a6140420485b8802b000c02980150a020494325810105d1005602980cf09ce4aaa008cb19030e0032001c4090005003665f91848007139c0014009830e446a001d26102f600d428d805309ca1d7c95580d50492109c3af8007163200542a68b6f048a3242000d1590022031c00180151ffe4574200800d216200fc07880810e4a4b0c0088009222a000423e888d038243fc8ad8473055100560088009222a00040374011802245540049115001e455c00690b10006456400a91e51ffe01a401f80f10055005600491150022071c000857723de4564007915722aa11847ff8069001244540079157001a42c4001803f01e2011c04091530e5e1e6423f842f086615648414011802a004486e800f22ae45540208d9f007a1d445bf860d09fe010c8ad850b21fe002488a81c507da17f40d34043801244540e580010b0e07e201ec00f22ae455486e80110082367c1f6838308c2005400690b1021201ac00491150136000c000847d03c6223478e81af22b643fc8a884152266012c01e84190fde1c341019147087a38ac19c856f24ed00f6000809f0736003c01e4041801a42c4084800f22ae0e0c230800300021f8c3f38b7f23f610640f1888d1e3a))) (q (ReplayFast.packedGroup 6 0x22200fc1ed163217148c34003803a002400b80030b2a351c2ba86c3005d000e02f801f0b76165c00e800d1a7a001c1b5800304aa0c5c62f8010803f017c036401d800a003469e92590ae615e4003829325760da43a28755163200541d1806d0571002600486fd003a15e42b98306803b003469e802d05f5002600484e9062e0024274800d1a7a001c1b584c5090e09540084009803a0c7c006801703ee001c02a8008803b19cc136400d9a7a005c3468347004e007400f800d0ce619f417c85b9062a051410f8ef909f9003669e83470d1a009c006801d008633f40c884771cba003423b84731a7a0d1c3468027003a010c12a801f063e0184015c0071631007e013800d0056007c3468d3d068e007469e804304a90076050801d0062013a015c017047a072c00b802b0b1a07e2015c1cb002e15a41d181f90c96010c624401f803e009c00684e9098a06240158007163201843b281ed189211dc070401f89d2003400f84c909ba0c5c1a388610f36062c11880491bb2402200fc4e9007d003669e92bb000e018c01383471a7a00cc72580030b7616fc33d867d0cde165c0298041008a007c02d84d51e4e04ac27481771632218401b800c80b708941f586d501be37a406840458b2e19bc33d804509aa0894380806680a70d1c1608c3f00b61354022cf2703c100ce013800700ca20b4021804500661c040354045905a08c401383471a7a1a34089804f0cfe19cc33e82f91a86014c2dc814516463f1426a80451e4e4bfc1a0406584620d1c69e868d054e044c33f86730cfa16e4037804f070a1354793834109a2325c2748064809f044c33e8673009e0b12037c3470ba2010c027d01f034101365a58b3916c22e845cb40459a520112013c027000e0d1c00b804f0af2013446390470b4e07f2026c2930e8a15e40278d3d257644b458c801503f9009e346804d0dfa009c037868d009a1bf433e866f00e24b9c28c86f680e319bc1a3867d0f9a11e41b381fc80df15440a98337117d01b67bf806b862e01a60038064807710540fc803a80cf0c5c032c2510001004e1958e9108d60d4c17687d70f661c841ba8377234a485c07981b70025017e2748701062a48ea02ec573064a3a5a02bc57901c1010639f823b0b7d004e00981ac807b004c635403b92fe062c4f7402f893a00ea015c6a925d9004e0038012804f145c03140138026244404a8099117a00ac47588c5005e22dc110829f0f2e48740138304805f236400988bd05be22da015c4db1221004e48884db118a00ac01789110df6004c3458097013623c44758e311036208490e87c721d6234c73b8549119a469410d809c805700ac47c802f805e20743ef890b1d82005c480402f9222004c4788097013638c401e402b9232236400988f100ba2332009c8c50056004c488891911a61bec1a38e8311b2004c48c802311f2244437d869f11d6094c45084e9122100ae48888c5008200ac4758027825a009a015c01311b224644628041025243ac3e1921d0f82008c47c89110df61a7c27988a103ce00bc015890121aa22da009c013012e026c04c88d31216015c3e287df1d82185c48089051c96086c5fe88c480af025c04c88d31d5e2362009c05f12160d1c009891100ae3b6429e88f88027244438083470026186c47140139222026c04c80651d82185c48284e51d06004c4d08ad3049626aa032c02f1222026c04a88510fc2139447188df08f6111202fc3471222015c2a08ed880bb0d4c04b809b0a261efc6a64057a25e19b2020ce9b21d500f626d88ea805f14e4471402789d22282010c4db000e137426b86a709b2001424a831d03ee008464b8041005e1bf40138e83022e02ec35b803c8083007c013c0050dfa3a0c15985268043135c02a81f7063a1a9c24a80dd004e010400e8021000a017402b8d37009e00142bc805e808305cc05d80412241009e347849501ba135c35384d9000a009c2a38168804f01540fb831d017600f4890812f011e4bf4013400986d6002201ec31d03ee001c01e805522410056495801512b1017e1d182c080ab04dc4f7405386360792025c689030206a436582d704361f1c5a082b88073187401c404982324092015c453005501160cf819c80871b142ca868d1a7a00d4064819280670a9c327402f8dfa1b042af402b8a8e0302011cd4f19aa07242b0836900c6377200bc017005e1c0c015401789c2008c003804100461c0c323804509c600bc00b80070b16150c039813f09be00cc0218ad8808b319411582668087433486584011f69010658e8b0108222b9a01ec16f146500d665185ba8067137c00b8023005e1c0c08785bb0b7e165c02a82090791005e2b18565002e00cc38190ab24e6392c01184df09ae2542019c5630ace1c0c1834017804626543468703003a033c26f808d002e001403b85850dbd005e01184e10aca005c181817d000e271c4e889a5139a25143448032804700bc2a286ff005e119c2a2868d0e0600d4725802301de1b7c33a824d0b7a05440214023805e119c01a8e4b0e0615140028043007a010423780b9004600ac99e403d805e1c0c233802b083d00d601784670a8a1c0c01e8045083e003c7aa8035069101163818fec807b00bc233868d0e0603bc7f6841e807309e40aa402f805e1a3438185890c9e00e491282b11cee1b7c38b92950486) (q (ReplayFast.packedGroup 4 0xce00e803191522efc12b8317177e01a200bc017000f001c589401b800e006a017c007040900b6003818e8053001c27c4027800e2dca012c00714d500860038ac6803f001c559401d800e2c8200ac0071509004e0038b1c8023004c077400b8d721a24005801080271604014868b062e1a3411a8edb000e08a2008c77b0d96223c009400b8d0a1b2c3d9877b111e1edc34c858f0ed60cac903835318ba0e2c057810d0c6618c40af803c8013017c028400386a200140254001800e000c0068d3d062e002458c8255002a00041b5821d0dfa1a9c02b800b00ba19ec250849f045e16ea005cd3d001a000c0048001062e001c12a8b19002a0dac353821d00ae073c2bc8cd700421b04005868d1b9e0fac0a284a1024e139c09f4001862e09540008007163200540028e6d030e00448c2801f0b8a461c147847507460ae48b9821b04c60132005c3171a7a005c33f86730cfa3f8c17d85bb0b72046408f8059233e30fc1f582e701be00ea004c317000e000c0068d3d0d1a16549398e4b225a1aa46a3803504360dac0c38e71230646146168025045e022425081230232047c1758f790a5a442485b90e122fe142c5638c4725621eb2001c00d1a7a1a34004801d0006035c06f81d70ada4c64005805f000e061c18b92bb0002461400f8595006a) (ReplayFast.packedGroup 3 0x5f00420024018800b005e00540028001003e000c00e40018002001c30c801280030004004400b801a001c0098619002a011c002802100160072004c047006200541768025004200741a9832d007d000602f8000800b001426b8008800b00fc00480170026003c1118025003600240028010801f0064016801b00120044007801f000a009401c80208033002400d8023003900260048029004e00640098497115e04a401986c9001e119400f8239005610345dd884d243a4d3c00a4009804e00a400780070032007c01f801509b200242fb84c30025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41898 : (runProg 6 (evenMask 217) (s41898,get4 s41898 0) p41898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h87 h90 h91 h96 h104 h107 h108 h116 h117 h118 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s41898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,Z6809,(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4763 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R (R Z5340 u90 90) u96 96),Z1837,Z1837⟩,⟨Z2720,(R Z6022 u116 116),Z2720,Z2720⟩⟩,⟨⟨Z163,Z3875,(R Z6957 u116 116),Z163⟩,⟨Z1047,(R (R (R Z4947 u14 14) u78 78) u90 90),Z1047,Z1047⟩,⟨(R Z2053 u56 56),(R (R Z5438 u91 91) u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2964 121),(R Z6216 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4099 u14 14) u78 78),Z7323,(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5034 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2299,(R Z5627 u96 96),Z2299,Z2299⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6408,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4452 u96 96),(R (R Z7736 u28 28) u104 104),(R u108 Z588 108)⟩,⟨(R u1 Z1668 1),(R Z5172 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5772,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3505,Z6664,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3741,(R Z6839 u28 28),(R u65 Z22 65)⟩,⟨Z875,Z4853,Z875,Z875⟩,⟨Z1899,(R Z5362 u90 90),Z1899,Z1899⟩,⟨(R u62 Z2790 62),Z6052,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3975 u14 14) u78 78),Z7073,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z4966 u14 14) u78 78) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5484 u91 91) u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6276 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4144 u84 84),(R Z7447 u28 28),(R u65 Z428 65)⟩,⟨Z1447,(R (R Z5056 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2336,(R Z5659 u117 117),Z2336,Z2336⟩,⟨Z3339,Z6472,Z3339,Z3339⟩⟩,⟨⟨Z641,Z4531,Z7822,Z641⟩,⟨Z1726,(R Z5202 u90 90),Z1726,Z1726⟩,⟨Z2560,Z5822,Z2560,Z2560⟩,⟨Z3547,Z6720,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,Z6862,(R u1 Z38 1)⟩,⟨Z919,(R (R (R Z4910 u14 14) u78 78) u84 84),Z919,Z919⟩,⟨Z1945,(R Z5391 u90 90),Z1945,Z1945⟩,⟨Z2868,(R Z6096 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4057 u14 14) u78 78) u90 90),(R (R Z7135 u28 28) u116 116),(R u7 Z306 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z4985 u14 14) u78 78) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5517 u96 96) u117 117),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6324,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4296 u90 90),(R Z7547 u104 104),(R Z490 u90 90)⟩,⟨Z1497,(R (R Z5091 u84 84) u91 91),Z1497,Z1497⟩,⟨(R u126 Z2382 126),Z5711,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,(R Z6546 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4676,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5270,Z1756,Z1756⟩,⟨Z2613,Z5852,Z2613,Z2613⟩,⟨Z3591,(R Z6754 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z6889,(R u65 Z71 65)⟩,⟨Z976,(R (R Z4929 u14 14) u78 78),Z976,Z976⟩,⟨(R u7 Z1990 7),(R (R Z5414 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z6150 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4076 u14 14) u78 78),(R Z7248 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1203,(R (R Z5006 u14 14) u78 78),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5576,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3211,Z6368,Z3211,Z3211⟩⟩,⟨⟨Z548,Z4376,Z7598,Z548⟩,⟨Z1574,(R (R Z5125 u84 84) u96 96),Z1574,Z1574⟩,⟨Z2430,Z5742,Z2430,Z2430⟩,⟨Z3445,Z6600,Z3445,Z3445⟩⟩,⟨⟨Z775,(R (R Z4740 u14 14) u78 78),Z775,Z775⟩,⟨(R u107 Z1796 107),(R Z5303 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2663 u116 116),Z5972,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3642,Z6776,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3703,(R Z6813 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z4799 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1859 108),(R (R Z5345 u90 90) u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2729,Z6030,Z2729,Z2729⟩⟩,⟨⟨(R Z188 u84 84),Z3879,(R Z6993 u28 28),(R Z188 u84 84)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z4952 u14 14) u78 78) u91 91),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2083,(R Z5447 u91 91),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6236,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4106 u14 14) u78 78) u117 117),(R Z7353 u28 28),(R u1 Z389 1)⟩,⟨Z1358,(R (R (R Z5038 u14 14) u78 78) u117 117),Z1358,Z1358⟩,⟨Z2308,(R Z5632 u96 96),Z2308,Z2308⟩,⟨Z3319,Z6424,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z592 108),Z4474,(R Z7741 u28 28),(R u108 Z592 108)⟩,⟨(R u65 Z1694 65),(R Z5178 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2493 108),Z5777,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3519,(R (R Z6682 u104 104) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R (R Z6846 u28 28) u116 116),(R u65 Z26 65)⟩,⟨Z882,Z4877,Z882,Z882⟩,⟨(R Z1921 u117 117),(R Z5367 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,Z6066,Z2836,Z2836⟩⟩,⟨⟨(R Z269 u14 14),Z4004,Z7082,(R Z269 u14 14)⟩,⟨Z1104,(R (R Z4971 u14 14) u78 78),Z1104,Z1104⟩,⟨Z2141,(R Z5493 u91 91),Z2141,Z2141⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6294,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,(R (R Z4176 u84 84) u117 117),(R Z7466 u116 116),Z440⟩,⟨(R Z1471 u30 30),(R Z5071 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2345,(R Z5668 u117 117),Z2345,Z2345⟩,⟨Z3353,Z6492,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u78 78),Z4566,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1738,(R Z5214 u91 91),Z1738,Z1738⟩,⟨Z2573,Z5830,Z2573,Z2573⟩,⟨Z3563,Z6733,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R Z6867 u116 116),(R u1 Z42 1)⟩,⟨Z938,(R (R (R Z4915 u14 14) u78 78) u84 84),Z938,Z938⟩,⟨Z1957,(R Z5397 u90 90),Z1957,Z1957⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6110,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4061 u14 14) u78 78) u91 91),(R Z7156 u116 116),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4990 u14 14) u78 78) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5526,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 Z3191 62),Z6338,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z499,(R Z4316 u91 91),Z7569,Z499⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5098 u84 84) u91 91) u117 117),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2396 u78 78),Z5716,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3412,(R Z6558 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),Z4708,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,Z5275,Z1760,Z1760⟩,⟨Z2632,(R Z5859 u117 117),Z2632,Z2632⟩,⟨Z3609,(R Z6759 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,Z6893,(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R (R Z4933 u14 14) u78 78) u117 117),Z983,Z983⟩,⟨(R u7 Z1996 7),(R Z5421 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6174,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4082 u14 14) u78 78),Z7265,(R u7 Z337 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z5011 u14 14) u78 78),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5588 u96 96),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R Z3234 u64 64),Z6376,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4393,(R Z7613 u104 104),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5136 u84 84),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u107 Z2438 107),(R Z5748 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3469,Z6620,Z3469,Z3469⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4745 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1808 107),(R (R Z5313 u90 90) u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2669,Z5988,Z2669,Z2669⟩,⟨Z3649,Z6786,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,Z6818,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4815,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R (R Z5350 u90 90) u96 96),Z1879,Z1879⟩,⟨Z2741,Z6036,Z2741,Z2741⟩⟩,⟨⟨(R Z192 u84 84),Z3883,(R Z7020 u116 116),(R Z192 u84 84)⟩,⟨Z1076,(R (R (R Z4956 u14 14) u78 78) u91 91),Z1076,Z1076⟩,⟨(R u57 Z2102 57),(R Z5462 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3018,Z6248,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4115 u14 14) u78 78),(R Z7401 u28 28),(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2318,(R Z5641 u96 96),Z2318,Z2318⟩,⟨Z3323,(R Z6444 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z618,Z4488,(R (R Z7749 u28 28) u104 104),Z618⟩,⟨(R u65 Z1701 65),(R Z5186 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z5782,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z6708,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z6851 u104 104),(R u65 Z30 65)⟩,⟨Z909,Z4893,Z909,Z909⟩,⟨Z1925,(R Z5372 u90 90),Z1925,Z1925⟩,⟨Z2842,Z6076,Z2842,Z2842⟩⟩,⟨⟨Z285,(R Z4034 u117 117),(R Z7097 u28 28),Z285⟩,⟨Z1113,(R (R (R Z4975 u14 14) u78 78) u117 117),Z1113,Z1113⟩,⟨(R Z2159 u44 44),(R Z5498 u91 91),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6304,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4232,Z7490,(R Z461 u14 14)⟩,⟨Z1476,(R (R Z5080 u84 84) u90 90),Z1476,Z1476⟩,⟨(R u62 Z2351 62),Z5693,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,(R Z6516 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z4582,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z5239 u96 96),Z1744,Z1744⟩,⟨Z2582,Z5837,Z2582,Z2582⟩,⟨Z3569,Z6740,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3808,(R Z6872 u116 116),(R u65 Z63 65)⟩,⟨Z943,(R (R (R Z4920 u14 14) u78 78) u84 84),Z943,Z943⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5402 u90 90),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2938 57),Z6120,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4065 u14 14) u78 78),Z7179,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z4995 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2232 107),Z5559,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3199 126),Z6350,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4330 u91 91),(R Z7588 u28 28),(R Z519 u43 43)⟩,⟨Z1557,(R Z5107 u84 84),Z1557,Z1557⟩,⟨Z2409,Z5730,Z2409,Z2409⟩,⟨Z3424,Z6572,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),Z4732,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,Z5287,Z1764,Z1764⟩,⟨Z2655,Z5930,Z2655,Z2655⟩,⟨Z3615,Z6765,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,Z6898,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2019 71),(R (R Z5427 u91 91) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6188,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4091 u14 14) u78 78),(R (R Z7285 u104 104) u116 116),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R (R Z5016 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2283 108),(R (R Z5604 u96 96) u117 117),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3257,(R Z6384 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u108 Z579 108),Z4416,(R Z7668 u104 104),(R u108 Z579 108)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5150 u84 84),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2443,Z5762,Z2443,Z2443⟩,⟨Z3475,(R Z6634 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z791,(R (R Z4750 u14 14) u78 78),Z791,Z791⟩,⟨Z1821,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1821,Z1821⟩,⟨Z2676,Z5998,Z2676,Z2676⟩,⟨Z3666,Z6793,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z6823,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4837 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z5357 u90 90),Z1894,Z1894⟩,⟨(R u62 Z2777 62),Z6044,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3918,Z7050,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R (R Z4961 u14 14) u78 78) u91 91),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R (R Z5469 u91 91) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6260,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4119 u14 14) u78 78),(R Z7434 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5049 u14 14) u78 78),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2325,(R Z5652 u96 96),Z2325,Z2325⟩,⟨Z3328,(R Z6456 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z624 u14 14),Z4508,(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z624 u14 14)⟩,⟨Z1714,(R Z5197 u90 90),Z1714,Z1714⟩,⟨(R u121 Z2542 121),Z5817,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z6715,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z6856,(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1936,(R (R Z5378 u90 90) u117 117),Z1936,Z1936⟩,⟨(R Z2850 u56 56),(R Z6084 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z7130 u28 28),(R Z294 u78 78)⟩,⟨(R Z1124 u118 118),(R (R (R Z4980 u14 14) u78 78) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2171,(R Z5508 u91 91),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6312 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z481,(R Z4268 u90 90),(R Z7522 u28 28),Z481⟩,⟨Z1487,(R (R Z5086 u84 84) u90 90),Z1487,Z1487⟩,⟨(R u62 Z2362 62),Z5700,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3378,(R Z6536 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),Z4650,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,Z5263,Z1751,Z1751⟩,⟨(R (R Z2607 u116 116) u118 118),Z5842,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3575,Z6745,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3822,Z6885,(R u65 Z67 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R (R Z4924 u14 14) u78 78) u96 96),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u7 Z1981 7),(R Z5407 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),Z6136,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4071 u14 14) u78 78) u96 96),Z7195,(R u71 Z326 71)⟩,⟨Z1183,(R (R Z5000 u14 14) u78 78),Z1183,Z1183⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5565,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3205 126),Z6360,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4364 u91 91),(R (R Z7592 u28 28) u104 104),(R u107 Z532 107)⟩,⟨Z1566,(R (R Z5117 u84 84) u96 96),Z1566,Z1566⟩,⟨Z2425,Z5736,Z2425,Z2425⟩,⟨Z3430,(R Z6584 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z754,(R (R (R Z4736 u14 14) u78 78) u91 91),Z754,Z754⟩,⟨Z1788,Z5293,Z1788,Z1788⟩,⟨Z2659,Z5962,Z2659,Z2659⟩,⟨Z3620,Z6771,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z6932,Z159⟩,⟨Z1032,(R (R (R Z4942 u14 14) u78 78) u90 90),Z1032,Z1032⟩,⟨Z2035,(R (R Z5432 u91 91) u96 96),Z2035,Z2035⟩,⟨(R u121 Z2960 121),Z6200,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4095 u14 14) u78 78),(R Z7315 u104 104),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R (R Z5029 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2287 108),(R Z5612 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3263,(R Z6396 u116 116),Z3263,Z3263⟩⟩,⟨⟨Z584,(R Z4428 u96 96),(R Z7716 u116 116),Z584⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5165 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2458,Z5767,Z2458,Z2458⟩,⟨Z3495,(R Z6648 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4758 u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1828,(R Z5332 u90 90),Z1828,Z1828⟩,⟨Z2686,(R Z6010 u104 104),Z2686,Z2686⟩,⟨Z3675,Z6799,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,Z6810,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4766 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1846 108),(R (R Z5341 u90 90) u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2722,(R Z6024 u116 116),Z2722,Z2722⟩⟩,⟨⟨Z164,Z3876,(R Z6961 u28 28),Z164⟩,⟨Z1049,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z1049,Z1049⟩,⟨(R Z2054 u56 56),(R (R (R Z5439 u91 91) u96 96) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6224,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4100 u14 14) u78 78),Z7325,(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),(R (R Z5035 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2300,(R (R Z5628 u96 96) u117 117),Z2300,Z2300⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6410 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z589,(R Z4464 u96 96),(R Z7738 u28 28),Z589⟩,⟨(R u1 Z1672 1),(R Z5173 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5773,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3506,(R Z6668 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3750,(R Z6840 u28 28),(R u65 Z23 65)⟩,⟨Z877,Z4857,Z877,Z877⟩,⟨Z1902,(R Z5363 u90 90),Z1902,Z1902⟩,⟨(R u62 Z2792 62),Z6056,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3976 u14 14) u78 78),Z7075,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z4967 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5486 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6284,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4148 u84 84),(R (R Z7448 u28 28) u104 104),(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5060 u84 84) u96 96),Z1461,Z1461⟩,⟨Z2339,Z5661,Z2339,Z2339⟩,⟨Z3341,(R Z6476 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z644,Z4536,(R Z7830 u116 116),Z644⟩,⟨Z1729,(R (R Z5204 u90 90) u117 117),Z1729,Z1729⟩,⟨Z2567,(R Z5824 u117 117),Z2567,Z2567⟩,⟨Z3548,Z6722,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,Z6863,(R u1 Z39 1)⟩,⟨Z924,(R (R (R Z4911 u14 14) u78 78) u84 84),Z924,Z924⟩,⟨Z1946,(R Z5392 u90 90),Z1946,Z1946⟩,⟨(R (R Z2877 u87 87) u117 117),Z6098,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4058 u14 14) u78 78) u90 90),Z7145,(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z4986 u14 14) u78 78) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5519 u96 96),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6328,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4300 u90 90) u117 117),(R Z7550 u116 116),(R (R Z491 u78 78) u90 90)⟩,⟨Z1498,(R (R Z5092 u84 84) u91 91),Z1498,Z1498⟩,⟨(R u126 Z2386 126),Z5712,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z6548 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4688,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z5271,Z1757,Z1757⟩,⟨Z2619,Z5855,Z2619,Z2619⟩,⟨Z3593,Z6755,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z6890,Z88⟩,⟨Z977,(R (R Z4930 u14 14) u78 78),Z977,Z977⟩,⟨(R u7 Z1992 7),(R Z5417 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),(R Z6152 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R (R Z4079 u14 14) u78 78),(R (R Z7255 u28 28) u116 116),Z334⟩,⟨(R Z1205 u56 56),(R (R Z5007 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5580,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3231,Z6370,Z3231,Z3231⟩⟩,⟨⟨Z551,Z4380,Z7599,Z551⟩,⟨Z1577,(R (R Z5126 u84 84) u96 96),Z1577,Z1577⟩,⟨(R u107 Z2432 107),(R Z5743 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3446,Z6604,Z3446,Z3446⟩⟩,⟨⟨Z776,(R (R Z4741 u14 14) u78 78),Z776,Z776⟩,⟨Z1797,Z5305,Z1797,Z1797⟩,⟨(R Z2664 u116 116),Z5976,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3644,(R Z6777 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,Z6815,(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R Z4800 u91 91) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5346 u90 90) u96 96),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2732,Z6031,Z2732,Z2732⟩⟩,⟨⟨Z189,Z3880,(R Z6995 u28 28),Z189⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R (R Z4953 u14 14) u78 78) u91 91) u96 96),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5453 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6238,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4107 u14 14) u78 78) u117 117),Z7364,(R u1 Z392 1)⟩,⟨Z1359,(R (R Z5040 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2310,(R Z5637 u96 96),Z2310,Z2310⟩,⟨Z3320,Z6428,Z3320,Z3320⟩⟩,⟨⟨Z593,Z4476,(R Z7742 u28 28),Z593⟩,⟨(R u65 Z1695 65),(R Z5181 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2504 u104 104),Z5778,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3521,(R (R Z6684 u104 104) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z6848,(R u65 Z27 65)⟩,⟨Z884,Z4881,Z884,Z884⟩,⟨(R Z1922 u117 117),(R Z5368 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2837,Z6068,Z2837,Z2837⟩⟩,⟨⟨Z270,Z4006,(R Z7085 u28 28),Z270⟩,⟨Z1105,(R (R Z4972 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2143,(R Z5494 u91 91),Z2143,Z2143⟩,⟨Z3071,Z6296,Z3071,Z3071⟩⟩,⟨⟨Z450,(R Z4184 u84 84),(R Z7469 u104 104),Z450⟩,⟨(R Z1472 u30 30),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2346,Z5671,Z2346,Z2346⟩,⟨Z3355,Z6500,Z3355,Z3355⟩⟩,⟨⟨(R Z650 u78 78),Z4567,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1739,(R Z5216 u91 91),Z1739,Z1739⟩,⟨Z2576,Z5831,Z2576,Z2576⟩,⟨Z3564,Z6734,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,Z6868,(R u1 Z43 1)⟩,⟨Z940,(R (R (R Z4916 u14 14) u78 78) u84 84),Z940,Z940⟩,⟨Z1959,(R Z5398 u90 90),Z1959,Z1959⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6112,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4062 u14 14) u78 78) u91 91),(R Z7158 u104 104),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z4991 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5531,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6340,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4319 u91 91) u96 96),Z7572,Z514⟩,⟨Z1553,(R (R Z5100 u84 84) u91 91),Z1553,Z1553⟩,⟨Z2401,Z5725,Z2401,Z2401⟩,⟨Z3413,(R Z6560 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),(R Z4714 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,Z5276,Z1761,Z1761⟩,⟨Z2635,Z5862,Z2635,Z2635⟩,⟨Z3610,Z6761,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,Z6894,(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R (R Z4935 u14 14) u78 78),Z986,Z986⟩,⟨(R u7 Z1997 7),(R Z5423 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6176,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4083 u14 14) u78 78),(R Z7273 u104 104),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5013 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u108 Z2279 108),(R Z5591 u96 96),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3235 u64 64),Z6378,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z575,Z4404,(R Z7616 u116 116),Z575⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5140 u84 84),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u107 Z2439 107),(R Z5749 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3470,(R Z6622 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4746 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1814,(R (R Z5320 u90 90) u91 91),Z1814,Z1814⟩,⟨Z2670,(R Z5990 u28 28),Z2670,Z2670⟩,⟨Z3651,(R Z6788 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z6820,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4818,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R (R Z5351 u90 90) u96 96),Z1885,Z1885⟩,⟨Z2743,Z6038,Z2743,Z2743⟩⟩,⟨⟨Z194,Z3885,(R (R Z7029 u104 104) u116 116),Z194⟩,⟨Z1077,(R (R (R Z4958 u14 14) u78 78) u91 91),Z1077,Z1077⟩,⟨(R Z2105 u43 43),(R Z5463 u91 91),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3019 57),Z6252,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4116 u14 14) u78 78),(R Z7409 u116 116),(R u1 Z405 1)⟩,⟨(R Z1365 u28 28),(R (R Z5045 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2319,(R Z5642 u96 96),Z2319,Z2319⟩,⟨Z3324,Z6448,Z3324,Z3324⟩⟩,⟨⟨(R Z620 u14 14),Z4496,(R (R Z7752 u28 28) u116 116),(R Z620 u14 14)⟩,⟨(R u65 Z1703 65),(R (R Z5188 u84 84) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z5784 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,(R Z6712 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,Z6853,(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4899 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R Z5375 u90 90),Z1928,Z1928⟩,⟨Z2843,Z6078,Z2843,Z2843⟩⟩,⟨⟨Z286,Z4042,Z7104,Z286⟩,⟨Z1114,(R (R Z4977 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z2160 u44 44),(R Z5502 u91 91),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6308,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4236,(R Z7491 u28 28),(R Z462 u14 14)⟩,⟨Z1479,(R (R Z5081 u84 84) u90 90),Z1479,Z1479⟩,⟨(R u62 Z2354 62),(R Z5694 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3373,(R Z6528 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),Z4624,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5247,Z1746,Z1746⟩,⟨Z2584,Z5838,Z2584,Z2584⟩,⟨Z3570,Z6741,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3809,(R (R Z6876 u104 104) u116 116),(R u65 Z64 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z4921 u14 14) u78 78) u90 90),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R Z1975 u118 118),(R Z5403 u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),Z6124,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4067 u14 14) u78 78),Z7185,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z4996 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2233 107),Z5560,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3200 126),Z6352,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z520,(R Z4340 u91 91),(R Z7589 u28 28),Z520⟩,⟨Z1560,(R Z5108 u84 84),Z1560,Z1560⟩,⟨Z2411,Z5731,Z2411,Z2411⟩,⟨Z3425,Z6576,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5290,Z1765,Z1765⟩,⟨Z2656,Z5956,Z2656,Z2656⟩,⟨Z3616,Z6766,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R Z6899 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z995 u28 28),(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2021 71),(R Z5429 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6192,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4092 u14 14) u78 78),(R Z7290 u116 116),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2284 108),(R Z5609 u96 96),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3258,Z6390,Z3258,Z3258⟩⟩,⟨⟨Z580,Z4420,(R Z7688 u28 28),Z580⟩,⟨Z1614,(R Z5151 u84 84),Z1614,Z1614⟩,⟨(R u107 Z2446 107),Z5763,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3488,(R Z6636 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4753 u84 84) u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1822,(R (R Z5325 u90 90) u91 91),Z1822,Z1822⟩,⟨Z2680,Z6002,Z2680,Z2680⟩,⟨Z3668,Z6794,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z6824 u104 104),(R u65 Z19 65)⟩,⟨Z864,Z4842,Z864,Z864⟩,⟨Z1895,(R Z5358 u90 90),Z1895,Z1895⟩,⟨(R u62 Z2780 62),Z6046,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3947,(R Z7051 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z5471 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z6264,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4124 u84 84),(R Z7444 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5050 u14 14) u78 78),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2326,Z5653,Z2326,Z2326⟩,⟨Z3331,Z6460,Z3331,Z3331⟩⟩,⟨⟨Z625,Z4514,(R (R Z7768 u28 28) u116 116),Z625⟩,⟨Z1715,(R Z5198 u90 90),Z1715,Z1715⟩,⟨(R u121 Z2547 121),Z5818,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,Z6717,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z6857,Z35⟩,⟨(R Z915 u90 90),(R (R (R Z4907 u14 14) u78 78) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R Z5380 u90 90),Z1937,Z1937⟩,⟨(R u120 Z2856 120),Z6090,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4053 u14 14) u78 78),(R Z7131 u28 28),(R Z295 u78 78)⟩,⟨(R Z1125 u118 118),(R (R (R Z4981 u14 14) u78 78) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z2177 108),(R Z5509 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6314,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4274 u90 90),(R Z7528 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1490,(R (R Z5087 u84 84) u90 90),Z1490,Z1490⟩,⟨(R u62 Z2365 62),(R Z5703 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,(R Z6538 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z4654,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R Z5264 u117 117),Z1752,Z1752⟩,⟨(R (R Z2608 u116 116) u118 118),Z5845,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3578,(R Z6746 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z6886,(R u65 Z68 65)⟩,⟨Z971,(R (R Z4925 u14 14) u78 78),Z971,Z971⟩,⟨(R u7 Z1984 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),Z6139,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4072 u14 14) u78 78) u96 96),(R Z7200 u116 116),(R u71 Z327 71)⟩,⟨Z1184,(R (R Z5001 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5566,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3206 126),(R Z6362 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4367 u91 91),(R Z7594 u28 28),(R Z540 u91 91)⟩,⟨Z1568,(R (R Z5119 u84 84) u96 96),Z1568,Z1568⟩,⟨(R Z2426 u43 43),Z5737,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3437,Z6590,Z3437,Z3437⟩⟩,⟨⟨Z758,(R (R Z4737 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1789 u43 43),Z5296,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2660 u116 116),Z5964,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3632,Z6772,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z160,Z3868,(R Z6936 u28 28),Z160⟩,⟨Z1038,(R (R (R Z4944 u14 14) u78 78) u90 90),Z1038,Z1038⟩,⟨Z2041,(R (R Z5435 u91 91) u96 96),Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6204,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4096 u14 14) u78 78),(R Z7318 u116 116),(R u71 Z362 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5030 u14 14) u78 78),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u108 Z2288 108),(R (R Z5613 u96 96) u117 117),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 Z3291 126),Z6398,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4432 u96 96),(R (R Z7725 u104 104) u116 116),(R u108 Z585 108)⟩,⟨Z1659,(R (R Z5168 u84 84) u117 117),Z1659,Z1659⟩,⟨Z2463,Z5768,Z2463,Z2463⟩,⟨Z3498,Z6652,Z3498,Z3498⟩⟩,⟨⟨(R Z809 u96 96),(R Z4760 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1830,(R Z5333 u90 90),Z1830,Z1830⟩,⟨(R Z2687 u56 56),(R Z6012 u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3677,(R Z6801 u104 104),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,Z6811,(R u1 Z5 1)⟩,⟨(R u1 Z821 1),(R Z4787 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1848,(R (R Z5342 u90 90) u96 96),Z1848,Z1848⟩,⟨Z2723,Z6028,Z2723,Z2723⟩⟩,⟨⟨Z166,Z3877,(R Z6966 u104 104),Z166⟩,⟨Z1054,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1054,Z1054⟩,⟨(R Z2055 u56 56),(R (R Z5441 u91 91) u96 96),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6228 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4103 u14 14) u78 78),Z7326,(R Z386 u104 104)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5036 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2302,(R Z5630 u96 96),Z2302,Z2302⟩,⟨Z3317,(R Z6412 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z590 108),(R Z4467 u96 96),(R (R Z7739 u28 28) u116 116),(R u108 Z590 108)⟩,⟨(R u65 Z1689 65),(R (R Z5174 u84 84) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2481 108),Z5774,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3512,Z6672,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3752,(R Z6841 u28 28),(R u65 Z24 65)⟩,⟨Z878,Z4858,Z878,Z878⟩,⟨Z1919,(R Z5365 u90 90),Z1919,Z1919⟩,⟨(R Z2795 u56 56),Z6060,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z247,(R Z3978 u84 84),Z7079,Z247⟩,⟨(R Z1102 u30 30),(R (R Z4968 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5487 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),(R Z6288 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4170 u84 84),(R (R Z7451 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R Z5062 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2342,Z5662,Z2342,Z2342⟩,⟨Z3351,Z6484,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u78 78),Z4548,(R (R Z7846 u104 104) u116 116),(R Z646 u78 78)⟩,⟨Z1734,(R Z5206 u90 90),Z1734,Z1734⟩,⟨Z2570,Z5826,Z2570,Z2570⟩,⟨Z3550,(R Z6726 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R Z6864 u104 104),(R u1 Z40 1)⟩,⟨Z926,(R (R (R Z4913 u14 14) u78 78) u84 84),Z926,Z926⟩,⟨Z1948,(R (R Z5393 u90 90) u117 117),Z1948,Z1948⟩,⟨(R u120 Z2913 120),Z6100,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7150 u116 116),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z4987 u14 14) u78 78) u96 96) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5524,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6330 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4308 u90 90),(R (R Z7559 u104 104) u116 116),(R (R Z492 u78 78) u90 90)⟩,⟨Z1499,(R (R Z5094 u84 84) u91 91),Z1499,Z1499⟩,⟨(R u126 Z2388 126),(R Z5713 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,(R (R Z6550 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R Z4696 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z5272,Z1758,Z1758⟩,⟨Z2620,Z5856,Z2620,Z2620⟩,⟨Z3594,Z6757,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R Z6891 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R (R Z4931 u14 14) u78 78),Z980,Z980⟩,⟨(R u7 Z1993 7),(R Z5419 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z6158,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4080 u14 14) u78 78),Z7259,(R u7 Z335 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5008 u14 14) u78 78) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5583 u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3232 u64 64),Z6372,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z557,Z4390,Z7602,Z557⟩,⟨Z1579,(R Z5132 u84 84),Z1579,Z1579⟩,⟨(R u107 Z2433 107),Z5745,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3447,(R Z6610 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z777,(R (R Z4743 u14 14) u78 78),Z777,Z777⟩,⟨(R u107 Z1799 107),(R Z5308 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2665,Z5980,Z2665,Z2665⟩,⟨Z3645,Z6780,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R Z6816 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4812 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5347 u90 90) u96 96),Z1871,Z1871⟩,⟨Z2735,Z6032,Z2735,Z2735⟩⟩,⟨⟨(R Z190 u84 84),Z3881,(R (R Z6996 u28 28) u104 104),(R Z190 u84 84)⟩,⟨(R Z1074 u117 117),(R (R (R Z4954 u14 14) u78 78) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2091 57),(R Z5456 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6240,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4108 u14 14) u78 78) u117 117),Z7367,(R u1 Z396 1)⟩,⟨Z1360,(R (R Z5041 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2313,(R Z5638 u96 96),Z2313,Z2313⟩,⟨Z3321,(R Z6432 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z599,Z4484,(R (R Z7743 u28 28) u104 104),Z599⟩,⟨(R u65 Z1698 65),(R Z5182 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z5779 u117 117),Z2507,Z2507⟩,⟨Z3522,(R Z6688 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,Z6849,(R u65 Z28 65)⟩,⟨Z887,Z4882,Z887,Z887⟩,⟨(R Z1923 u117 117),(R (R Z5369 u90 90) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,Z6070,Z2839,Z2839⟩⟩,⟨⟨(R Z271 u14 14),Z4026,(R Z7090 u104 104),(R Z271 u14 14)⟩,⟨Z1107,(R (R Z4973 u14 14) u78 78),Z1107,Z1107⟩,⟨Z2154,(R (R Z5495 u91 91) u117 117),Z2154,Z2154⟩,⟨(R (R Z3092 u44 44) u64 64),Z6298,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z456,(R Z4188 u84 84),(R Z7472 u116 116),Z456⟩,⟨Z1474,(R (R Z5076 u84 84) u90 90),Z1474,Z1474⟩,⟨Z2347,Z5685,Z2347,Z2347⟩,⟨Z3357,Z6508,Z3357,Z3357⟩⟩,⟨⟨Z651,Z4570,Z651,Z651⟩,⟨Z1741,(R (R Z5218 u91 91) u117 117),Z1741,Z1741⟩,⟨Z2579,(R Z5833 u117 117),Z2579,Z2579⟩,⟨Z3566,Z6735,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,(R Z6869 u104 104),(R u1 Z45 1)⟩,⟨Z941,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z941,Z941⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5399 u90 90) u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6114,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4063 u14 14) u78 78) u91 91),(R Z7161 u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z4992 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5534,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3195 126),(R Z6344 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4324 u91 91),Z7575,(R Z515 u43 43)⟩,⟨Z1554,(R (R Z5101 u84 84) u91 91),Z1554,Z1554⟩,⟨Z2403,Z5726,Z2403,Z2403⟩,⟨Z3415,(R (R Z6562 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),(R Z4716 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z5285,Z1762,Z1762⟩,⟨Z2637,(R Z5871 u117 117),Z2637,Z2637⟩,⟨Z3613,(R Z6762 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,Z6895,(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R (R Z4936 u14 14) u78 78),Z989,Z989⟩,⟨(R u71 Z2016 71),(R Z5424 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2954 121),Z6180,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4084 u14 14) u78 78),Z7275,(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R (R Z5014 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2280 108),(R Z5597 u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3254,Z6380,Z3254,Z3254⟩⟩,⟨⟨Z577,(R Z4405 u117 117),Z7622,Z577⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5142 u84 84),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u107 Z2440 107),Z5752,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3471,Z6628,Z3471,Z3471⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z4747 u14 14) u78 78) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1818,(R (R Z5321 u90 90) u91 91),Z1818,Z1818⟩,⟨Z2674,(R Z5992 u28 28),Z2674,Z2674⟩,⟨Z3663,Z6790,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,Z6821,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4825,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z5353 u90 90),Z1888,Z1888⟩,⟨Z2744,Z6040,Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R Z7043 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R (R Z4959 u14 14) u78 78) u91 91),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5467 u91 91),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),(R Z6254 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4117 u14 14) u78 78),(R Z7413 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R Z5046 u14 14) u78 78),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2320,(R Z5646 u96 96),Z2320,Z2320⟩,⟨Z3325,Z6452,Z3325,Z3325⟩⟩,⟨⟨(R Z621 u14 14),(R Z4498 u117 117),(R Z7753 u28 28),(R Z621 u14 14)⟩,⟨(R u65 Z1704 65),(R (R Z5189 u84 84) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z5785 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z6713,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z6854 u116 116),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R Z5376 u90 90),Z1931,Z1931⟩,⟨(R Z2848 u56 56),Z6080,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z289,Z4046,(R Z7118 u28 28),Z289⟩,⟨Z1116,(R (R Z4978 u14 14) u78 78),Z1116,Z1116⟩,⟨Z2161,(R (R Z5504 u91 91) u117 117),Z2161,Z2161⟩,⟨(R Z3119 u116 116),(R Z6310 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z463 u14 14),Z4248,(R Z7496 u104 104),(R Z463 u14 14)⟩,⟨Z1484,(R (R Z5083 u84 84) u90 90),Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z5696,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3375,Z6532,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),Z4646,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,Z5252,Z1749,Z1749⟩,⟨Z2585,(R Z5839 u117 117),Z2585,Z2585⟩,⟨Z3572,Z6742,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R Z6881 u116 116),(R u65 Z65 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z4922 u14 14) u78 78) u91 91),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5404 u90 90) u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2940 57),(R Z6130 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4068 u14 14) u78 78),Z7189,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z4997 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2241 107),Z5561,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3202 126),Z6354,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4352 u91 91),(R Z7590 u28 28),(R u107 Z523 107)⟩,⟨Z1563,(R (R Z5111 u84 84) u117 117),Z1563,Z1563⟩,⟨Z2415,Z5732,Z2415,Z2415⟩,⟨Z3427,Z6580,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4734 u14 14) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,Z5291,Z1768,Z1768⟩,⟨Z2657,Z5958,Z2657,Z2657⟩,⟨Z3618,Z6767,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z6900,Z141⟩,⟨(R Z996 u28 28),(R (R (R Z4940 u14 14) u78 78) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2022 71),(R Z5430 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),(R Z6194 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4093 u14 14) u78 78),(R Z7297 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5019 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2285 108),(R Z5610 u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3259,Z6392,Z3259,Z3259⟩⟩,⟨⟨(R u108 Z581 108),(R Z4422 u96 96),(R (R Z7695 u28 28) u116 116),(R u108 Z581 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5153 u84 84) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z5764 u117 117),Z2451,Z2451⟩,⟨Z3489,Z6644,Z3489,Z3489⟩⟩,⟨⟨(R Z806 u78 78),(R Z4756 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1824,(R (R Z5326 u90 90) u91 91),Z1824,Z1824⟩,⟨Z2681,Z6004,Z2681,Z2681⟩,⟨Z3670,Z6795,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z6826,(R u65 Z20 65)⟩,⟨Z866,Z4847,Z866,Z866⟩,⟨Z1897,(R (R Z5359 u90 90) u117 117),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6048,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3973 u14 14) u78 78),Z7069,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1089,(R (R (R Z4964 u14 14) u78 78) u91 91),Z1089,Z1089⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5472 u91 91),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),Z6268,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4131 u84 84) u91 91),(R Z7445 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z5052 u14 14) u78 78) u117 117),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨Z2330,Z5655,Z2330,Z2330⟩,⟨Z3333,Z6464,Z3333,Z3333⟩⟩,⟨⟨Z637,Z4524,(R Z7777 u104 104),Z637⟩,⟨Z1723,(R Z5200 u90 90),Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z5819 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z6718,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z6858 u104 104),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1940,(R Z5381 u90 90),Z1940,Z1940⟩,⟨(R u120 Z2857 120),Z6092,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z296,(R (R Z4055 u14 14) u78 78),(R (R Z7132 u28 28) u104 104),Z296⟩,⟨(R Z1126 u118 118),(R (R (R Z4983 u14 14) u78 78) u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2187,(R Z5513 u96 96),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6316,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4286 u90 90),(R (R Z7529 u28 28) u116 116),(R Z488 u78 78)⟩,⟨Z1495,(R (R Z5088 u84 84) u91 91),Z1495,Z1495⟩,⟨(R u126 Z2377 126),Z5709,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z6542 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4658 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,Z5266,Z1754,Z1754⟩,⟨(R Z2611 u118 118),(R Z5848 u117 117),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3579,Z6751,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,Z6887,(R u65 Z69 65)⟩,⟨Z973,(R (R Z4926 u14 14) u78 78),Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z5410 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6144,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4074 u14 14) u78 78),(R Z7217 u28 28),(R u71 Z329 71)⟩,⟨Z1187,(R (R Z5002 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5568 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3209 126),(R Z6364 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z546,(R Z4371 u96 96),(R (R Z7595 u28 28) u116 116),Z546⟩,⟨Z1569,(R (R Z5121 u84 84) u96 96),Z1569,Z1569⟩,⟨(R Z2427 u43 43),(R Z5739 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3441,Z6592,Z3441,Z3441⟩⟩,⟨⟨Z764,(R (R (R Z4738 u14 14) u78 78) u96 96),Z764,Z764⟩,⟨(R Z1790 u43 43),(R Z5299 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2661 u116 116),Z5968,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3633,Z6773,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,Z3873,Z6946,Z161⟩,⟨Z1044,(R (R (R Z4945 u14 14) u78 78) u90 90),Z1044,Z1044⟩,⟨Z2048,(R (R Z5436 u91 91) u96 96),Z2048,Z2048⟩,⟨(R u121 Z2962 121),Z6208,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4097 u14 14) u78 78),Z7320,(R u71 Z363 71)⟩,⟨Z1296,(R (R Z5031 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u108 Z2294 108),(R Z5615 u96 96),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6400,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z586,(R Z4440 u96 96),(R Z7734 u28 28),Z586⟩,⟨(R u1 Z1663 1),(R Z5170 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5769,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3501,(R Z6654 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4761 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1831,(R (R Z5336 u90 90) u117 117),Z1831,Z1831⟩,⟨(R Z2689 u56 56),Z6018,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3689,Z6806,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,Z6812,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4788 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1853 108),(R (R Z5344 u90 90) u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2726,Z6029,Z2726,Z2726⟩⟩,⟨⟨Z180,Z3878,(R Z6992 u28 28),Z180⟩,⟨(R Z1070 u87 87),(R (R (R Z4951 u14 14) u78 78) u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2056 u56 56),(R Z5444 u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6232,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4104 u14 14) u78 78),Z7329,Z387⟩,⟨Z1352,(R (R Z5037 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2304,(R Z5631 u96 96),Z2304,Z2304⟩,⟨Z3318,Z6416,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z591 108),Z4472,(R Z7740 u28 28),(R u108 Z591 108)⟩,⟨(R u65 Z1692 65),(R Z5176 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2487 108),(R Z5775 u117 117),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3517,(R Z6680 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,(R (R Z6843 u28 28) u104 104),(R u65 Z25 65)⟩,⟨Z879,Z4867,Z879,Z879⟩,⟨(R Z1920 u117 117),(R Z5366 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R Z6062 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z268 u14 14),Z4002,(R Z7080 u116 116),(R Z268 u14 14)⟩,⟨Z1103,(R (R Z4969 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2136,(R Z5492 u91 91),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6292,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z436,(R Z4172 u84 84),Z7461,Z436⟩,⟨(R Z1470 u30 30),(R Z5066 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2344,Z5666,Z2344,Z2344⟩,⟨Z3352,(R Z6488 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z647 u78 78),Z4552,(R (R Z7848 u104 104) u116 116),(R Z647 u78 78)⟩,⟨Z1735,(R Z5207 u90 90),Z1735,Z1735⟩,⟨Z2572,Z5827,Z2572,Z2572⟩,⟨Z3551,(R Z6729 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z6866,(R u1 Z41 1)⟩,⟨Z935,(R (R (R Z4914 u14 14) u78 78) u84 84),Z935,Z935⟩,⟨Z1949,(R Z5395 u90 90),Z1949,Z1949⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6104,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7153 u104 104),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5525,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 Z3181 62),(R Z6332 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,(R Z4312 u90 90),(R Z7568 u28 28),Z493⟩,⟨(R u126 Z1535 126),(R (R Z5096 u84 84) u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z5715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,(R (R Z6552 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z4704,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,(R Z5273 u117 117),Z1759,Z1759⟩,⟨Z2623,(R Z5858 u117 117),Z2623,Z2623⟩,⟨Z3596,Z6758,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z6892,(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R Z4932 u14 14) u78 78),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z5420 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),Z6172,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4081 u14 14) u78 78),Z7262,(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),(R (R Z5010 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5586,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R Z3233 u64 64),Z6374,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4392,Z7612,(R (R Z569 u28 28) u44 44)⟩,⟨Z1595,(R Z5133 u84 84),Z1595,Z1595⟩,⟨(R u107 Z2434 107),Z5746,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3449,(R Z6612 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z778,(R (R Z4744 u14 14) u78 78),Z778,Z778⟩,⟨(R u107 Z1805 107),(R Z5309 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2668,Z5984,Z2668,Z2668⟩,⟨Z3647,(R Z6783 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z6817,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z4813 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1877,(R (R (R Z5348 u90 90) u96 96) u117 117),Z1877,Z1877⟩,⟨Z2740,Z6034,Z2740,Z2740⟩⟩,⟨⟨(R Z191 u84 84),Z3882,(R Z7017 u104 104),(R Z191 u84 84)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z4955 u14 14) u78 78) u91 91),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u57 Z2100 57),(R (R Z5460 u91 91) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6244,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4114 u14 14) u78 78),(R Z7378 u104 104),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R (R Z5042 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2316,(R (R Z5639 u96 96) u117 117),Z2316,Z2316⟩,⟨Z3322,Z6440,Z3322,Z3322⟩⟩,⟨⟨Z615,Z4486,(R (R Z7746 u28 28) u116 116),Z615⟩,⟨(R u65 Z1700 65),(R Z5185 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z5781,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z6704 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z6850,(R u65 Z29 65)⟩,⟨Z897,Z4889,Z897,Z897⟩,⟨Z1924,(R Z5371 u90 90),Z1924,Z1924⟩,⟨Z2840,Z6074,Z2840,Z2840⟩⟩,⟨⟨(R Z272 u14 14),Z4030,(R Z7093 u116 116),(R Z272 u14 14)⟩,⟨Z1108,(R (R Z4974 u14 14) u78 78),Z1108,Z1108⟩,⟨(R Z2157 u44 44),(R Z5497 u91 91),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6300,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z460,Z4208,(R (R Z7481 u104 104) u116 116),Z460⟩,⟨Z1475,(R (R Z5078 u84 84) u90 90),Z1475,Z1475⟩,⟨Z2348,Z5686,Z2348,Z2348⟩,⟨Z3359,Z6512,Z3359,Z3359⟩⟩,⟨⟨Z705,(R Z4574 u117 117),Z705,Z705⟩,⟨Z1743,(R Z5236 u96 96),Z1743,Z1743⟩,⟨Z2581,(R Z5834 u117 117),Z2581,Z2581⟩,⟨Z3568,(R Z6738 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,Z6871,(R u65 Z62 65)⟩,⟨Z942,(R (R (R Z4919 u14 14) u78 78) u84 84),Z942,Z942⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5401 u90 90),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6118,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4064 u14 14) u78 78) u91 91),(R (R Z7165 u104 104) u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z4994 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2226 107),Z5536,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3198 126),Z6348,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4328 u91 91),(R Z7578 u28 28),(R Z518 u43 43)⟩,⟨Z1556,(R (R Z5102 u84 84) u96 96),Z1556,Z1556⟩,⟨Z2404,(R Z5728 u117 117),Z2404,Z2404⟩,⟨Z3422,(R Z6566 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R Z4720 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z5286,Z1763,Z1763⟩,⟨Z2651,Z5918,Z2651,Z2651⟩,⟨Z3614,Z6764,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R Z6896 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2018 71),(R Z5426 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6184,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4089 u14 14) u78 78),(R Z7276 u116 116),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R Z5015 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2281 108),(R Z5602 u96 96),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3255,(R Z6382 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z578,(R Z4408 u117 117),(R (R Z7625 u104 104) u116 116),Z578⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5146 u84 84),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2441,Z5761,Z2441,Z2441⟩,⟨Z3472,Z6632,Z3472,Z3472⟩⟩,⟨⟨Z783,(R (R Z4749 u14 14) u78 78),Z783,Z783⟩,⟨Z1819,(R (R Z5322 u90 90) u91 91),Z1819,Z1819⟩,⟨Z2675,Z5996,Z2675,Z2675⟩,⟨Z3665,(R Z6791 u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,Z6822,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z4828 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5356 u90 90),Z1893,Z1893⟩,⟨Z2745,Z6042,Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3895,Z7046,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1080,(R (R (R Z4960 u14 14) u78 78) u91 91),Z1080,Z1080⟩,⟨(R u121 Z2115 121),(R Z5468 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z6256 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4118 u14 14) u78 78),(R Z7424 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2323,(R (R Z5649 u96 96) u117 117),Z2323,Z2323⟩,⟨Z3326,(R Z6454 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z623 u14 14),Z4506,(R (R Z7754 u28 28) u104 104),(R Z623 u14 14)⟩,⟨Z1712,(R Z5192 u84 84),Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z5788,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,Z6714,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z6855,(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1935,(R Z5377 u90 90),Z1935,Z1935⟩,⟨(R Z2849 u56 56),(R Z6082 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z292,(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z7128 u28 28),Z292⟩,⟨Z1119,(R (R (R Z4979 u14 14) u78 78) u96 96),Z1119,Z1119⟩,⟨(R Z2162 u44 44),(R (R Z5505 u91 91) u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3124,(R Z6311 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z470,(R Z4266 u90 90),(R Z7512 u28 28),Z470⟩,⟨Z1485,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1485,Z1485⟩,⟨(R u62 Z2360 62),Z5697,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,(R Z6534 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),Z4648,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,Z5262,Z1750,Z1750⟩,⟨Z2596,Z5841,Z2596,Z2596⟩,⟨Z3574,(R Z6743 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,Z6884,(R u65 Z66 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R Z4923 u14 14) u78 78),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z1977,(R Z5406 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6134,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4070 u14 14) u78 78) u96 96),(R Z7192 u28 28),(R u71 Z324 71)⟩,⟨Z1182,(R (R (R Z4998 u14 14) u78 78) u117 117),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5562 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3203 126),Z6356,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4356 u91 91) u117 117),(R Z7591 u28 28),(R u107 Z526 107)⟩,⟨Z1564,(R Z5114 u84 84),Z1564,Z1564⟩,⟨(R Z2423 u43 43),(R Z5734 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3428,(R Z6582 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u43 43),Z5292,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,Z5960,Z2658,Z2658⟩,⟨Z3619,Z6770,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z158,Z3864,Z6919,Z158⟩,⟨Z1023,(R (R (R Z4941 u14 14) u78 78) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R Z5431 u91 91) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z6196 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4094 u14 14) u78 78),Z7307,(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R (R Z5020 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2286 108),(R Z5611 u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3260,(R Z6394 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u108 Z582 108),(R Z4424 u96 96),(R Z7713 u104 104),(R u108 Z582 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5155 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z5766,Z2454,Z2454⟩,⟨Z3491,(R Z6646 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4757 u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1825,(R (R Z5327 u90 90) u96 96),Z1825,Z1825⟩,⟨Z2682,Z6008,Z2682,Z2682⟩,⟨Z3672,(R Z6796 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z6829 u28 28),(R u65 Z21 65)⟩,⟨Z873,Z4848,Z873,Z873⟩,⟨Z1898,(R Z5361 u90 90),Z1898,Z1898⟩,⟨(R u62 Z2789 62),Z6050,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3974 u14 14) u78 78),(R Z7072 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z4965 u14 14) u78 78) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5481 u91 91),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3045 121),Z6272,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4142 u84 84),(R Z7446 u28 28),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z5053 u14 14) u78 78) u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2332,Z5657,Z2332,Z2332⟩,⟨Z3337,Z6468,Z3337,Z3337⟩⟩,⟨⟨Z638,Z4528,(R Z7801 u116 116),Z638⟩,⟨Z1724,(R Z5201 u90 90),Z1724,Z1724⟩,⟨(R Z2556 u117 117),Z5821,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3546,Z6719,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R Z6861 u116 116),(R u1 Z37 1)⟩,⟨Z917,(R (R (R Z4909 u14 14) u78 78) u84 84),Z917,Z917⟩,⟨Z1943,(R Z5390 u90 90),Z1943,Z1943⟩,⟨(R u120 Z2859 120),(R Z6094 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4056 u14 14) u78 78),(R Z7134 u28 28),(R u7 Z304 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z4984 u14 14) u78 78) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5516 u96 96),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6318,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4288 u90 90),Z7543,(R (R Z489 u78 78) u90 90)⟩,⟨Z1496,(R (R (R Z5089 u84 84) u91 91) u96 96),Z1496,Z1496⟩,⟨(R u126 Z2380 126),Z5710,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R Z6544 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4666,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z5269,Z1755,Z1755⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5849 u117 117),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3589,Z6752,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,Z6888,(R u65 Z70 65)⟩,⟨Z974,(R (R Z4927 u14 14) u78 78),Z974,Z974⟩,⟨(R u7 Z1987 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6148,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4075 u14 14) u78 78),Z7224,(R u71 Z331 71)⟩,⟨Z1193,(R (R Z5005 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5571,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6366,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z547,(R Z4372 u96 96),(R Z7596 u28 28),Z547⟩,⟨Z1571,(R (R Z5122 u84 84) u96 96),Z1571,Z1571⟩,⟨(R u107 Z2428 107),Z5741,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3443,(R Z6596 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z768,(R (R Z4739 u14 14) u78 78),Z768,Z768⟩,⟨(R Z1791 u43 43),Z5301,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2662 u116 116),Z5970,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3641,(R Z6774 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z162,Z3874,(R Z6954 u104 104),Z162⟩,⟨Z1046,(R (R (R Z4946 u14 14) u78 78) u90 90),Z1046,Z1046⟩,⟨Z2052,(R (R Z5437 u91 91) u96 96),Z2052,Z2052⟩,⟨(R u121 Z2963 121),Z6212,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4098 u14 14) u78 78),(R Z7322 u28 28),(R u71 Z365 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5032 u14 14) u78 78) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,(R Z5616 u96 96),Z2295,Z2295⟩,⟨(R u126 Z3293 126),Z6404,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4450 u96 96),(R Z7735 u28 28),(R u108 Z587 108)⟩,⟨(R u1 Z1666 1),(R Z5171 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5770 u117 117),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3503,(R Z6656 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z811,(R Z4762 u84 84),Z811,Z811⟩,⟨Z1834,(R Z5339 u90 90),Z1834,Z1834⟩,⟨(R Z2691 u56 56),Z6020,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3690,(R Z6808 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41898 ok41898)
