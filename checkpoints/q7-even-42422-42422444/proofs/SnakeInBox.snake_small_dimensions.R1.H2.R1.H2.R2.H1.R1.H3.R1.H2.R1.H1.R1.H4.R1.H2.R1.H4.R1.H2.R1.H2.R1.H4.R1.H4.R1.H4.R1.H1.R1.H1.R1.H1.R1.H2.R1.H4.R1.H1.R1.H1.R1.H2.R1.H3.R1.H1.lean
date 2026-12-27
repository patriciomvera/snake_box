import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 6272640667264605274138) (lf 57349)) (node (lf 1843361) (lf 1116987273641295912) (lf 1843361) (lf 1843361)) (node (lf 98531217785703672605851654) (lf 1035933474525855808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134550210374361710628) (lf 1130507971080994852) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 9731907717) (lf 3252619) (lf 91266445000742) (lf 9731907717)) (node (lf 10920940892388331929636) (lf 1144039658134208552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120960037978252) (lf 9150593983432754987092) (lf 120960037978252) (lf 120960037978252)) (node (lf 2097390) (lf 138003608961118) (lf 2097390) (lf 2097390))) (node (node (lf 11879587985) (lf 1144008872681259052) (lf 118754235842630) (lf 11879587985)) (node (lf 106114751783085) (lf 1035922479409578028) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060287918230) (lf 1130522262853320712) (lf 122060287918230) (lf 122060287918230)) (node (lf 1007723) (lf 675614716265152520) (lf 1007723) (lf 1007723))) (node (node (lf 972878685320413320) (lf 1144024264971190283) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1144019871287656606) (lf 125357748158536) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843421) (lf 1103486372377247766) (lf 1843421) (lf 1843421)) (node (lf 3293453) (lf 1071931485487415304) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597573) (lf 3391821) (lf 101165808025632) (lf 1597573)) (node (lf 11476983971) (lf 14227767336) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 9371927884122838220872) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526567) (lf 101166210834470) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 101166881767472) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 109962706092076) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 9371981937213971415130) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 134703328395332) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 12886007872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20669939732) (lf 8412580088802280210486) (lf 20669939732) (lf 20669939732)) (node (lf 16711950553) (lf 1130494775330652172) (lf 16711950553) (lf 16711950553)) (node (lf 1153058959936684220) (lf 720650714149552136) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12684845197) (lf 1026937272333533268) (lf 12684845197) (lf 12684845197)) (node (lf 106115288670369) (lf 14227947604) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862815) (lf 1103473178505953306) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277079) (lf 828753600296828940) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 7231916400593078714404) (lf 1409392645)) (node (lf 94569074278532) (lf 1026930672914726952) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 8043735291414593568844) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731139051561) (lf 138001058709546) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 81605370723245044590002182) (lf 109960223064104) (lf 107764488208452) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 7527172396562072010796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728707) (lf 9372063008604333998182) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 138004682096710) (lf 2040053) (lf 2040053))) (node (node (lf 1237139) (lf 15301959780) (lf 1237139) (lf 1237139)) (node (lf 100617327796375) (lf 8265096208204882935862) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 134699570495500) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105599) (lf 8781397851398063046664) (lf 2105599) (lf 2105599))) (node (node (lf 2214846487) (lf 1026943869671735392) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 136354743648356) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800657) (lf 137999044902938) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211559) (lf 76972793921548) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3457381) (lf 882806693175001126) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 1035944469373550632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162635) (lf 9371954907919625748556) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 1130514568956166192) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 11543085063) (lf 130854232637544) (lf 1187857)) (node (lf 11879702695) (lf 8265096202707324796972) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 1130494775062216712) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783927) (lf 134706147213416) (lf 17114783927) (lf 17114783927))) (node (node (lf 14564139159) (lf 1008911876090232839) (lf 14564139159) (lf 14564139159)) (node (lf 1564735) (lf 9371981917422762115126) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1130514567077117972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 7231979435594699227144) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 136348502524010) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 9150503900445091135552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 134700912476192) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 8191048005539336503318) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 7453232287984164061210) (lf 548869)) (node (lf 15100813457) (lf 918834384642424872) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 8486421118188385828936) (lf 44535120453701) (lf 44535120453701)) (node (lf 134155788370116) (lf 1103492970386636836) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1138699) (lf 3449251) (lf 828759099868315690) (lf 1138699)) (node (lf 58826892337187) (lf 136347495776296) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 9150611997831264501844) (lf 6376005711) (lf 6376005711)) (node (lf 2097328) (lf 1130511271360757822) (lf 2097328) (lf 2097328))) (node (node (lf 1812111379) (lf 900819990092513334) (lf 972888577166475338) (lf 1812111379)) (node (lf 12953460909) (lf 1144008871808679980) (lf 12953460909) (lf 12953460909)) (node (lf 135254830104726) (lf 137997836943368) (lf 135254830104726) (lf 135254830104726)) (node (lf 1007725) (lf 6272586614173472079880) (lf 1007725) (lf 1007725))) (node (node (lf 10404368998033136959498) (lf 981896878281670732) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1130514567211335702) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 972852292208951304) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3244369) (lf 87967910117408) (lf 1597575)) (node (lf 15235113123) (lf 15435874344) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 9150593976835685220424) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857387704486) (lf 1130511269750145062) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 13758505101) (lf 3441023) (lf 909823888732012592) (lf 13758505101)) (node (lf 11068532859376786292772) (lf 123156845821996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396576851988690042896) (lf 1026943867457142880) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 1130525565414785092) (lf 2007219) (lf 2007219))) (node (node (lf 1220755) (lf 13422911560) (lf 1220755) (lf 1220755)) (node (lf 34638307680295) (lf 8412616117599299239990) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040025) (lf 1103486371706159116) (lf 2040025) (lf 2040025)) (node (lf 14093884496544902529086) (lf 7231862342004387381256) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684894349) (lf 1117009264881107028) (lf 12684894349) (lf 12684894349)) (node (lf 9445602264933595545760) (lf 125358956118106) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140202699612367) (lf 1130500273828397082) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195163) (lf 765688909446594572) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 101166076461092) (lf 4630683653)) (node (lf 125355869642884) (lf 1144024264971190312) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385855918090) (lf 954875278302806092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930565173323) (lf 138000118366250) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1433745) (lf 116557561364520) (lf 12348883014) (lf 1433745)) (node (lf 1433647) (lf 900814490588217388) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1130480481410842632) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 134703731245130) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985488019) (lf 1106026) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 1103466581033435156) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018081) (lf 828759097586614280) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112411) (lf 1144037459715145824) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 139653412798566) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517712) (lf 1103473178908606496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408169) (lf 720657311219318804) (lf 3408169) (lf 3408169)))) (node (node (node (lf 319495) (lf 3359083) (lf 972878685722574886) (lf 319495)) (node (lf 8486322024707295297670) (lf 1008926169741606952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 1035940071595622476) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324303) (lf 134702926594110) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957261) (lf 918828891312324652) (lf 104460584615998) (lf 5435957261)) (node (lf 12819226795) (lf 9150539918246993887276) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 134702523547656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 7010393326728413020168) (lf 2039929) (lf 2039929))) (node (node (lf 12416360585) (lf 918844284475113544) (lf 12416360585) (lf 12416360585)) (node (lf 69823216672815) (lf 116561118134336) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321755) (lf 1130488178931875862) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 8191210127429340741640) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 1144050653854679160) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 9150539929242110165056) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 134700912672800) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 765694407004733462) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 8191210137324945391642) (lf 286739)) (node (lf 2617548835) (lf 1026920777309929512) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 8412670170690432434248) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1103500666968145956) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3187075) (lf 101166479114282) (lf 614411)) (node (lf 10994736874783047434250) (lf 7527091331768779194412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 9371981933915436531796) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 1103500668712976446) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 1008906381149601846) (lf 1071975465952804952) (lf 10134659219)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 1103464381473275916) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056413) (lf 7453178234893030866952) (lf 2056413) (lf 2056413))) (node (node (lf 14698143899) (lf 112159515033676) (lf 14698143899) (lf 14698143899)) (node (lf 175926222913568) (lf 125358016593996) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357932668928030) (lf 1130525562327777302) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178773) (lf 999873891047030792) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3391829) (lf 828753601907441700) (lf 1335443)) (node (lf 6778298403) (lf 918839882200645672) (lf 6778298403) (lf 6778298403)) (node (lf 119310502109321) (lf 9150611991234194735176) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500755045) (lf 137999850012710) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13758734477) (lf 112159246352395) (lf 909831590682116158) (lf 13758734477)) (node (lf 103915728511147) (lf 136350985551916) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 9150621011627589025888) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 138002265882694) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 14630838362) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 8043699250522946633782) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 137998105100300) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204310257855) (lf 6272640657369000624136) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 846764701211852940) (lf 1144030862041055243) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1597507) (lf 139652607492186) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161129118) (lf 1130507970409906202) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326235) (lf 882806691430170636) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 90166933454884) (lf 11074084997)) (node (lf 56628540153895) (lf 1026932871938015272) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 8412697194487219961932) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609034) (lf 1130522265135022122) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695883) (lf 125353654517800) (lf 111063023288394) (lf 1695883)) (node (lf 7449485359) (lf 8043699245025388494892) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076869) (lf 1130485978969063432) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800631) (lf 138003608223824) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659209) (lf 16643981323) (lf 10134659209) (lf 10134659209)) (node (lf 12953526455) (lf 8412724203990356328502) (lf 12953526455) (lf 12953526455)) (node (lf 104576584816600607743361050) (lf 1130493676355878932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17248821441) (lf 882806691161735176) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375858207) (lf 1117018061242564708) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 7822320312737077985344) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490649) (lf 1130500274231050272) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244331) (lf 855765300040679444) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3506539) (lf 855775193363628070) (lf 1368199)) (node (lf 26940786663433) (lf 1144034160575987752) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 9372062994310682837068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538449985582) (lf 16845832262) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3288604689) (lf 1008900883591462956) (lf 107759119417412) (lf 3288604689)) (node (lf 16040583343) (lf 9371927868729675431980) (lf 16040583343) (lf 16040583343)) (node (lf 14967054547) (lf 1103489669972656136) (lf 14967054547) (lf 14967054547)) (node (lf 206716307046488) (lf 666607516339306504) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14563942537) (lf 1008916276754251848) (lf 14563942537) (lf 14563942537)) (node (lf 11732696719070564040734) (lf 126456722931776) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510321741) (lf 1130493676490096662) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 882780299124572168) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225552) (lf 900814488306286632) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172896167502018) (lf 9150566950839874437184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 1130494776941264932) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 101165136936982) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7231862355198526914592) (lf 1106053)) (node (lf 11208532131) (lf 1144014369366392872) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 9371900862525073948744) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 1103512761596231716) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 3416479) (lf 93465468338218) (lf 1663115)) (node (lf 95668988559498) (lf 819749697295401004) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 138001460822078) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 126456051843126) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 1130491476795719692) (lf 14564368585) (lf 14564368585)) (node (lf 2105533) (lf 6125039683181291503624) (lf 2105533) (lf 2105533))) (node (node (lf 10805797005) (lf 981901276059746388) (lf 10805797005) (lf 10805797005)) (node (lf 106115691389089) (lf 139651667968076) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321423) (lf 1103469879971020826) (lf 15101321423) (lf 15101321423)) (node (lf 3326229) (lf 720652913172807692) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3539285) (lf 747687705076613156) (lf 872488965)) (node (lf 6778363941) (lf 918844280247222312) (lf 6778363941) (lf 6778363941)) (node (lf 14497161352) (lf 9371981927318366765128) (lf 14497161352) (lf 14497161352)) (node (lf 66527500754985) (lf 137999850209318) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647185) (lf 100064618266664) (lf 104465953521726) (lf 647185)) (node (lf 97318390243469) (lf 8412580083304722071596) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 9150621013826612281444) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 138003205521478) (lf 1859795) (lf 1859795))) (node (node (lf 1252030384766599174) (lf 15033491552) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015777091735) (lf 918834386655871030) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 137998105182220) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099733975230) (lf 7453232278088559411208) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282450497676) (lf 1117012563684425818) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 137999044706330) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277089) (lf 101164465848332) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 828759099599880230) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1144026463994478632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981896882577490058) (lf 8412724216084984234060) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742797) (lf 1130534359763107882) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433759) (lf 136348770959400) (lf 999917876880851032) (lf 1433759)) (node (lf 4228243495) (lf 918828889097732140) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 1130491476527284232) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2040055) (lf 134704670769240) (lf 2040055) (lf 2040055))) (node (node (lf 12416458903) (lf 17046790270) (lf 12416458903) (lf 12416458903)) (node (lf 136352328261814) (lf 8486529194683838267446) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 134702523645972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 972878683709308936) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 126453166194790) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342723) (lf 7822338327135587500096) (lf 112713432342723) (lf 112713432342723)) (node (lf 9445746397716005191840) (lf 1130507970812559392) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391789) (lf 81370840432660) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 882796791798988838) (lf 9740205138888510980100)) (node (lf 57727649128485) (lf 1117015860944044072) (lf 57727649128485) (lf 57727649128485)) (node (lf 120960038027460) (lf 9371927890719907987540) (lf 120960038027460) (lf 120960038027460)) (node (lf 17114718415) (lf 16845832272) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 94567328989228) (lf 1071967769371164742) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 9371954890327439704108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577667223) (lf 1130514566271811592) (lf 16577667223) (lf 16577667223)) (node (lf 1121531563521802424) (lf 828744803935240200) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 972865490509791368) (lf 109960223342664) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 140200551833775) (lf 112163608428616) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853197) (lf 1130496975025029142) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 74772159971336) (lf 3178765) (lf 3178765))) (node (node (lf 15100813471) (lf 1008900880973791272) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172895966150788) (lf 1008911876761583680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930430971941) (lf 134702523777060) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244351) (lf 909809595080851478) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 828753601236353050) (lf 90117)) (node (lf 12953329809) (lf 1144008871808172072) (lf 12953329809) (lf 12953329809)) (node (lf 12027736546106405347334) (lf 9150620994035402981440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134568224772871192612) (lf 1103489671851704356) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 13490004101) (lf 3375481) (lf 8781559997477323096102) (lf 13490004101)) (node (lf 10920940892388331913224) (lf 126450951569448) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 17181819056) (lf 16443179112) (lf 17181819056) (lf 17181819056))) (node (node (lf 792721505079361672) (lf 12214919222) (lf 122052770775110) (lf 792721505079361672)) (node (lf 11879702701) (lf 9150620983040286703660) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621060246) (lf 1103503963624030216) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1007707) (lf 7969669054559328321544) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 954875280248963148) (lf 1269787) (lf 1269787)) (node (lf 1144019871287591070) (lf 126457259802696) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832804045) (lf 1130507970141470742) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 909801896888844296) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138823) (lf 3457357) (lf 1071957877122252832) (lf 1138823)) (node (lf 12013854883) (lf 14630469672) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 8412724213885960978504) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941351) (lf 138001058676774) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887797121270329483274) (lf 3359103) (lf 855780693203468336) (lf 9887797121270329483274)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1144034160576118874) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056437) (lf 138001863278660) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 12885426187) (lf 1220629) (lf 1220629)) (node (lf 169328146415636) (lf 7822320307239519846454) (lf 169328146415636) (lf 169328146415636)) (node (lf 1843417) (lf 1130496974353940492) (lf 1843417) (lf 1843417)) (node (lf 2089087) (lf 6125057697579801018376) (lf 2089087) (lf 2089087))) (node (node (lf 10805747853) (lf 1026937272601968724) (lf 10805747853) (lf 10805747853)) (node (lf 141300197695665) (lf 136353669906516) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070927) (lf 1130494776270176282) (lf 14967070927) (lf 14967070927)) (node (lf 3293463) (lf 747674508655378444) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 792723699068698660) (lf 2483134469)) (node (lf 125355869642914) (lf 1035937872303685672) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979607107) (lf 8265096220299510841420) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500509225) (lf 1130507971483648042) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187979) (lf 109960491499560) (lf 107764488405060) (lf 1187979)) (node (lf 846773498580123788) (lf 7822320301741961707564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728659) (lf 1144050653250650218) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 138002265931850) (lf 2007269) (lf 2007269))) (node (node (lf 12282224791) (lf 15436144742) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 8412670160794827784246) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398212635) (lf 1103512759985618956) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249067233) (lf 828755799051681800) (lf 17249067233) (lf 17249067233))) (node (node (lf 4228128799) (lf 1035951068658057312) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 139653278580836) (lf 15235375299) (lf 15235375299)) (node (lf 53332555800609) (lf 1130534358689366042) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227943) (lf 972854492306014220) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3506533) (lf 101166210400294) (lf 1105927)) (node (lf 1035923583015338118) (lf 116555346772008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1026932872340865100) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 138000521101360) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 11543085067) (lf 104458973921342) (lf 1140957193)) (node (lf 12819243183) (lf 8412670155297269645356) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 1103475376321282056) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 5534653800828964536328) (lf 2023655) (lf 2023655))) (node (node (lf 10805747849) (lf 1116998269764829248) (lf 10805747849) (lf 10805747849)) (node (lf 69823350956087) (lf 1116992771199942710) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224362949183415074970) (lf 137998642053140) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 855758700689211400) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 136348770959466) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 8043735284817523802176) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 137999447359520) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7231862349700968775702) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 765696606027989018) (lf 155659)) (node (lf 15101075617) (lf 954863182198259752) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964805) (lf 918844282260521032) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155788370084) (lf 1130514568150859812) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 106507) (lf 3473785) (lf 792726999885283370) (lf 106507)) (node (lf 10994466657705893576714) (lf 139646433312808) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 9371972926716181774420) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 138001460543550) (lf 1007735) (lf 1007735))) (node (node (lf 5570207763) (lf 918834388602028086) (lf 118754235842640) (lf 5570207763)) (node (lf 11879686289) (lf 9372062976718496792620) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1103512759717183496) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 828747002958528520) (lf 893021) (lf 893021))) (node (node (lf 1270064574955216906) (lf 1008918476045942860) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 35738356162593) (lf 116561923440716) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701915) (lf 137998776270870) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 74773770665992) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3260753) (lf 909815092638990368) (lf 1204363)) (node (lf 8338730055520019054755) (lf 868392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 9371954905720602493000) (lf 48933703852041) (lf 48933703852041)) (node (lf 135255434215590) (lf 134701315047462) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 112711552868493) (lf 3506559) (lf 96764003221552) (lf 112711552868493)) (node (lf 11068532857727317475340) (lf 125355869110316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502292496) (lf 9150612004428334268512) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056439) (lf 134703328591940) (lf 2056439) (lf 2056439))) (node (node (lf 14295408787) (lf 13691347020) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 8486403093894271664182) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 1130507969470382092) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544902398014) (lf 738665110377365512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832377997) (lf 1117009265149542484) (lf 14832377997) (lf 14832377997)) (node (lf 9445602264933595480224) (lf 126458467762266) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140202699612319) (lf 134702523695130) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244315) (lf 792710504929165324) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 855774093852000292) (lf 4630814725)) (node (lf 1368103) (lf 954875276826345512) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9150539935839179931724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 1130514568553513002) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695889) (lf 119856096297000) (lf 130854232637510) (lf 1695889)) (node (lf 3288719403) (lf 9150485875051465343020) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369429) (lf 1103463281693196296) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 138002266128458) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 868363) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 9371900852629469298742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961290) (lf 1130488178797658132) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018049) (lf 792708305905909768) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 1144037459110920203) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 16643981418) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517664) (lf 1130494776672829472) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 828753600833699860) (lf 3457321) (lf 3457321)))) (node (node (node (lf 581639) (lf 3391851) (lf 999900283486847014) (lf 581639)) (node (lf 26940786663461) (lf 1026940568519524392) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 9371981929517390020684) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 138001461477438) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 954857688331354156) (lf 972881980096708670) (lf 2214731785)) (node (lf 16040452267) (lf 9371900847131911159852) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 138001058430984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264484952) (lf 630578719320277000) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14563844233) (lf 954873081225707592) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893667069982) (lf 119859653066816) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241869909) (lf 1103469879702585366) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 855758702970912776) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293649) (lf 819749693805658152) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377247941) (lf 8265123235300205346880) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 137999447556128) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 792716004769005590) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 84667764621338) (lf 548883)) (node (lf 2885984291) (lf 1035927976698888232) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 8486457146985404858440) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273482311) (lf 1103503965503078436) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1155211) (lf 3219847) (lf 93463857643562) (lf 1155211)) (node (lf 783720904639398026) (lf 7822239236948668891180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 1144030862041235540) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 1130522266477199422) (lf 1007715) (lf 1007715))) (node (node (lf 10403094675) (lf 1026920779659116598) (lf 10403094675) (lf 10403094675)) (node (lf 450611) (lf 119858981978166) (lf 450611) (lf 450611)) (node (lf 66526963769417) (lf 1130485979237498892) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056381) (lf 693629114774667272) (lf 2056381) (lf 2056381))) (node (node (lf 14698111123) (lf 1117004866834595916) (lf 14698111123) (lf 14698111123)) (node (lf 106115691421873) (lf 126457528238156) (lf 106115691421873) (lf 106115691421873)) (node (lf 12913288357382577569822) (lf 134700241584150) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195157) (lf 675616914617319436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3424597) (lf 7231871364596804927524) (lf 1597587)) (node (lf 3020234789) (lf 981890277923356712) (lf 3020234789) (lf 3020234789)) (node (lf 14497161412) (lf 9371972920119112007752) (lf 14497161412) (lf 14497161412)) (node (lf 57731273498697) (lf 1103500667102363686) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 123154362793995) (lf 104465953325118) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 9371981940512506298464) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 16442327110) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 14630469643) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8265060179407863906358) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 1103492968776024076) (lf 136904298930377) (lf 136904298930377)) (node (lf 140203773386943) (lf 6494001586253917896712) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990879889287708812) (lf 1008926172358901850) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1130511268944838682) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 909828289194442764) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 972867686445547556) (lf 13221568645)) (node (lf 56628003266595) (lf 1035940071326973992) (lf 56628003266595) (lf 56628003266595)) (node (lf 8043708269824413548682) (lf 981896876067078220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288167125515646877738) (lf 1130525563669954602) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302663) (lf 126453166161960) (lf 122058139484240) (lf 1302663)) (node (lf 3154468903) (lf 8265060173910305767468) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1103466580228128776) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 16442523728) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416376981) (lf 16644137080) (lf 12416376981) (lf 12416376981)) (node (lf 136902151184567) (lf 8486511180285328752694) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350219) (lf 1103473178103300116) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 101164197134344) (lf 3162371) (lf 3162371))) (node (node (lf 10805829787) (lf 1144039658134208519) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 8265042170506912530496) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179297) (lf 134702523744288) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 81369229738004) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3285391) (lf 7453340380972290916390) (lf 1122313)) (node (lf 57727649128487) (lf 1026943867054456872) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 8265123246295321624660) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 134703731900490) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 1008900883859898412) (lf 909834882237677636) (lf 5436088337)) (node (lf 1450033) (lf 8412724198492798189612) (lf 1450033) (lf 1450033)) (node (lf 14564352151) (lf 1130511267736879112) (lf 14564352151) (lf 14564352151)) (node (lf 1153058410315284696) (lf 666607517010395144) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14564139169) (lf 1008916277022687304) (lf 14564139169) (lf 14564139169)) (node (lf 140200686117047) (lf 12885770304) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 1103473178237517846) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 7969876220142187741192) (lf 3260681) (lf 3260681))) (node (node (lf 1297089473536073744) (lf 918828887084204072) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 7822338331541218279556) (lf 9371927879724791709760) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1035953273856082082) (lf 1103475378200330276) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 8191210135125922136086) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 828753601639006240) (lf 1138821)) (node (lf 11476967587) (lf 12885426216) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 8412697192288196706376) (lf 57729259986953) (lf 57729259986953)) (node (lf 65428391780423) (lf 1130496976098770982) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155085) (lf 3441021) (lf 972870984980430890) (lf 1155085)) (node (lf 1417261) (lf 9150404810258172526636) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 9371954915616207143002) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 1130534361105285182) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1035927979182309430) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 12214681654) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1103472078054785036) (lf 16711885013) (lf 16711885013)) (node (lf 2007261) (lf 828750301493461000) (lf 2007261) (lf 2007261))) (node (node (lf 12684894363) (lf 981901276328181844) (lf 12684894363) (lf 12684894363)) (node (lf 106115691323553) (lf 119860995244116) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114603743) (lf 1130491477735243802) (lf 17114603743) (lf 17114603743)) (node (lf 3162391) (lf 738667309400621068) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 828755800930730020) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 954873077803057192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760746287240) (lf 1117002666804592712) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731273269289) (lf 1130534359494672422) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385055) (lf 1105960) (lf 1071961177267748926) (lf 385055)) (node (lf 103915728511117) (lf 8486367059599694495788) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 9371981942711529554020) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 138003608223814) (lf 1859763) (lf 1859763))) (node (node (lf 1252030385236402182) (lf 15033524320) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 101717107859607) (lf 9150503894947532996662) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1103500665357533196) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 747672310303211528) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990895282853150860) (lf 1144034160575987723) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 13624713411) (lf 139653010145376) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1130522264061280282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 76971183226892) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 792724798580326438) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 981901273039798312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 8486511192379956658252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742765) (lf 1130507971886301232) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695903) (lf 139646432772107) (lf 118759604682840) (lf 1695903)) (node (lf 7449468967) (lf 9150503889449974857772) (lf 7449468967) (lf 7449468967)) (node (lf 12544200348022960848916) (lf 1103472077786349576) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130743) (lf 118755511042136) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563942551) (lf 900825483422728199) (lf 14563942551) (lf 14563942551)) (node (lf 12953559213) (lf 1026920777712959542) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 1103486372243030036) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 999900281473581064) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 1117019160485757030) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 8043699256020504772672) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564941984) (lf 1103489671583268896) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457325) (lf 972858890352525332) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 909818389160575014) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 1144037459110920232) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713499443340) (lf 8412724220483030745172) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114718383) (lf 134704671424600) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 1116987274916986924) (lf 118753162035270) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 1026915280154820652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967005335) (lf 134699301863432) (lf 14967005335) (lf 14967005335)) (node (lf 1153058410180837560) (lf 7010438362724686807048) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 972878685320429716) (lf 1117002667811340360) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 140200551833759) (lf 116561655005256) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810651) (lf 1130500273559961622) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 972852292208869384) (lf 3195149) (lf 3195149))) (node (node (lf 15100813471) (lf 1026915279751708712) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167501956) (lf 9150593972437638709312) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 101166076616740) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 82470352060438) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 7010510430214329516058) (lf 155653)) (node (lf 15100813457) (lf 12214255656) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 1116998268758081600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134568226422339960868) (lf 134701180829732) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 13490069641) (lf 3408249) (lf 91266445082662) (lf 13490069641)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8486529211176512684116) (lf 5436465227) (lf 5436465227)) (node (lf 1949872) (lf 134706147819630) (lf 1949872) (lf 1949872))) (node (node (lf 1204243) (lf 12214255627) (lf 130849266532422) (lf 1204243)) (node (lf 12953460911) (lf 9371981911925203976236) (lf 12953460911) (lf 12953460911)) (node (lf 135254427451542) (lf 1130525561388253192) (lf 135254427451542) (lf 135254427451542)) (node (lf 2089211) (lf 8191029983444245594120) (lf 2089211) (lf 2089211))) (node (node (lf 50029859659795) (lf 954875280517398604) (lf 50029859659795) (lf 50029859659795)) (node (lf 9371810785588483047582) (lf 13422641224) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810645) (lf 1130511268676403222) (lf 1810645) (lf 1810645)) (node (lf 3162383) (lf 8191264170624869285896) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204359) (lf 3178833) (lf 855771897110446112) (lf 1204359)) (node (lf 15235080355) (lf 15033172008) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 8486511190180933402696) (lf 48933166948361) (lf 48933166948361)) (node (lf 135255904018658) (lf 1130507971215212582) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 96762392526896) (lf 9887797121270128132100)) (node (lf 59926403964941) (lf 116559775957036) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 9372063002007264231514) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007267) (lf 1103500669115629636) (lf 2007267) (lf 2007267))) (node (node (lf 5704425477) (lf 12886040640) (lf 5704425477) (lf 5704425477)) (node (lf 20669825044) (lf 8043681236124437119030) (lf 20669825044) (lf 20669825044)) (node (lf 16711885001) (lf 134702523580428) (lf 16711885001) (lf 16711885001)) (node (lf 69826438225983) (lf 6493992579054663139336) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12684894357) (lf 116557293109332) (lf 12684894357) (lf 12684894357)) (node (lf 7121298999747529801888) (lf 139652204838996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114587355) (lf 1103475377529241626) (lf 17114587355) (lf 17114587355)) (node (lf 3326231) (lf 747674509326467084) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 792723701350400036) (lf 4630618117)) (node (lf 1026915284114751620) (lf 109958276907048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 8412670172889455689804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084363) (lf 1103489672254357546) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1187975) (lf 112159514787880) (lf 12348686406) (lf 1187975)) (node (lf 846771849111306380) (lf 8265042159511796252716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 134701315481638) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 1130522267282505802) (lf 2007253) (lf 2007253))) (node (node (lf 1302679) (lf 15435874315) (lf 1302679) (lf 1302679)) (node (lf 7010591510958326464662) (lf 8486457137089800208438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 1103464382010146836) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249067201) (lf 765686708141637640) (lf 17249067201) (lf 17249067201))) (node (node (lf 6375612447) (lf 123154631311456) (lf 6375612447) (lf 6375612447)) (node (lf 1017928978064244931) (lf 15435907174) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 53332555735073) (lf 1103472079396962336) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260711) (lf 675621314945531924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 3539301) (lf 909828290939273254) (lf 73735)) (node (lf 1035927981061849222) (lf 1117009263874179112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 9150611993433217990732) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 1130525564072607792) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 11543863340) (lf 104460584534078) (lf 2214731789)) (node (lf 16040468655) (lf 8486457131592242069548) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 1130496974085505032) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 5682227753418909384712) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458901) (lf 1144019866924613643) (lf 12416458901) (lf 12416458901)) (node (lf 69823350956079) (lf 109964048269376) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956382669815962) (lf 134700107366420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 7453340364479616499720) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 139646433312779) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 8265096213702441074752) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181475939) (lf 1103500666699710496) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 828753600967917590) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 855785094605422618) (lf 286731)) (node (lf 123708011454609) (lf 981884780365135912) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099004218327990436) (lf 134701180911652) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 221195) (lf 3506553) (lf 855785095679164458) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1144050653250650152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1035944469642133588) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 954863185621057590) (lf 130849266532432) (lf 1812127763)) (node (lf 12953460881) (lf 109963377180726) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 1130534357481406472) (lf 53332287332425) (lf 53332287332425)) (node (lf 208915397443676) (lf 7010456377123196321800) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10404368998033136959498) (lf 1026932874287022156) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028272) (lf 119860458373196) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701903) (lf 1103500666028621846) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 8191327221019652587528) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3342673) (lf 87967910199328) (lf 1335435)) (node (lf 1351717) (lf 16643981352) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 8486529204579442917448) (lf 57729796874249) (lf 57729796874249)) (node (lf 135255904018598) (lf 137999849930790) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 11610988677) (lf 3539327) (lf 972874283515314224) (lf 11610988677)) (node (lf 11068532859376786243596) (lf 126455380754476) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502259728) (lf 9371972933313251541088) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 1103512763743715396) (lf 2023651) (lf 2023651))) (node (node (lf 1220741) (lf 14227767307) (lf 1220741) (lf 1220741)) (node (lf 65425170161703) (lf 9150485880549023481910) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930389) (lf 1103489670241091596) (lf 136904298930389) (lf 136904298930389)) (node (lf 141304358887615) (lf 738665111048454152) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684796045) (lf 1144030862041055239) (lf 12684796045) (lf 12684796045)) (node (lf 9445602264933327044768) (lf 14630600794) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114587343) (lf 138001058578458) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 792710507210866700) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3244383) (lf 90165322760228) (lf 9463472261)) (node (lf 30239321546787) (lf 981896874993221672) (lf 30239321546787) (lf 30239321546787)) (node (lf 113813212455107) (lf 9371900864724097204300) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 138000118448170) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 123154362794024) (lf 111063023091786) (lf 1302667)) (node (lf 3288719399) (lf 9371846803936382615596) (lf 3288719399) (lf 3288719399)) (node (lf 51132995625029) (lf 1130484879457419272) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 1130534361910591562) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 1138794) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 9150566945342316298294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1103469879568367636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105569) (lf 792708308187611144) (lf 2105569) (lf 2105569))) (node (node (lf 4228112407) (lf 1035953267681312868) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 17046683754) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944727638820388896) (lf 1103475377931894816) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162411) (lf 765693307493105684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3441003) (lf 101166210678822) (lf 1122439)) (node (lf 22542605918217) (lf 1035947767908483112) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458639373) (lf 1117004865827848268) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826438291503) (lf 134703329247300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473609) (lf 981879285827190828) (lf 107757508804676) (lf 3288473609)) (node (lf 12819226791) (lf 8265123224305089069100) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 1103486371437723656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161192) (lf 630578719991365640) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14564139157) (lf 981894678989979720) (lf 14564139157) (lf 14564139157)) (node (lf 11732696719620923834398) (lf 123158187999296) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6241869901) (lf 1130491477466808342) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 882780298453483528) (lf 3178761) (lf 3178761))) (node (node (lf 1297071879269629968) (lf 11543085096) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125907840311429) (lf 8412697187890150195264) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 1130534359092019232) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 855785094336987158) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 84669375234074) (lf 548899)) (node (lf 3422855203) (lf 100062672109608) (lf 3422855203) (lf 3422855203)) (node (lf 44535120453641) (lf 954873079279550536) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 1130525563267301412) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1269899) (lf 3375485) (lf 93465468256298) (lf 1269899)) (node (lf 95669055742090) (lf 8264961094718503436332) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 9372062998708729348180) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 1130525565012131902) (lf 1007699) (lf 1007699))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 12013707411) (lf 12013707411)) (node (lf 417827) (lf 123157516910646) (lf 417827) (lf 417827)) (node (lf 1549291054346960968) (lf 1130488178260787212) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2105589) (lf 8191047997842755108872) (lf 2105589) (lf 2105589))) (node (node (lf 981871590588432522) (lf 1117004867103031372) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421857) (lf 13691076684) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321435) (lf 137998776467478) (lf 15101321435) (lf 15101321435)) (node (lf 3227925) (lf 675616916899020812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3473749) (lf 747687702794911780) (lf 1597603)) (node (lf 55528357437477) (lf 1026926274868150312) (lf 55528357437477) (lf 55528357437477)) (node (lf 118760746287240) (lf 1035937872572366920) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731273498665) (lf 1130525563401519142) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 253969) (lf 94560953106443) (lf 972881985465417790) (lf 253969)) (node (lf 95119232770189) (lf 7822284272944942678060) (lf 95119232770189) (lf 95119232770189)) (node (lf 12470404363979179180050) (lf 1144037459111002208) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056403) (lf 16844980294) (lf 2056403) (lf 2056403))) (node (node (lf 10256632915856606773254) (lf 14630871130) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 8412634131997808754742) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 1130514566540247052) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099734106334) (lf 828753600028393480) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990895282853200020) (lf 1008926172627337306) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051161) (lf 137999044624410) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211553) (lf 101164465651724) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 828755801064947750) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 112157300195368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 9150566957436944203852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176132714901618730) (lf 134701583761450) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1433735) (lf 9329000488) (lf 12348883024) (lf 1433735)) (node (lf 4228243499) (lf 8412634126500250615852) (lf 4228243499) (lf 4228243499)) (node (lf 12544200349672429731908) (lf 1130488177992351752) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114800375) (lf 16845176912) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563860629) (lf 17046757502) (lf 14563860629) (lf 14563860629)) (node (lf 16711622839) (lf 9150593966940080570422) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 1103475377126588436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 909828288926007304) (lf 3187075) (lf 3187075))) (node (node (lf 10805829783) (lf 1144039658738401380) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 8486403099391829803072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 138001058627616) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309867) (lf 81370840350740) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 8191210143922015158310) (lf 40134926016521)) (node (lf 57727112241161) (lf 1035951066443415592) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 981901274113589332) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 138002266783818) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 1026915282100977708) (lf 972885277557784644) (lf 5436219409)) (node (lf 35737416622121) (lf 1008900881645305900) (lf 35737416622121) (lf 35737416622121)) (node (lf 16577716441) (lf 134699301781512) (lf 16577716441) (lf 16577716441)) (node (lf 1153058410315284664) (lf 666607518621007880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14564139145) (lf 1026930675263766600) (lf 14564139145) (lf 14564139145)) (node (lf 140200686117039) (lf 136352327729216) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305051) (lf 1130494776001740822) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 882780300735184904) (lf 3293449) (lf 3293449))) (node (node (lf 1319071) (lf 954857684640038952) (lf 1319071) (lf 1319071)) (node (lf 8412634141899923931268) (lf 8412724209487914467392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1130496975964553252) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 82468741365782) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 101165807747104) (lf 1204357)) (node (lf 12013838499) (lf 13422362664) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 8486484168583169130568) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808136231) (lf 1130500274633703462) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 855785096081817648) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 9371765739143089799212) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1026940568922259546) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 134703328313412) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 12013756563) (lf 12013756563)) (node (lf 100067571941522) (lf 136351656640566) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777877) (lf 1130493675819008012) (lf 1777877) (lf 1777877)) (node (lf 2007229) (lf 720650711867850760) (lf 2007229) (lf 2007229))) (node (node (lf 10403094669) (lf 1008922873824018516) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744801) (lf 123159530176596) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321375) (lf 1103472078994309146) (lf 15101321375) (lf 15101321375)) (node (lf 3211543) (lf 738667310071709708) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3227993) (lf 765702103586127908) (lf 2483101701)) (node (lf 125905692565667) (lf 981894675969933352) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1144024264971468872) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 1130500274902138922) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647199) (lf 327691) (lf 107764488126532) (lf 647199)) (node (lf 103915460010125) (lf 864785693569187884) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 1117018059967381604) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 16442523718) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 15301640199) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 9371864823832450269238) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189259) (lf 1103503963892465676) (lf 52233044189259) (lf 52233044189259)) (node (lf 9408965512754617893054) (lf 7969741112153366380552) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 1144034161448697946) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 126459138850916) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1130525562596212762) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 76972793839628) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 792724800862027814) (lf 13221666949)) (node (lf 127005875298467) (lf 1008922871206674472) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1008918473831350348) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1103489672657010736) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695919) (lf 139647305891880) (lf 1071975470918910040) (lf 1695919)) (node (lf 7449600047) (lf 9371864818334892130348) (lf 7449600047) (lf 7449600047)) (node (lf 12544200349672429617172) (lf 1130493675550572552) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114783975) (lf 138003608305758) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416376969) (lf 900825487650652224) (lf 12416376969) (lf 12416376969)) (node (lf 1581245) (lf 9150611981338590085174) (lf 1581245) (lf 1581245)) (node (lf 9224371956933029675210) (lf 1130507970007253012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 101164197412872) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 8412634137495366893632) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564909216) (lf 137999447277600) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522861) (lf 7010456384819777716246) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205152082650513412) (lf 3391859) (lf 91264834388006) (lf 9740205152082650513412)) (node (lf 57727649128457) (lf 1035953265466703912) (lf 57727649128457) (lf 57727649128457)) (node (lf 120960038027404) (lf 8486511196778003169364) (lf 120960038027404) (lf 120960038027404)) (node (lf 1144045712428351662) (lf 118759604838488) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715081) (lf 1144008871808172039) (lf 6979977286) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577716375) (lf 137997836746760) (lf 16577716375) (lf 16577716375)) (node (lf 2056315) (lf 675614715594063880) (lf 2056315) (lf 2056315))) (node (node (lf 972878684649324680) (lf 1117002668079775816) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864796144030826654) (lf 119860189937736) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 134702523662358) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 999873890375745544) (lf 3244301) (lf 3244301))) (node (node (lf 1319057) (lf 1035922479140667432) (lf 1319057) (lf 1319057)) (node (lf 56629748359235) (lf 1026926275271098432) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134568226422340206660) (lf 138001058660388) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309887) (lf 972859989864153110) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 747682205236772890) (lf 286725)) (node (lf 15101075617) (lf 900819985864507432) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 8412634141893413404744) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 137999715713060) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 900799099506311300) (lf 3424633) (lf 972868785957175334) (lf 900799099506311300)) (node (lf 58827026571307) (lf 1144040757645852712) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 1026937270387376212) (lf 5436465223) (lf 5436465223)) (node (lf 17181819056) (lf 138004682702958) (lf 17181819056) (lf 17181819056))) (node (node (lf 1543675923) (lf 12214951990) (lf 111057654382666) (lf 1543675923)) (node (lf 106114751766673) (lf 1116987273641803820) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830153878) (lf 134699302060040) (lf 135254830153878) (lf 135254830153878)) (node (lf 2056411) (lf 675614717875765256) (lf 2056411) (lf 2056411))) (node (node (lf 1270031589404983306) (lf 981896878013235276) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1144019320927797406) (lf 136352864600136) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810637) (lf 137998776188950) (lf 1810637) (lf 1810637)) (node (lf 3211535) (lf 909801898499457032) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335431) (lf 3211601) (lf 87966299504672) (lf 1335431)) (node (lf 12013887651) (lf 15301640232) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1008916274808094792) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846502) (lf 1103489671985922086) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11611021453) (lf 3408255) (lf 96764003139632) (lf 11611021453)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 8486529217773582450784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 1130522266879852612) (lf 2007251) (lf 2007251))) (node (node (lf 1243039678052057092) (lf 13422878792) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1499191) (lf 8265042165009354391606) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 138001058463756) (lf 1777865) (lf 1777865)) (node (lf 14093884496544902529118) (lf 828752500516749320) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832378005) (lf 116557561544788) (lf 14832378005) (lf 14832378005)) (node (lf 9445602264933595545776) (lf 123159932829786) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967070879) (lf 1130496975293464602) (lf 14967070879) (lf 14967070879)) (node (lf 3162395) (lf 828755799320117260) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 855785095276511268) (lf 2483200005)) (node (lf 125355399856260) (lf 1117002666804314152) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 8486457149184428113996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 1130511270018580522) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302673) (lf 116557292929064) (lf 118759604551750) (lf 1302673)) (node (lf 846773498580074636) (lf 8486403088396713525292) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 1103458883646619656) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 15436177510) (lf 1499287) (lf 1499287)) (node (lf 9076653869361651925158) (lf 954863183674900534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1130485979774369812) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 8191120055436793167880) (lf 2105593) (lf 2105593))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 1130493677161185312) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 693635713455046676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3457383) (lf 101166210482214) (lf 188423)) (node (lf 1035927981531652230) (lf 1144030862041055272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132458688525) (lf 9371972922318135263308) (lf 51132458688525) (lf 51132458688525)) (node (lf 61030076833871) (lf 1130534360165761072) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 900814492534374444) (lf 909831585313407038) (lf 3288473613)) (node (lf 11745452199) (lf 954857686116761644) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 1130500272620437512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 828739306377019400) (lf 2023607) (lf 2023607))) (node (node (lf 14563942549) (lf 918844284206678088) (lf 14563942549) (lf 14563942549)) (node (lf 69823350956063) (lf 112163071557696) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 137998642249748) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 855758701360300040) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 139647305891946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 8412670166292385923136) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 1130525562998865952) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 765694404723032086) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 101165405372442) (lf 548875)) (node (lf 1335331) (lf 1008906378532012072) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 9371864833728054919240) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155788124324) (lf 137999715794980) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 352267) (lf 3539321) (lf 972878685991010346) (lf 352267)) (node (lf 10994736874783114616842) (lf 100067101294636) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 138001460625470) (lf 974931) (lf 974931))) (node (node (lf 3422773267) (lf 981884783385329718) (lf 999917871512141912) (lf 3422773267)) (node (lf 864788446912544912) (lf 112162400469046) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1103463281961631756) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105595) (lf 693629114103578632) (lf 2105595) (lf 2105595))) (node (node (lf 10671579283) (lf 1035940073541779532) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028256) (lf 123158993305676) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913153249393756454942) (lf 1130522263792844822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 972852293282758664) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3277139) (lf 6494001601647080685604) (lf 1597579)) (node (lf 3020202019) (lf 17046683688) (lf 3020202019) (lf 3020202019)) (node (lf 57730333745161) (lf 1026930673317609544) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720846502) (lf 1130514568285077542) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13758472325) (lf 1138695) (lf 104465953243198) (lf 13758472325)) (node (lf 97318390292645) (lf 11543593004) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632368042000) (lf 1035951066711900256) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023635) (lf 1130534361507938372) (lf 2023635) (lf 2023635))) (node (node (lf 1745045) (lf 14228217940) (lf 1745045) (lf 1745045)) (node (lf 11437512784544503578662) (lf 7822338321638029361206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 134699570216972) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388927) (lf 738665112659066888) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14832279693) (lf 1144030862645379156) (lf 14832279693) (lf 14832279693)) (node (lf 9445602263833815416992) (lf 136354072559706) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114587295) (lf 1103486372645683226) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 855785093665898508) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 90166933372964) (lf 10000343173)) (node (lf 30239724216359) (lf 1008918473160097832) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 8265123241897275113548) (lf 120410416455883) (lf 120410416455883)) (node (lf 58830516477995) (lf 1103500667370799146) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433739) (lf 125353386082344) (lf 972888582535184458) (lf 1433739)) (node (lf 4228259887) (lf 7822338316140471222316) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 1103464381204840456) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 134704670638160) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805764245) (lf 16644104312) (lf 10805764245) (lf 10805764245)) (node (lf 9076653868811560468630) (lf 9371927874227233570870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1103472078591655956) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105537) (lf 855785093397463048) (lf 2105537) (lf 2105537))) (node (node (lf 6375596055) (lf 1117018060974129252) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 139654620758136) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212121) (lf 1130496975696117792) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195179) (lf 792714905257377812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3457387) (lf 1071957877524906022) (lf 1237127)) (node (lf 57727112241189) (lf 119853881704488) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 1144026463994724428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503516619794991923246) (lf 16443179078) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957257) (lf 981879286095626284) (lf 972885277557702724) (lf 5435957257)) (node (lf 16040452263) (lf 981879283881033772) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 1130507969201946632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307161176) (lf 630578721601978376) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416458889) (lf 981894679258415176) (lf 12416458889) (lf 12416458889)) (node (lf 96114251527134608588390430) (lf 125357211287616) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321749) (lf 1103472078725873686) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 7453367386077380771848) (lf 3211529) (lf 3211529))) (node (node (lf 1297089471455674384) (lf 864785690750451752) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125908377182341) (lf 981890278997311552) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 1103473179177041956) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 101165136658454) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 972862188887408666) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1116992771199516712) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 9150539933640156676168) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 134701181108260) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 3391869) (lf 909820590197129258) (lf 1400971)) (node (lf 94569476931722) (lf 8412535047308448284716) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 1008926170412744794) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 134702925938750) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 1026920779927552054) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 125356540198966) (lf 417811) (lf 417811)) (node (lf 15101272277) (lf 1103469879031496716) (lf 15101272277) (lf 15101272277)) (node (lf 2105565) (lf 693629116385280008) (lf 2105565) (lf 2105565))) (node (node (lf 10805797013) (lf 1144026463994478603) (lf 10805797013) (lf 10805797013)) (node (lf 106115691389105) (lf 136353133035596) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862875) (lf 1130534358420930582) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 6125012663782550487052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 747687703466000420) (lf 7158066364012550996100)) (node (lf 6778331173) (lf 1144019866924613672) (lf 6778331173) (lf 6778331173)) (node (lf 13490487432) (lf 9150620998433449492552) (lf 13490487432) (lf 13490487432)) (node (lf 66527500755017) (lf 134701315325990) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385041) (lf 94567328481320) (lf 999903583229689918) (lf 385041)) (node (lf 103915728511141) (lf 8043645201829859950636) (lf 103915728511141) (lf 103915728511141)) (node (lf 1745107) (lf 9372063005305799114848) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 134704670638150) (lf 2056371) (lf 2056371))) (node (node (lf 1252017190627065862) (lf 15033171975) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015777091751) (lf 8486421108292781178934) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 134699570298892) (lf 16711950553) (lf 16711950553)) (node (lf 9445881521099734106302) (lf 747672309632122888) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282853200012) (lf 1117012563415990362) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 5570601027) (lf 15033253984) (lf 5570601027) (lf 5570601027)) (node (lf 53332690051153) (lf 1130514567479771162) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244321) (lf 972878683977744396) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 7453250308979743342630) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1117004865827602472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982156300426) (lf 9371927886321861476428) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742821) (lf 138000118644778) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 136348502523944) (lf 130854232637520) (lf 1695879)) (node (lf 7449468971) (lf 8486421102795223040044) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731860) (lf 1103469878763061256) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130791) (lf 138004682096720) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764233) (lf 17046683659) (lf 10805764233) (lf 10805764233)) (node (lf 16711688377) (lf 9371954895824997842998) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 1130496974890811412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 101164197216264) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 1144039658134208523) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115943860034904068) (lf 9150485886046581620800) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1013431976714764448) (lf 1103486373048336416) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326251) (lf 909808495569223700) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740061023700435124228) (lf 3342703) (lf 855775195645329446) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 123152416636968) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 9150566961834990714964) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 16443179088) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 1035922481624170540) (lf 111057654333510) (lf 9731940489)) (node (lf 35737416605737) (lf 9150593961442522431532) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967054487) (lf 137997836664840) (lf 14967054487) (lf 14967054487)) (node (lf 9445854497302812229816) (lf 6272568599774962565128) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 828750302433935496) (lf 1035937874518523976) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 140200686117023) (lf 139650862661696) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853205) (lf 1103475377260806166) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 909801896486158344) (lf 3326217) (lf 3326217))) (node (node (lf 12953329823) (lf 981879282806915112) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 8486511185782886891584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930430971973) (lf 1130500274499485732) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522871) (lf 82470351978518) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 101165807829024) (lf 1335429)) (node (lf 15235063971) (lf 13690830888) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 981894677043822664) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 134702523793446) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 972878686393663536) (lf 9887797105876965343236)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 130856783569098) (lf 9371972930014716657754) (lf 130856783569098) (lf 130856783569098)) (node (lf 13651140118577370775602) (lf 138001863196740) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161240211) (lf 1116992772475125814) (lf 14161240211) (lf 14161240211)) (node (lf 20669939748) (lf 139650191573046) (lf 20669939748) (lf 20669939748)) (node (lf 15101272265) (lf 1103473177566429196) (lf 15101272265) (lf 15101272265)) (node (lf 1810621) (lf 720650712538939400) (lf 1810621) (lf 1810621))) (node (node (lf 12684845205) (lf 1008922874092453972) (lf 12684845205) (lf 12684845205)) (node (lf 106115557171377) (lf 125358553464916) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202833862863) (lf 1130493676758532122) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227927) (lf 738667311682322444) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 828759099465662500) (lf 4630585349)) (node (lf 125905692565637) (lf 1008916274136809512) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 9372062992111659581512) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738601) (lf 134702523826218) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647215) (lf 1138728) (lf 909834889216999492) (lf 647215)) (node (lf 846773498580123812) (lf 9371810775139363586092) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1794259) (lf 1144039658134257764) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 16845176902) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12282159251) (lf 15301640203) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 8043735279319965663286) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 1130525561656688652) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249067257) (lf 747672311913824264) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214846491) (lf 1026943869403299936) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 15301689444) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 134700510019610) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 909804097522712588) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 855785095410728998) (lf 13221798021)) (node (lf 127005875364007) (lf 1026937269984591912) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 9150593979034708475980) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 138000521019440) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581133446) (lf 819749699509993516) (lf 122058139566174) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 8043735273822407524396) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 1103473177297993736) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 1130534363252768862) (lf 2089207) (lf 2089207))) (node (node (lf 14563860617) (lf 954868683179196480) (lf 14563860617) (lf 14563860617)) (node (lf 1548461) (lf 9371972910223507357750) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029675162) (lf 137998641971220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 1071957875511640072) (lf 3293443) (lf 3293443))) (node (node (lf 14966579355) (lf 1144040758250029158) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 918839884214009920) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214430691488) (lf 1130514567882424352) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3178801) (lf 693636810684973078) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205152083120300038) (lf 3539315) (lf 972868784883286054) (lf 9740205152083120300038)) (node (lf 10920688686960707141640) (lf 1117018059967332392) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 990904631520952460) (lf 1008922871877861460) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248936113) (lf 134705074077790) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879456905) (lf 1144008871808172043) (lf 999917870841004102) (lf 11879456905)) (node (lf 11215908654132681310224) (lf 9371972904725949218860) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135254830153938) (lf 1103500665089097736) (lf 135254830153938) (lf 135254830153938)) (node (lf 1040507) (lf 7453160220494521352200) (lf 1040507) (lf 1040507))) (node (node (lf 972878685320429704) (lf 1144024265575612488) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1144019871287656622) (lf 123158724870216) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305037) (lf 138001058545686) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 74773770584072) (lf 3260685) (lf 3260685))) (node (node (lf 1581217) (lf 94565113888808) (lf 1581217) (lf 1581217)) (node (lf 12027628456416746422278) (lf 9371972915721065496640) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134568226422340206628) (lf 1103486373316771876) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3350935) (lf 999881587628425238) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc490f52b7a46a1f4295ac6630d05221e4448886a5671e3406052b19b62473c6c152afa406483a956c2f105c6487a955cd7f2553473c6d652a7913220c2952c45b1d194a8e14c8e42a53f4a7c89e52a19b4636c435b86ab1ad20d3c1958b1aa53f0d8c58d529b812a4a6a94ec1dd070d4a6e14b8295006203648d651cf83b6473a94cc039007634ac0ce8d5ca52f229445191928f271e4c449876ea52b369c3268db6a26b44d466a5293893a16c2948c70503c20ce41c3528f822647a2946c21904814a1e3829286a5170bcc944c70f0d114a1e1c3835107054a166ef81c11b114a069368d69037e35b2935c135021a041c6a5466b80d21e2c3e280c10cd6096a691c8910f991d6e940926b1a451d5603482d101821e243ad87c30f0a1d543ef928485f3025c174829505320a6c10782f8a50b1c148e8832706fe0e2417f5231818248c48e8528381da039c6645281854e0a7c6fa527f8f6e49f64408770a4d301a41389268a4f70c9c917527980ce04da917c067245d49d6082810d24e949de07a80c0a4eb47a46d1527381b60e1a938c0f101da3362937d1910dd949b60e081c71b3549ae14e8d1ca4d300ec03b52678fd20c7a8f9c7050d6e1aac0eb91f306960e1a932ce2f0c3a3ac2931c8930ef547368e682faa4c3368c92fc61d1b6944ae34f870d225621ea92ec76b2325496e3e0925991261f3a918d2310f85495e0349242a4ab06fc060809f24a71e144488778a4a30164059522b892212547584763903203043b1878e8ec31efc3e387550ec21db440b922aa49f1e24060524d81821e143c487550eb61db4409922ba45601ea925c0c108021e24924c8811025491e034806b1c5949161078298a487085c12b52418c3a48fe1dc8404a47b1874200523b80620a628e7c095239d48e6086922ea46f01dc0028134a46748cc060523591021e7a919c79f246322043c4522f81821e243ad879f02791f96060878d05fa1d843f2522d838e072c6c8522b80121002914c08d011e369a913c8910f3547c603391f0a44b0bb4911c071066e0982910c8730f5946ee389870f0e0a031c07c91baa43f1c3c343521d8e0a0e5c19b837e85f30b34034870501820be43c483890eb60dfc3e1832704a9477e8ef87bea437071c09a52198eaa1e6c09b521791221efa90ac1dd036d484e44987a8a423151c0c4520f8e260b0c163809705d2483610d8298a41722444075209890e01ac0e5920781821e243ad881307fd48163d488930f0d480e0eb870505c648061cd8382a3ff1d548fec7b303dd47b6086806723d947ee382838301be0e2424191f983da47de06091cba3961eca8e3c6b70d5601bc038834b238d47d6063830ea3e71c140eb8399070547c608691ef818247b63c491eb8eb61e7c09b51e983ba46b28f3c7a123cb21cc3e251e3826a01dc8f0c79b23bf22443b651dd8f6a476e44987928493025c124514b8132452a8ecc7610f8d475e453886b913221aa8eac7c701821d843c651cf8e0e473a124c2e90529090e121801f0491474e04a91cea3a3085c12a51cf822e065217cc2f9239b03043ef91cb91221e128e4c4931d81471e38280d301aa0e1a8e2c2e30d05470e0b481b4a383031c0648386a37f01c417691bd843209828ddc3af070546e63648729236f447437551b5804246ce01a8240a3631b3c8d7c7290ed7228c3b58895912a1c328d6c707235702540ca511f8d92447a8d4c70f0d01469e35a83818d5614121bfc38101b20dfa8d2c70505e219f48d1c0db070546863a086730e6d1fde36283e10b06139a3b4c7690fed088e11182250d7d45ce1ae858722e5467e26b919d906e1bbc3b3c7671119466e0a3834aa3331ccc3405197815212028cac3c70901464e3649180a32322148c7c8990fd11d96443876510060e328c6c6c10e8e1bca8c5c6c106aa1d1c37b5189843e00da395c6d10e55461e45287f290ab1724418889910a946160fe812f0369460e36284b70a3a161409784e8a3031bfc395517f914622943f3514f8b0a1c823f5c3210e1a453c3f54833911220ca8bec101061d45ee36086f2a2f3081c2ef47f58eca1fd4198517791121faa8bac30d060a037a2f9c031006617ca8b9c203015206da896c6b30d4a44b28b8c35d0e4145be2e4916d910e222442b516b8d8618228b4c73f0de9459e3688363065d459600e803307e5458e1748292882f105c7c484131ef5105e8ad8f8b082e3de28b0c7bf11221f7a8afc6d90df14576382874506b61c828adc42908223dfa000c009000a0004243841107fe456609b9157902a455643987a0a2a7034406b8036a2a31c3442f914f9112226a10fc21d043e1afa8a6c0991a0a452e24c845aa2931b6437951478d021a241729145893a037a8a1c57f08f9450635686b90a0521264488848a27f15fc24046fb8d821bea89ec705179944ee03680ff010d44e6407913791222092283c6ab0a05140628386af0a0144d667c85471a0944ce386838d112e226440051318b0e0d7c390512f8d6a1a9c896c35d0b0e1c82420c56d0e0610fc32c854b0e1a2104895c8a5112944a61758294a24f1bb42ff9125910a217644c885ca24715fc39051218ad2153288fc6ed0e524476441911b914a228a88cc6b90d5e18ac31282ef04c1445e32185130de112f636686ee897712ec25e8036a22b1bbc889c691063d) (ReplayFast.packedGroup 6 0xb8c94e52ff821a071c047832b25fb061c71c92fba46a1eaa3eac8510fa937de6fb8e3d241b025c90652f986724b1a97bc2e50cf94b5610d92d4a5eb116c730480b9102202a979c243048e086c16152f18ffe2062977c09305660a52929d25301814bb602b82b525d7086c12052e98f0e0302902c0c1240a061a89bc0c1095a44dc3c252e585ca1a02971c09725954b7e9668390a5af03ec18752d5812e0abc14b52b7a4fe07b2957c33707554a1e18482c2a44b0864912521f821a352a8c9c06501c6027403c913da4fa1df271cc10d026937c629381788eb704043ad48a38e0a1fa2418c0710a6d1fa60ee87cb85c60e0a3adc1d3235a009401891cf012a1adc355920325ca0d3a304c08f05150bd603986b70d5628ac28387cd239e1d6c6f892e3255e4b3c1a887cb0c120d3c0ee92bb05ea09d470e46099456141c96a913d0f9a1d6c6f892e3255e4b5c03992cf06a21f2c96f82470d461acc30486c9239e025412580711146190c3f486ef0a1605e4089803707b62e123f4c88511321fa441883c70e0e2eb45c2831f064a0f9c34e8123174205e42b5850b09a9228e95f828122f2222a3e5c27d04e238e46f583371d320e2c5b942f58f9a37c428392e300e61d6c95792cf239e1adc35592bb05ea0d3c90f928685eb1d6c6f88a2b0a0e1f3496a913d25c64abc3898711235a044c0dd82b5020a01cc967835125ae4afc5b9888b10f21f2c14d91cf064e01941258337050203b417a88a31ada373c6ec808f039a04d495b828e91474afc44188a511461bf41c592b11c86447c8c981c1026a023c24b9232a55f473c04a87130d6e1aac0e991ad03320094957834f25960b0c08092e585c2037c13192d98cea46a26f8c75b0f9a02546f881d3235a066401892d89be34b543e691cf1ae21d6c89e80950a0e0c9c515806500e61c4c35b86ab25ae4b3c6e386c901d607046f8834f04964b2c16282bf033a0bcc0bc8d510a1600ec08386ef026a222c3cd887911221f2c3b682810c8601e26f8c71303ba4a1c17482e3057d1d6e96a87cd0a0e28ac03992e50eb64b3c1a892e9066e07749438df105c609c46fb52e9a39e1adc355834f155e4b9c6fb82f716e5499e44c9266a5cf1c4c38882e1061e031c07d92dba35a044c0dd475b8f9a473c96a92e5253628ac28386b70d5606646fe81ff03fa4b9c1a78aaf0eb64b6c6fb52e7a4060cdc6fb82711be14b963e6850725be0904971d1cf0d6e1aac018821923d20d3a970c2f707214b7e04a87130e221c1c00e805b00ae06540e981baa5bb19d434052db85c20c3a96cc713058e0b1416f8298a5af141c3e68073259e0d545e552d5945608dc11686a30d66182c5df52d38d661a8c30552d18a1605e2967d1cf0d6e1aac0bb928f0691352e03280eb038207b409a87f3a46a1eda3e9c8730fa51f3694487f31a961aac35a87cd02d6054428247cd8f9a3352964c82d1b771ffc3c147cd8f9a1fcc6a5816d1b591f366dd92d10f9a3702950c039007a3454936cd9f24d703ec15c830e8f9b01943f98d4b0a0e0c9c515827b04ea36b46cf8da300b6086419d8337048235a46d8816505360ae4157926d1b3634546d3922901d600e416a80790eda22443cd87cd026a004414647f38a0e0c9c51581231b5a0d44967815902de05cc6b48cd51b76019c01d92c91b624a840e6926b0f3622443b687f31b520404170830f25a201e40718d150572367c13d8dc0a5a310bc6e052c9866e480c96452cf8e261c4409181b4a59b221c40152cb84420b9c14c52c99b4609c46d452c582ea140a961c2e104c14ab6376929f8e1a221444c8896a37b07b48f587b6a2f321e43e54d8f8d561ad4284815b09fd252602681ba90871ad428147f384fa3702283c507253e2dcc1b088430fe635a44a487130e1e054c0a783a89293210c3f98d690a0e4a7c5b987110d461aac38786b5129236f46c78bb709ee13a46dd8db91742171c2878d9b1796056437b4d8f8e261c4410381b492931c1c5d6913d0a0e4a7c5b985890b162edc10387110e1e176a3f9d183239e210c58d913d0da2141c94f8b7314561c443878ba10fe60ca495581ff06ae2f2c4a4850b0a1e177c5db49499b1e1bbc0ba888519a2226413692668fe72e844218b1b227a1b44283929f16e60c4c19992ab0fe60d5c4528bcb110625243774843963644f43688707175a141c94f8b7306c21bf435a813322f20d5c5e59183174212cc2b589490dde221444c8843258615328bcc7130e1e07fc1d449498a161c44387850f22f22eda3b3c767106d14de17091bc8a0f28ac95692b11b6239ac09985070e221a8c38786b50a6e3a4c2748ba112922edc960c2010bbd252635186ab0e1e143c3798bca8a6f1c1c4a68e6b02664b040ca8031163625245d6913d0e0a14dc5db858b1d2a16c406e8261259114de29b853506b22f2c5c2864325894b060998707175a44f435a81df25823a52283c6b5022646b40ef816d0a0d4b2635986ab1c4a09443158bc4a55b1c141bf92c9259607749568386a58b1c1c5d6913d0d6a0d5c9628bcaa5971c4c3888dad073206d2964d28f1b5a4b1c9458da8a58f1c141cb837ea58b4afc44188a51146464c961c5892583162c2838523176d4afe36486eca577025438381950e261c44018801d02264aec12052bd83fe0eaa95dc2b903754ae644c8842a43f)) (q (ReplayFast.packedGroup 6 0xfc20784011022204c44988810eae1e2400b80c1021203ac0718d471ada068c68942ff849a078c6ba82ff0ccf09d46ca42ff849a078c6ba81e51b0607646b686ab01b60364359870505fe1d541b593251ad2023416c80eb037a019433387c710a21e34060848b092a3ad2333c2d90e0a09541b18a2e85ff09340f18d7506d607946c182d901b60364032870505fe095c308867d1b2e0db630e8d8686d70364066820f042e0a646bc42ff80ca09340f181e51b0635d40ec8d6d01d60dac16c87bf11221f7c1b682ff26050db60f1824d03b235b407593251ad202346ba81e51b060b640de80650f8e21443c680c10f8622043fc87d10f02036c06c86b30d561c143338d79042e0db414886690eab365c335c62b0cf9199e99281e31ad202340ec8d6d01d60364066829525de0a6c3ba8d1286d70b640de92450f8622043fc836a849b093499787af0eaa0cac09986b70d560d841a78a05264a09d46e0827504da09c419582d9037a036c06c80650e0a02343338dd126224c4c10b8b1f06d61fe43fd888110e61f0c335825b25fe37b2333c32b03b2199c76e4755a65e1d5498693250eaa36c41268dd9265e04cc35b86ab069e03645268df50f5e28240fb8bef1d36458606d870501b219f435986ab0c552fbe9928db1011a4a8c09981bd01b2019438382db092e1f8c98191e704ae1f1c428878d102e030496380e31d1a34ac2a392ef17de193472147e385b60194076930a8f8b458417f475581b204cc1268a4d1bea1ebc997932523e6366c90f91e50eaa0b341698dd11b9e0c241244755a64a366c04681bd01b6036406680650e0a37541cb8dd101da1d546f6867d0c220bfc3f188810f86095c92192368eab374424b82f90eaa373a3d7c24d02664c9406c87c5149a1ebc6d891f31b3529360ec81e51bb11ebe3e2932f049a04cc06c87af04ea3a648f98dea8f5f0364099824d0f8a37d41c4932f01b6033438887070d6e1aac8f2834f14121ebc16682d32606390c14c92ef006a34ac22d8e8f08fa3a342318547149948469088e8c8f5f4a8c08680652432095c3e38851102e4b1c74685470f5d4b1e06d80cd0e0e116c74583b10926101290cc0db01b21c14308867d1d36479e30b8e988f5f02340de87af031121f644c887d0d3d2826951810d037a019450491e704a9282606d80d9019a1c4438382cd05a6396c721829925de00d4695845b1d1e11f4746846314114796086932f049a04cc06c80650e221c1c38291f306fe0c9c8f28ddf0a8e486416682d31ba2373c9778d191bc611f42318a4ca433019408681bd23ce4c6a8f2c1bd01b60364066870708b600d414c813d1b9e1e8416991e523a137d674a91f31bcd1f16997824d02664c9435b86ab06c20cac1a78df524321f145028edd84ea3b723e2c32b05b21f1293ac21705360a2a3e2c1d9021a06f4032813d0f4221cc3e2931b243f09d46f552199b7a07646cd4df586560d8409993250b12079c333d3190e0a2c7c2c581fb16290966383870526320d8c5d8424f8e0e2daa126cdf525fa0934944824f064e4b1c711424f9bea4bf412692751a9509360f280eb264a06f406d80cd00ca1c1c12c866724321edc3dc888110e61d643b8879f0f16487c03b8271049e09346d48e65011a04340608017091e0ec497a521f837a01940028136a43303ac98751ed821a04da333c259064e07940759325037a01949638dad1d0204343338dfd24324cca333d3251b5a023407581bd00ca4b5472091ed05a64c1212cc1e501d64c940de80db01b20194995921f05ea09646d48d9f25aa199c6d3533380ca09b401e8076a5fb37d499292fd2666487c6d85333837a4bf49998df501d60b648f18275243e4c946e0533586120eaa999d2fd264a37d490f8da2a5fb37d4997932501d606f4032832b1b6204348de4df587124bf46fa932ea6634c946d8810d01d606f40328079243348643b652a381b203341078217254537d69928705064e0dfc1958db1021a06f403281370f3622443b68df51d1610547474df58e261c440f49325036e1c14193837f065636c409981e70b1203ac032807900fe00f41388df526054cbe99281bd00ca368c996c08d021a061c8f5d1eb0f551dd601c809c84b303ac99281bd01b60364032870504da08448f1877505b621446e187c704b14cae0758271059a478a12cc25925ff184433e52fd871207a499287130e2206dc995932d011a1c4c38881e9264a06dc03281bd25fa4cb2700c10d030d37d606c92ef24d638546fa81e525fe3802996c0eb264a06f406c932d23c60b341698da925de369a996d32501b209c4136926da4da36a2995d325037a01946d1808d25fb043497e5329813a3482993c2d50596396a992c1df239e1aac35a8508a64703ac0778de2a643103c200531f8b7e12b298ec0b10589491606c80cd23a209549228d78a637036406691d104aa48de9228dcea3c701943ba88510f8e0954008800723c51dd603287750f4648da8f3d1e702694c663838b12a62f019409d531590e61fea989cdcf25aa371a988c0eb1bd54c3e0de81ec8ccf199c43987b903d94c3613a8e98a39703048e581f0a61703043c288910fbe0bfa984d2ef1a254c1e2498d86a60b030424484931d694c0e72d832b1af5199e1698217011e1c143c587c50182096c30886670cfa472476f53018e0a) (ReplayFast.packedGroup 6 0xc9c130413da3524c940de8065027a124c2438ed11b72078c9968d8a827b036c38280d90cfa1844126932525c648a40de80cd00ca1c1c2c9813d1cae3b5416a8415018228243c484a911021174409845708020ee4765413d8b26036c38280d90cfa1844992824d25c648a40de80cd00ca106c5048781149a100c91481bd01b6033438387051026205444088730f121e8406082d51b9e369c72681d5095235e422e810d08ae04f472583690a8e2ec2526c06501b606f412692e3264a48a406c87050cfa18442c9841b17de07645268e5297df1e0403280db037a0934971932524520364382867d0c22164c20d8dcf149b0b54060878f25e229323c0c06501b606f412692e3264a48a406c87050cfa18442c9841b0f0229344098815110221cc3c487a101820b546d38e5303c647b46bc4a4d80ca100a3c0c1e900ca033406d81bd049a4b8c992922901b21c1433e86110b26106c50483612512034c2c481e7263e393416a878104f6383c73c833b0a6d28263838829105a22043ff88130f1e100406083b107720b5422d8e4a92cb48a46d38db905aa1f8e2df91368b274a2412693250b2636c490e8dac8b27036c38280d90cfa18440de85931d323b540f084150fc636522c9c0db0e0a036433e8611264a09349719229037a033403287070836164c4b28a091bb23a3c0ea8d83021a100c40788111122224c41287a90952117422b921094134a24126921d03ae37524b2ca4d1d2a075c6f345938836036c38280d90cfa18440de806512ca16240f28593021a28248ac8400941300249984965a51209344b28e95243a3a024b2c41b01b61c1406c867d0c2206f40328a0903c225943f1c10d0fc5282606d80cd0e0e3a3c2df84ad10522204409840107620ee4952496583d24a24126932503ce48746bf47f9a4fa20a23f1c065026e455c20147c785aa004c00a818d08860a423d7c6ab0d6a07540ec85088f1b09f420d878180ca49323aac7630805199e148864b8022061a2c9ce9503c6360a24bc78501810db699382cf1c850dae2df842d095909368b0824c85ff1054256424d849a078417f832d865a0b6c16e8e24865b38ec16c8e9a85ff0dac17f832d1dbe4c946e1808d037a01948e480c10f0e224c3d480db019a1c1c0c3818b0026151c766845b1d820eec757840f24123b5a196c36b05fe0cb471a836d092a3aea1b6c36d1ca6085c9928dbd011a06f406d80cd00ca1c1c06087870f12224c44087cf10260a443268ec708b63aec1d883bb0c3a4c84754436da64a36f404681bd01b6036406680650e0e0a6401a820f0436116c70a8ec704da1244334861d1d750cb61b5824d03aa07840de80650e261c1c382870f092e164c1d5832d0c96023406087891102204c1b686671b9638947178e1d0e4a1d52333c0d90f02199c138826d1bed1e06387871303c207541d580d9019a1c1c382820f04224a8c14c8df70e4a373c72587558716151c5f94667892e06f4032808d01821e2444087c30f0a22443ef870f0e2607840ea83ab04aa0c9c3c087250cce1d546ef854704b11e0606c80cd1c86396c14a829b05f5199e39287550716199c12c4755811a125c383870517e61f8c333c5471cc1192e3878713049a07840ea83ab092e4c940de87051b4636c46cd8da90e4a09c41c589650fc50cb612681e103aa164c24b9325037a023c1968da31b62366c6d4827107161f8a2c9c49706d64c940de80db019a0194383859305ea368c3259229252a030422d878924c236d41d883bb110236cc40993208c974c940de80d9019a019414c92ef25aa083c68a8d9f011609b492f86688b27125c1b581bd00ca023406087891102204c196836d0f1621cc427878511221de412681e101b2033432587250b26151c725829525de0a6c3ba8d348c97023406c80cd1c860a54977829b0eea34aa2c9c1bd0b250db606d80d9019a0194383845b006a0ec41dd82991c8e386c1b68e48865b0dac35986ab0c5e0cb21b6c61d26410cb606680db0e0e09340f081d5092e06f4032808d01821e1c44987a910361e2c43987fb065a116c1d887891102204c1b68dcb1bc6377420a923c86db0bfc12681d50e1e1c442ed80cd0e0e036c0f08497037a019404680c10f0e224c3d4881b0f1621cc3fd832d08ae11743c28891104a1c141b6872517922eec2df8eb50c8f1874718436d9d1e3a2c2df8415094d0cb60468497037a0cb474685470c9a1d52196c7070dfa1c143928bb106e22f342a385450a7e192c3238e2f06530cb4194912a86d709340ea9322849b0bfc1269325037a036406680651ad235d46c8808d06d64c1c3338d790532086c6b8826d0f02365c16d836d0cd203b407193091af51e0612693251ad20bfc6c880cd01b61c1c06c86671af20a6401a845b1b12151c6ba821b1ae209b4983836b011a06f403287110e0a1c3c33e86110f0219a416c8d8323e635b46c585db0b7e29a2334d1d504ad199e12682ff1b224c1c6ba836b264a35a404681bd01b60364032870505a619a46cb867d0c22199c12b87c710a21e34060878181de362a334c24d1aea0b4c17f8d91260e4c946b4808d037a036403287070e0a19a46c485470c9a328c3928d8323e635b407580c10f0e224c3d4881b0eab112c0c4c013031119a61b593251ad202340de80db019a0194383845b1b0e0ec41dd861d1b0a))) (q (q (ReplayFast.packedGroup 6 0xbea68ec2dd011a072403280c10f1222043e188131a3a38bc9328e6104e2095c00a84049a3b023403280c10f12220440983b91a3a0ffc20a8e309a3b0ee403280c10f1222044098d848eeb025c046806501820b7c96a8d9f052a0a6414d820f0eea1e144488779011a381c698803d01391dd6046806501821e1444887790eea00f499480650c3a09b433447758f0a22443bc808d0eea347272cc2dd011a072403280c10f1222044098e4b1c36392403292409b2f06146cb8ecd1cb2399e2428ed69cb3396404b92cb06c20cb40e4808d00ca03043c4888110263b041dc8e67082a3b5a733c06507fd365e0e4808d027a1c1c382849d0b6216cc73392e31c923abc6cb8e57101e106c4488825095a393276ec32b23c53abe74d8eb11d53121475a4e9b891a121c7614e1d859e0b6470e4e679c764a226cbc705093a01941b583b9080a0ffc30884151b2e19f271dc705093a1acc355866b85ca19aa70ac10d1beb0cac9174ded8c5e2f1630e8bc49b3f0b7c977478d827a1c14171878d0705361630e84048f5f3a3c327d21d1cf114fe07580ed01de3a3c73192031bc50ca61cb8e7085f3019471d8ec11cce3abc138803f081e01ea150c45d09510a3e01c80a0830b46a4383853f030a026424d845708b63aec22e83b107763aa401f840f1da2023403280ef090e0a3c16482e505de0bc47328e351d2a09c40e481e6851f121c07787050cfa184425491391a69061629f8ec70a86152404680650dfa3b440778485030a0b2417282ef05e20bac7328e351d2a394c1388217039203043c38789112622043e787c3239a0a448e882a10c9e0ca20c2c53f1da203bc09e80650e0a06141478e5305f202ec0e4922d037e3a546f383870706480c19383430712399471a82710f5d0be6382867d0c2214fc763813d1a7e3a541c382f91d761f16242806507721f1269fc7050cfa184424280ef011a019416a80c10f0e1e2444988810f521f3c40987c71d7634d603287c5882a1002147c13d0e26025c14a8299004e086c06f830b049b029c16341858a7e3b1c76880d101963aec1dc8415049a3a540c28e53051e37b491647af8f8a4742147c13d0e0a0e0c20a853f1d8e03bc0468065051e0b2c732878d872e3a02147c485051d0be61938ec7090a03bc04680651026205444088730f121e8406082d31c6a0d0c71c8d34830b04f43828387064e3b44077808d00ca4b2c14c8e35041e086c70a826d007a01ec3b688910ea6005c0c282f8849b14fc75d84150196034424280ef011a01940e4824d1ca60b54147c0c10f0a1e1c4488893104a1f3c254845d087e117c231828f1d5234fc14d9250849b019496582991c6a086c16c824d1c29151607684930c321e3229fcd9f05e20b2406e80cf0a8e1c1c29f8e8b1d1a3a3c22d83b11b0914fe6cf82ef05ca0b2406e80cf0a7e15142a381cb011a019438387af1bea115c22d845d07620eec74d8e311cc63ad4751827101da124c01f840f03cf079c0604e9b8396023403280ef091236140608e9f0f0a10846fbc891104a12a26fac0650dfa3b0c7308e2f01de122410b8271018219a43c287870f12224444988810fbe1f3c3e182fb0522095432d85e706511ebe6cf82eb01aa072c3d74d9f827a1c44383870f1b3e37d404c8df69beb1c146cf8df50a8e04f4388870f1d1a3b0c1c19289240638042ed8ddf0b7e24ea700d175072e471a6cfcdf50a8e1aac35a849b1b3e14226fac13d0e221c1c3878df50132126c6fbc45708b600a474d4df59bea0b547008547039602340328d351d8604340778489240937d62a381cb011a1c1c6fa8df70132126c014845a9c0301bc09e87110e0e1c3c6fb82d51c02026424d845708b63a6e06f83bb090203ec3444e0b8912019420a84029c0302342a38ec301de072c032848901821e2444088130f0e224c3d48eb1082a061c00983fe9bef151c0e5808d1bea360c3d7c7af1c9137d6761848906d63ac26f6d2911d010be6768808d090a0be472982d324610be67688485011a060c389871105f239949779203036d367e74682f1252239d26c1c09705d60a6401a87070936116a3d7c7af0926151c046813d0e221c1c1b580990936115c22d803507620eec2408d8301f2361406f8d9785d639321b5c0651c963b0c04b92cb05d603bc1b547af8926151c046813d0e221c1c3d780990936115c22d803507620eec2408d831b0a393417582989b0b023407784152411360e16482cf01be0a6407d8e3c8f5f01946ef8e4b1d8603ac04b92cb05d60dae14c84151c5e086c16c8e0b049b0304136803d03cf1e2493e807a827b1ebc9919325027a36d409e9325049a4b8c91481bd00ca0dac0f381d703b235a46a38d7181821e1c44987a903151e3e3c780c09a6b36442a38d8886d74c9412692e32452036c09e81e703ae35a40de806503b2351c06087851122209406687071d7e3aec75a842d0a8e12a469a8eb083cf079c0f1813d264a09349719229037a01946c3836b021a47aa6b4cd6905aa3a2a6b4d2e31c910dae7008d8683cf0dac944824d264a079c90e813d1ce10dae126813d1a8e4b8c7249325245206f403281e11d160b540608785112220941b54d479d76122475a436b827a3aec6ee8ebf06d63ad269ac45d08ad344e032813697e70bd45f7d2951b852936326844a8f031c4c38881b68b27) (ReplayFast.packedGroup 6 0x204c22487871126206c3e787a90f0a2244412876d0b6216cc7168ec11b2e361c27b8eb90856129c22e853f1d621f1e04c84568a7f01d4046881908c629346988d9f1c91112603284150a7d06260e4836b011a019424e8499065a03043c48881102606247168d631c5d062604681c900ca03043c3889310361f3c3c288910ef2126406e80d100ea062420a87df1d62348422484450c9a00246dd4189811a072403280c10f0e224c40d87cf0f521e14448876d093201d40c48eb11a4220642224189811a072403280c10f122204409878711261ea403a818886d70dac8e387c71d15471e2448eba8f8f1f1c74fc66b065a02340e480651d3d3b3604b82951d4f0c2c06f47c786d63a2c1b5806500ea1f1c241808d03920cb474fc0c10f0e224c3d481c900ea02340c54e078e4a2ec23e3c1c909060374068808d09363ac471682d901821e143c3889111261de43d487cf1036348422280090f8e36ee7248d9f052a34c414d80a09a430b6406580d1011a117422f84631d3e34c46cf80591c9249d405948198392023403280090f8e01ec724826d25aa381a1b5c08d00ca121c20a836b0cd60cb46908e9503962062690c36b0cd60cb420a8487011a01940e4881981821e2444088130a7f0ffc20183b1077244e49328ecc86d70dac74a8e25039646a42438075011a019424d8e8d077214fc3e286191d3114fe40888131126220440d8789088a030423182d31a56367c721436b890e023403281c906d60cb406087891102204c3c388930f52072420a848700ea0234032818983120ffa1b5c49b039203740688415090e023403282ff01820b5416c836b1c360ee46cf829507fe348414d881908c636ec14742ff80ca1e1c3c4889311021ea440983ff030b072403a808d031101d603a853f00ea061417f8329a35204f4382870f05de3a2c1c183290d110bfe17f91a89d471c1c38285b10e221adc355870f05c6480c1c183870bbe0e5c27b834a85ff0bfc3359288830b061494447af85de3a9a0c2c0751d4606143d7516183061c140df92811bb245661a18386830b3a8c170813d0e0e061438282ff0b6216cc032841523523a9e24387050cfa18447534d1da4063a3a323c49500ca191c1d883b92272499468e8402a2731c1c89bc09908b5191e24a80650c8e1012753ce5f08053a8e17f8e9b8cd646a272fc80f1bdb224441284ac9b0b0e0c1cb8e789ac7105403283b907fd1dc63328b9285ff061417dc49d23510be601c83b908c6027c3be888110260bea03ac2f901de3ad40c282f901d6038c0778d39012603b473184af01c204f403987070d661aac38280750b62199c33582ff1dae18bc22b8de31c6211d42e9861d1d4610d45c1466780e20b8406f4075830a126403a42ff8cd63b0c76b864d05fd12be69c8d9f1c9901d617c80ef01c603b405c818500ca1dd47618e631a720ee46cf8e4d0c9a12bc449881107fe01d451544af8f521f3c33342ff8d661aac6f68e3085f3061409e87070e0a0bfc24c85b11d360be42578edf251112be04c8707030a126422d83bb1d3e1c1409e85b10b66115c22e8e2d1b0a19ac72f8eb504e200fc032842100f61dc44408829095d0be674d8707030a1c1409e82ff093216c417c870f092a121c76b8d631dbe1a226b1c0990e0e126422d83bb076219ac6b14ea38832103c7534d63811a01947188e631d46085c138803f081e01ec3b688910ea6005c084810d1ac6362c0a98e789d371c1c0c28705027a0bfc24c85b10b66026422d83bb0762115c22e82f905aa0724046806501821e143c48891110220944098e9b1d3e3ad421084a69dbf0264383845b077600a422b82e101be03ec89f4e9b80ca0bec1ff840f1d450bfe17f8e9b1d620bfc74d8ea88cd71acc35587050cd5396693f81f085ff0be416a81c9011a0194060878711261ea43e782ff1cb2199c7584e5985fe0be416a808d039201940608785112220940c287df1c531c1c382813d0b6216cc70aceb5095a10b475f4d978392023470a47df893a3b0217fc2f905aa02340e4806501821e2444088130f0e224c3e787a905fe199c68e87df07fd347620a8ec28fbf1ea404687de8ccf0b540e4808d0c9a199a3efc013030d0bfe387868905f20b5404681c900ca03043c28891104a061409e87070e0a347417087df1d9a12742d88ec30b660bfa3efc2f905aa02340e4806501821e2444088130f0e224c3e787a9030a1f1c17d87de9a3b061435986ab0e0a3474766849d0cd5347617c82d5011a072403280c10f122204409878711261f3c3d481850f8e0bec3ef82e51dad1f7e03287050eea1014308867d1dad1dd624e8ed685f701943ef42f983920614046877505f20bec6c18d1d1b0b3b042458eb49a3b12542438ed685f739242438e4c85f31c1c24c809908b60eec1d8803506c2019468e92cb1b060a6419682df01821e143c4889111021db440982f91b0a0bec7164d8580ca0ffc202840f0c3a38a268ec7070e0a04f424c85b10b66026422d83bb0762115c22e8e491c8e3474207880f112220942538e4c8eeb365c9158d9705ba0724046806501821e2444088130eea4b8c7258e4925c60ee468ec0651c9a1f7e20a83fe8eeb365c16e81c91cb21dd468e81c9011a38b416e806501820bee04b878511221f7c3b68e5f04e20bec14d829704364ccc70342fb85ba)) (q (ReplayFast.packedGroup 6 0x36c47478095032a0094089845700ea36c494c82f500ca120c24d8e8d17563a2a17cc44305ca01d409e87130e221c1c1b582f9119736e437ec095032a009408984579a42037a17cc44306d601d409e87130e221c1c17c84571b6a02540ca86670226348222bc44306d619aa17cc70505ca110c1b5867d0c220be416a808f00ea01943838487082a19ac693832901821bf43c287891122220441288131c1612a46de8ec708ba025422b444380ea03ac07180ef1bc634e40cc8db886d701d424e83290936120c06b80d105f20b54047813d00ca1c1c060878911021e7c1b58d1d119636e48e781950886362a68ec075027a01943838db5239e06546c38031020a04d419392c2919701d409e80650e0e1bf46db91cf032a3624221c105026d0dae17c808f05aa01d424e832909060194060878711261d5c24d80d10886232c718836b1d85110e047807505ea04f403287071b6a38b47588195042e110c0828113002e00ec6af48cb80ea1274194849b0906034409e87070dfa36dc71784afa39e06546c481051be90be61728075027a1c4c3888707095e232c9718e4d1b4e0be404a8195022634743338d2181f604040dd4d1d80ea369c3838095027a06540898d5700760bd4032849b0eea1d8c5d5c443031310540c480789263482c3b648cb8cd612bc172807501a2126c24e88cb0ec61dd419482d906d512be07180ef095d0dae048848300ca03043c4888110261bf41b5923e8ec701d409e87071b6a1d8c72448cb80ea04f43838da30ec6386a3bac075027a1c1c6db8e4b0ec748ec0ca46fd80ea0bd421f82fe865307340e88d91239e36f217fc091082a019412cc0c11bee1e120c2c06501221d8c3e24075830a03b40778e6300ea0614075877480eb04f403a818501da038c07782590e0e1acc35587051cc63a3c76b84af05fe2eb45d88ed10c9a19947618bab09320ca4317464fa426204212cc18501de038c07680e100ea04f43838e631a720b94049893101be12740c280ef01d6363c6f1424f84b2093a0c2c185251106263b68891101e0ffa0c2c13d0312061417c8eb505f2120c246849306531c1c3828ed11d863b7c2d842f989061c1c3828487090a471c2d88edf1d6106160c482e1027a061417c81c91a3a458217fc7070e0a381a17cc1850312193c0c2818925c601d4032808d1d1e1bf4726418583120b84038808d027a0bfc0c281c922c2480c08080df012602647458d2b05f23a320c2c189030a0d84194818503120bfc46591a9243a349c74048cb830a062409e870505c20e1c1a186ab0d6a1624284418585fe06240468065030a35a40608785112220944658e291d75232e0468065031206146b480c10f0a224441282ff03120b840388075027a1c1c70a85bf119637720c2c2ff030a46a420a818905c24b8c6938d211d29349e20a813d00ca1c1c38285b10b661eba690c07500e61c1c7298d3f1a423b1a0c2d1a905fe0624170807100ea04f43888707030a349c6ec810101be024c04c8d2b08fa3a34698c4631311349e2c4832c830b062417082ff0e0a19f430892e300e201d409e8707030a232e080893501bd06162c4841500ea023403280730e221c1c38785db119614fc06081851a4324d45be845708b60f6421b48cb8e0e16fc98f89b514110bfe8d486b505fe062409e870505c20e1c1a186ab0f1b127428442ffa35206249718075011a019424e864705fe3a2c72486fd85aa35c2323c1c903963a5217fc08d00ca0bfc06086470dfa0b5473546fd83124b8c3238e40865b1c4438781e90b7e176c19642ff8c8e105417f8e6a8c8f12740c482e100e21aac35a867504ce0cec284453f9bb20b546e7432d8e0e2e9a0c2c7891102204c3c388930f521f1469a81851d1906260c484831d3506260c4878d065a0624171813d0e0a0e0c90180750e221c1c3878ea30bb614fc6e58e350b7e26d4700453fa40614fc171813d0e0a0e0c1cb836100ea1a8c38386ab0dfa1c3c3238e010dea26f446589b904ea447a3c6c2e3027a1c146c246478eea04f438282e307060e24323878c8eeb04f438282e307060e5c9018dd48c8f023403282db01821e1444887b30b7e07c2196d1a9027a1c140c482e307060e5c73c81892406127429f82e3027a1c141c18397065a39c229fc1cb037e379a196c18905c604f43828383072e388c24e818905c604f43828383072e0cb4740444985a64742196c18909360344171813d0e0a0e0c1cb808d065a0b4c29f8e75077211243e2453f8c320c2414a8e5688930b8c09e870507060e5c03a808d1022224c40d844508c639046cf8d26865b105409e870505c60e1c193806501821e143c488911102209440987c3065a34d400a825a865b480c30c931f1bd506260c48e8f03120cb4241866b1d6a125476b432d8892062429f81c9011a0194335832d01821e2444088131dae191c75a453f80ea1c1c35986ab093a1dd475a8e310c5e18745d544499d3e062403a87070e0a11247688e071dad11260e48189011a019424d8ec31c623ad41dc82d901821e244408813080a0dae30c8ed4831314fc0c4836b027a1c1c38282fb0b6219ac2d98e8b082a397c2244a4d90222066449881a8313062429fc483090e122c3358ec083130dac0c4866b065a14fa3efc09705be037a29fc7070e0a04f4335808d0392019406087891102) (q (ReplayFast.packedGroup 6 0x4b8c914870505c2004424e867d0c22072419687130e1e14fc1d4464781e6039469c453f8e261c448e1445b891a3aa2196c07519ca0bec67e8cf71a120b54242806b07720be6209924a802300447468e950a8e3a546ec832d1d1d0046008807519f21aac35a84ff02be1422008c647027a0b84971922908b603fc3cf884b0a7e213c187829b0f9a39e400880f31ba90046060878711261f3c3d487851122209474085470022373c72482f91cad004614580110319213e389870f0f9a0ea229fc2d50a7e394c72685470659212e2468d468f9b1aac35a817509fd1e7e38787110bb601ac75d8eb51bba16fc49b4797812e44a22a4c06d00a2021a2a1c5490a8644aa3c6c16f1ce91dd63c580c0827b04f49444763890a49da2c9c485018203d40798dd088b71c3c38885db00ea1c1c89a8d0519fa33642df8ba688871c1c58d8b13087e2c3a09ec13d01b63a6a1b5cd9f036d04f68d4813d00ea1aac35a845b093a0dac2218cd486d704f422d849d00ea1aac35a836b19de110e221850888b7025c16f8299004e3b321b5c08d06d604f404b82df052a0a6c6cf92d5248e38ec757845b0886061222dc07519f201d46708cfd19ba332416c804308c603a492980a0827b04f48d4836b86d636c471d832886d738ec323413d827a46a217ac1750a0904f609e81858d561ad471d8508827b0bd409e818502ae06240c2418b97de1f320c2c0750d661aac6708cf91a1a19343178bc519ed04f6335813d00ea06140ab8cd4830b127409e8075031606140ab8d04831701d40ab8cf8830b491c241813d030a48a40c588930f0e204442580c102ae151c923848300ea33f467b83b906d6163a0c5c7a90a8e062a09ec66b030a127422d813c89573b0c0798dde88b70bec221c6ab0d6a057c27f436b894a0ffa17fce8f01e6376217dc07519b203cc67e42f585ea01d40ab8ce485eb01d467281898e261c440a881b4830b061416a82d31c4906166958e42827b491c24e8483245203043c28891104a04f40c282f5064e06243e68db11b6e36e46cd8dbd049e16fc21f84aa85f3104c98f42f58906491c060878911021f0c0c48da31b6a085c1b5825a8313120c92380c10f0e224c3e787a9093a032c172830f05360a2c0088217031a38bc2a38e34830b1c3c24e871307521aac35a816109fd04f63c58873109e120c7258da71c9a394c6e785470b7e163a03ad28b12ca06140c491a9027a2fcc04a82ed00e21c141c1870f0e260e1c19b83af0406037c24e834300ea35ec0e78e6483132fcc0c28965027a1c141768387064e0e0c1c4920305fe0bec0c4428790e61e5a0c4c707012a04f40ca8105239e01d40c48d4b039e379a0c4cd6d038a364203ad289030a062403a813d05da0bd414382fe85eb04f40c28bab00eb062404c813d0e0e01d40ca803308b60a1e24d91a880eb062446580751b4636a4166876323510626221818512ca04f438282ed070e0d0c19b92e303124a24143813d030a1c141c3807324064b3a143c185027a1c141c1807505ea0be46d382cb050e36a42c98e01061223922c9c6ab0d6a1e320c4c18512ca04f438282ed070e0cdc1c1807100ca1c4c383870f17e602540ca810503120ebc10180df0906164c060808f01221dd22c9c185027a1c141768387064e01943c488810f3e04d40c2813d0e0a0bb41c3833700ea4aaa0c4c707012a04f40ca81050062061438282ed070e0d0c193838307124b8c038806524060bfc0c480cb0906023c8fd80c10b2635b25f9c18512ca04f45d5c70505da0e1c19b80751b59228e4519301072e0d2a4b2d2891197061403a813d0d6e1aac38282e307060e1c1cb92a906951efe2468e8a8b2701943c488810f3e164c09a476380ea04f4032849b1b0644e401983bb235a36cc6d48db51b46369c01f840f01da09c403d876d11221efc1b592428dfb12447334185830a4a221b6d32706da38f2257c3b9240d0bfe38987110e0e1bf217cc07517e506266bc8d4b1b9d06168d48075027a1c4c388870705ca110c0c28db11d1e02540ca80250226115c03a8db125320194241849b1d1a3a2c1dc8188830b0b9403a813d0e261c4438381851196061417c8075095e0bfc3358075027a01c433391751b6a040418592e685ff110c24384150cd6349c17f44af8e221c1c04a80930132345423e8d311b6d0bfe03a832925c601c4221813d00ca199c8ba810106164b9c6de89651b35061603a86ab0d6a1274257818505fe36e2257c075093a0ca424180d701a2110c172813d00ca1c1c3b18db5011e0b548e781950182361c082878911021e7c09a8d1d065638b20c2c075093a126c35586b5030a36dc17fd1cf0a11061625792e300ea1274194848301ae034422182e5027a019438382ff239e0654018810504c618443e28185102a0b544398d790f4204da17fc091095e4b8c20a8075093a0ca424180cb01a2110c17282f300ca369c16a82ff0182117422f84630f0a36cc68a889100b202cc3b683091b824a84936827b00f512be03a849d0652126c24180d108860b9409e8707175638bc3ba8db705b2023c2574bab80ea1274194848301a20b9409e87071756065401882991a420b54695c2d91c3534861dc8091082a110c0329206975701d424e83290906110c6d182d9030a0dae30c8dc085f3110c1728075027a1c4c388870705f2) (ReplayFast.packedGroup 6 0x1c141cb838324064be494080cd01820044901853e818301d46708ce505a6193409e8d0c8023030473a8011018239aa008c011239e030409b81d303061adc35583490a0e06149718707012a0654012803104c20bbc3c6418580221adc35591cf01820d2409b81990e221bcc2214137818239ac008818501821e7c127878900da1adc35591cf06921c4c04a87110eaa4b8c14591ad01b2031c0ef826104320afc05981bb02d604da145c06d0d661aac018826104ca0bbc312424f80221e2403680c1239e1c4414580c7010e0cb40ce824f02f50cb6388847c851700443c4806d0182473c04a87130e221c1c0ca8113037605ec07b8087049f10c423c40c1830a004403a80c102de33e46778091032e06648e7807519ce33449418cc9199a0b3c03381cd0082093c04e877b11261e1c3b18cfc849f01d414d829f25363392060c075049e030467781751d2600440c192b11bb2061472d8e8d0382019c971836d06dd03060c2801100ea030467c8e611bbe05a4078838b239e36246b0810700ce377c94291bc8183061412792e30e1e1c4c1d58011051605a40ba80c103be04de35591cf1085030600881850e1e1c4c1d592e306da0a2c19681cd00ce02543888707032a06ec08280f70702030409b438180e2120c06f82ef0df903063d088730f160302196c091030a4b8c1b68011239e0e04196848d1b0d0e060358d868517473c03a8ce724e2334466c81cd07160a2c666810700ea473c668806723790a2e03a8ce519ce1c4c0ce8cc905860a7c54f424f830a00448e7818300ea093c9588cef1d1a396c0ba8e931bb2389416681c105160dbe74780f101221d8c2e391ff0f09093e00891cf0516061403a824f19f238bc73092851bbe36240b4832b01e20e2c6b082ff02ea1e6c76288910f6607c42e38ec2849f00440c291cf0d6e1aac1a7870f0e260eac12781750d4619aa060c0910b26030473180f11bc50cb68e78d6d1af6070c078832c849f093c0c185070882024470e91cf051601d4673927119a233640e6832d871647e217fc107026906160c280710022025438382ff03a60654018875b25850bfe0c28011065a3a347358183256201d4677878900e203fc0b48d5d020e05d47498087080e37640e080671d1e0bfc24285c706de4b0c01891a9235a036c3d78e8a86df019c19381351bda1e6a196c18505c24b8c0388011239e060c38986b70d561c3c1b783a906924b9c28385372586099c162832d003e00c430880fb010e46b420380db037a077c73a81830a0e093c04a809108820e040338dd51cf239c474080f314124c7a1c0d1cf012a362c6b68d911b0e03cc98f806b14110dbe0c280710022473c0c186ab0d6a0dbc28392c3006246b40ef92c5065b0614971801100ea33e4672832d0c9a34321b7c36f002205d435a91cf07010dbe0c2801100ea33e41968d0d00ea4b8c672864d09220b548e78cd100ce33640e1809105c233f417d80c10f0e224c3e7881b06de4b9c14d828d002a084c2238cdd08c649ac664436f8f1621cc3fd878711261d5c16a8075239e33440338cd90386024419380950e0e0e241b787251a0a077c0ca92bb19ee04140898cdd077233341098047002d0cb603a8cd90386024417092e300e202543838705065a184433e826301b600c40ca46f38de635fa3cfc07519d5110e23e84428f1b39043268e86830b06148d44789809e1c4c38889488eab35fc3798442830b061400846f38656388a335c6f306b106168e781848517019c0348d748317036c335413d812201a403a82e519fa0bec24280c10f1222043e1813d04b6083c10b829919c904f603a8d090c3233da008c0111b6e04f4971818b1b6a0ee424682ef1b62369c16a807519aa48a46dc8dc108260a2c6cd816f1b590a2e0358705038603cc06087850f122244440882510261004308867d093a4c7c6de4011851639ac145801100ea05bc677428ba51246a4008807505161e3467c428b827a00443aa828b02ae1aac35a801102e214120eac1d501bd116e01a83f88517116c03a8cf70f3e0ee403a8cf719fa3424209806b05aa040417092e324521a8c38386b30e0a1ea4187926b05363374305821305161f4444088130802184433e849d226a288c31a8ba88f5301d41d08cea8f3f01d467e81010e221c1c664847d08c624ac5c6913503b212743334755827a004403a92e319ca05bc720464b8432091a323c13f024112ae0a2850480234a248d48011027a0b8403880750e0a127433e8611095633bc7468dd90f7e3a3c17f8e8b1d3203fc03583b9082610044078891104a12b425485c708be3a4c3e68e88895704f417087050022127433e861125c648a40e486471c963b0c2558eb11d960b54035848708261d52323c1c9027a0b843828011093a19f430892e324520cb407f845b0f3e0c3c14d884b05aa1ea432586471bc637746f580e90772104c68c840124d620446e3889304261f3c145464785aa0a6c22d80ff05c21c1433e861100e203cc07286471d6a213c02683b90426021c14584070fae4bc4200464b8536192a427ce0f057234e23d4c49d00ce01ac4578d8703c6199a325c2d508b60724060878711261ea43e7864b0515212e22d92e300e2373c7268e571c9203cc209806b077210044078891104a12b425485c708be394472387cd80a610c4043479f827a))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc2744dbd8dbe1ce26ddc16d036936e6386868b0ddd36ce94f86ea8a6314c48c64db185d636b610d82929b5302440478d969b3f4a7c3774d9b908a221c3774d978bca194a6c8c4b30aa1205e174929c8e7b1b7c39e400d80d2205c92491d9249e003412b4d8f812603e406f4d8b803a09026c4c7c7226e0eec89f4d879b12071c6c34d899b123f740e790109b1307340e481d11fc1361e0e581c91fe53616931881092631004498807a9aff010403380e5013a0bfc6bdd2270ef135e636182469aeb16040dd4d71926201e26b6c5a3097e15726b4c6df0e6d177629a85d78bba1c5c2eb4ceb813a33ac0f74d5f9abe0604279855c9ac7073419581349ac312fc2ba85950ab9357e27b81809abb03a4022846b014106a60d487209aaf166c2ea4d47811e0b549024d3f8afe11e269cc87907e534d625b84e69a6319e439a4d2b85c604041cd830e84ab084499991df04a9349e2448496873f0e7c3904d218dbe1d0c2cd87389a3b00e4210846b00f2346689e809e9a2b10ac03c87770f8612b2689c1a50e4134362b4879a9a130b941874d05891609620eac06f03a934060e4818699fb079467247f78a3212dc3fb4cf98b8e129a67bc3b307fd33ce1af82c499df07bc04f8ceba4c61ed2673c87907ed3396178914499c31e543be4cdda3b6049a66cc88900ed3356235809e99a3489c44d4ccd863e463c400838c9993171c0f74bf3a4f245543ae42bd857a1c82444c8890ed92fbe01a83f4978b1dcc5d5c7af03dd29be00483fe8fe71fcc93c48cb81e6232a504c2f10d0525962698126926f1c6434448cb8b8e125c8fe48afa4f24bec0c6489f913e0df2452c0270481228e93e807a91431ccc1c1489f85e21cd244ec6df0e69226e0e3810d24f12266020809c912f0f8c8b5472d85e21cb41c14893a2a2180a448c3e3225a45aa3bfc10d037e1df43bf92350f5e04d40f6832707120df2444d22710951a7e3b4869e910305a40d8487f8efa21ee91a927890f30efc1de86be90ef01dc8f0878a90eb1d0c36f859b0e6921ce25983cb09a921be931809c869b1b9c1a74345868a1ac41a6466980d219a2434c0e524a9151616685448ec301ac3b0486789124c7a430c2d91b2d217e247923e90b71bfc92e48598116464a429c6ff223d21463609148909f1b048af42ff83820bfa425c1c11a25211e0e0932a9087121c69a428f81160a3a41fc05b048120f637f91b88e571bfc3954837819246ea417c42b22b520b6383914c80f7019403d407780ca01da03ec06500f901e6032807880ff019403f46558e021952329c7010ca5194638086508a9f1c0c2a7454b8e06152a0c3c08d030d095603482548143022c05040a581160292146c08f05190636046818c880301ac200409d81160272223c091088d0ffe03583fe880b01ac202440380d6100a12dc06904b5095e03482568273019c09c413b80ce04ea09ac067026911160488444813f022c04f40a38116028a148c08f0521112e048844a8e4f1bfc39345518e0615422a6c7030a99208e38191208e531bfc394424f8d82093a410c88910bd1e9e44c87a69037226441047d991321f623acc8810eb12026440883c8f2b22043ca44979122125a3a9c8910ea5201e40488068fe320243f847dd90121f72409c85b10b1203e42d8846901b216c41b47ff90f221ba3fec87910cd1fee43c88228fb721e4430475f914a1d7a3e9c8a510d11f3e3ff88768f9b1ffc42947c38ffe20b23dfc7ff10191ef64288874896b21cc25a47b990e620fa3d7c8730f711d5e44987568f5b224c3de470d91421c323d4c89f0e191e9e44b870c8f432274386479b91361c3234fc87f0d3d1d7e43d869e896b20bc25a40178ebe005a3aec75d002d1d663ac80168eaf1d5c00b47538ea6005a1b6c0eb00ca0db23c6c2e90531112603484488f170434033921a8f1316148c2478780e24b0a3c2c70523411e0604b91628ef71b048b444538132114a059c0930165182e361860a84c301c413044558132115222cc09908b109a6038826884cb01c4132426380e2098a133c07104cd0a6604b82988527025c1494295812e0a5214bc097052d1cf6382873c8e771c1439d47378e0a1cda39ac7050e691ce6382873889d31b14274455f8e0e157a2b0c7070ac1158e38385628abb1c1c2ae460f8d86183a306c6c30c1913be36284ee89d71b1427544e78d8a139a276c6c509d9021e03680868deb1b0437a46f98d821be237bc6c10ded15963838564818310f4060432983920ca23b1c05122751d6e03a8d0c8eab01d468046fd80ea33f2379c07519f11a8e03a8cf68cd701d4679459380ea339a29fc07519c914de03a8ce0888701d466e444180ea33421d6c07519990e9603a8cd4870301d4677436f8e861c821b6d2b700ed0dae14d8240865b21e43ed428b81da49a20d9c74d0d1106c60d9871f0361093e2929148832b07240ca87f303d906560e48069065638e20c5c5b1097e158a0c4c7d30f59061642887fc827b0eb438c83a48183004435b86ab0182473c45140c1818246a400882e30e0a062c1c340c1827a030400886ab0d6e0d2c9018188827b1e7c060c01124061c4c38891c3064e030400882e30e0a0e5c1c181e5240601d467091350f0201d43838a6f24d633741378d088183004490187130e220dac060413791221e9a060c01105c6) (ReplayFast.packedGroup 6 0x1b47c5908504da41423bdc6d50ef540fe138826d207d4a1603891f8a2bf1c748af52818ee6205420a83ff001201e23b0c76104ad49de2bd81baa4eb0ecc20583fe9147129c45188289a631d04698515985da4562936c0cb01921ccc33e526988ea49961dd8452a4c3031c06485a5070d497e084818ca4bb1b8439b45578aae46aa40fc5a52355088e11182608cdf111c33787bd103d49562a3818ca4a713041e186be84b70b4c12d48af8af2113c6b647d7838e043445747cf81ee021a146c28d0fae1f3c33752518a3e1752926c35f036e35d4925c1132355491624d83c308a9490e2cd87430a2e1752920c1f9243d1ffe3d087ff0ca148fe442885d0bf948f633986dd0e6948ee25b92378dce1afa90dc65d243548ce34d8322a4630f3c916c5e50bf948ae0a386e72439467e3478691233d487e2c085daa2c71b841b99162a43b12fc284521b879a18f42fe51d78ca2475c39352198d921baa908c5e922d5392e305916b00be392a239c7a10ff611ca904c6e709fd152e2b4858b0a95481e1af80b1058548161ed83e9006d480e1b1838ea3ff4154832864d20dd47e62f4862aa39344ec47251c38f3645dc18f48e5a3f2254c48388e523860a9445f8ddf127647248ff88850f4e1c044a651ff8ade15a44979193126947f68488fb9053e42823c2c6dd0f0947ee3a786829f4f0a9c7d351f991be1d2a8f7c6d90de947b604c809523d715ec2b051e7805a09828eac57f2379474640684d4a373161c23e49918cc22642479c5270a0523be2ba91b891bf0d5c4a991d12276237a475c3210fe2223c37748df91be1b341ae8ddf23aa23cc475856f0a1e1bbc44292a703fe024c04a81b7036215ec09191a111dd479632c88f8a3c7024c00d8097005a091c16251e18bfe477e3ed87eca2770d6c89d51d986260c828e8c35712a60a9448388bf06ba377c49d91c923aa22148e8892ea3ab024c04a8585025e06e26efc35d012602546ef51d1a54e0d748e1856f0a1e1e9c04980950e061a5449a84d70af6473e09181b8a3931b3425e86ed0a16143c31c892f128e12dc8e3c6e30a09470e32d894c9c7b15f471e51bd8132024c23e51bb8bca17fa8dcc099012a165c2b051b18a2e177a6efc581040e06da3d4c56f0a1e1ea43cd880d1bbd264632d8990a35310fc32851a18966135a8c9c099012a15dc8c9519f89ae0c848cac7f11071464e25c8562a30b006c8b4c02d0481458e3a28738a2c30d6c049801b012e00b48ae915f9af20b128adc7a10fb617f28a6c5e90d7d45261629145803600b412347698ed21bb289dc093012e4a1a89ac099012a12fc2d285648feb1fd445447698ed2223a894c59b0bb1348604c8095138b12fc2b149a7807201e489e828e8df7262c287898488d3269c28789c4854b024c04a9129054a054c0a7846912a61bec38b8719036d11a6152814f0246460c4978907012602543668469036e159c2bd8581126a24ec259850f233d11a606682a5120e1b341898123230624bc09980cf06ba0c841be89250fce1fc48c3888f066212f41b1850f1a410a968949183125e241c0498097012a06c40ac8201127615bc234871906be239437d89530a1e12f47db908f1cfa221415287a688d3024c04a81b90e2e161c2bd892b126a1c0c23486fb12a511a62b780990126143c25e8fb7219e221423487a6a253024c04a815502b606c2892c35b06120eba890ce4709a91d2e36c86f78a521d2c37b4d21927634844ac511f85ce08841315011a3c204d27f9c2e11da13f8602c80b29fbb297c52583cd14753b7e37f865b0cca46c276bc22704521afa768c21904c5112e24683b9080a2934225475380d208443a94ecd82020e841874ecb88aa44dc2bc8dd49d8f09f48364ec582023b0e0eb80de9d83040475dc1d901bd3ae694b88829d6b44943764eb180de1402301c5e50c053abe94f84bc9ae335c41ff4ea98072118c04f4ea7838e04340c34ea385c60df274fc2e3061d1fe63fc84a89d37498c04f4e99853e3a2c145496580922592338c64d0ce13a5617682609d271e5409341a9835606a23c9c42509a61e4c03c4e8f823a46ac2d2837e8f271e4c0934e8d823a46aa745c86f0edd21ee03391ee8f57071c43d87ab030d3a2624a861508013a1e0e0923302753a060ee82e906f939e607d80b29ceb45dc4014e718b0e02c40dd4e6b85c60e1a733c5e30bfd39963a587209cc715f42734e618e8e1bd272fd16b078e135272dc4b909cd39463608e509caf20844364e5381620b1a1fdc69b0c050fc61f8802107f539463a387209c9b016423a8e4b87760fca724c3130fe20c7a723c80d0f51390e2c585690b9539062bb84b909d136a632b8da88d334a9c42e85fd0d32135271ec4b70a2e13a271dc4b909d938e60a38e358dce1422718c6e7069138be1f384eb896e13aa716c74d0bbd38a63d087ff0ca5389635c860b22d6017c1de83f29c3b12dc2744e1b8282450270ac3eb0c19383e3a687209c171b9c0a383489c0f0f9c8b54e018bda00da6fbc7190d0137d625b858509cd153e2c5854e9bdb1b243774deb85d20e0a6f3c8850ddd378e3a787209bbf221c26b868f0ddd37762f685eb006d3766287919509a9375625f855e9ba30c0c7534dcf9b961cd26c8c56b1b21372e33d867903f2176a6e3c67b01bd0816966838e83f308140fc80de9b83)) (q (ReplayFast.packedGroup 6 0x1b420b8f8e833f101c778840d033e102c03a874d1a26105420784191cc6267427290f4978b2f1403b4ef9a3be1812731c2b11d49344e0cf8ef3081526ce169925684ab09b412a45d185e609c481a440b833e1034778840700da17442058f7b1ef210747b6874d00da139467a899c881701b42e88407081633fc7c484091ee613943a6899c881701b42e884070822102c7b8874d1365270e75c92be936713940368cfb133b344c2ef44e580520064272857f07e522c61be8f628c5b12dc73145d38daa45ea2e8c06f234d173e03689c30b250e4e0e081f0856300a400c86c50d860fda0cfc62d1de201b40cf816d1eb5067e778840d0c5a267406a80c500e201bc03685d30b9e17444d9816d0a5e1e7c79a8ef919d23c6c390819f1e16043445882d305b20b347a18f4f1e920ac41c9830e916310240368f51080e00a400c83f308ba22c4079806f1df20704243887a9387035c038806d005244e4060c0c10de526ce316806d26063bc24cec62d1fa63bc2488c56b234118b6778816d25fe10547c3442fa03e105480e440d8c5a4adc4e3842f081a142c48889c30c6e1b2c3758885231e4a9c4d9840f0a1614744ce84d91e2f1a7419049b38c5a4adc20689b31de12446206862d1de2244495b89b29e073dd42048f8a9367271c036816d252e3d72488c407005200640b690bd09c64a6c1fb440d881a18b495b89c721fe270c31b8910881b10bc31692b7138e01b44ce85111e2e26cc7b9840d1f1d26ce038862d256e271c4ce851100da3c5c79e806f1e063e341e384170de2221444192a72236137426c856b09621a3c4d985a50a0a2724373930f23013c5e31692b7138e2674288842f137f105420d910a885f18b495b89c71de201b44df842f133a144483f8f171ef541fe036816d1ea64b1c862442f8a3a10ba7e9c06d02da3d4a217c9bf00da10bc7bd8f6d08462442217c9bf085e3c5e877842121f510be2178910937f18b495b89c71de23f4c78b89bf256e271c036899d0a2241fc036816d209d3c5e31692b7138e3bc4989899d0a223c5c0b690c49e2f4adc4e391011e2e18dc4e153138c5a3bc495b89c71fa626fe27183eb137e18f448852c58d220c82488c62d256e271c97c92ab13921b9c95f8911110a463c8ec52a98656438a7e9c407005200641f984e31fa64aac37386e3255141fe7798f7a9fa701c483f92c520f93bce779842b085a4402779d0fb085e43f2778cef300da3bc47e9842d1fa94b3e44292a709b94a5e31b92ce9de73bcc20a9296a62309c4466530f86562442982c8892665148636c85210e9245ea967c63d13864a6c4df4ef380da4b3c77947678ece1baa316c06d0b66129431693051de5002e40a924922aa493c0059278a60b16cc982530d881a3dc2985c5e50cae17fa982c62d26094c262f4860aa60f1ae435685049e9b3d3479f5305894a4adc0369307260a3e22983c06d094a4c0e0b68f5690d30234434530186b6378a76ec2d91db943fe37192aa9e2f43fc36e86e3254918b63169301094a4c0c78b842f02da43ea78bd2b71e2e4c16289850d025e26a2981c419083618b498084a502da442a316c4a5252e18b2861d18f064918b62528fd28c5318b43568628a17b42f4213840f219142f685e841b21854c0625292ffa18a1f5e20d90d4894b01b43eb84a5209f3d4c7c3c42d21913bd63618720894b3bd43eb84a3094a3e1c216842b00e201bc00c802721023fdc8808fd502e6041c814884b0f3a4554931877326660a2c82790a704820a6c15c828f1f794a6e37192849f231b243934f879dea10b421587d71e2d0aee15d830e9d0f0cac16c8e869e2f05b48804ef58fae128c95b806d1dea142c289850d0b8e264c4d48f1d0b06059470e4ef58fae01b47be8ef5094212947bd816d02e63bc478e806d00de3bf40e0810700e23cdc06a80d310f60b6c16c82cd1f023d8c7a58733072e0e0a77ac06d012202347bb8f0f0ab24bea430c0b109011f5e20a84130942128c25280d701a601c40368f911eba3c1c79f87d70b621d0434092fb0e663c5c4308f6a8faf104c20a806d08223e3c0b68ef51e0e3e443eb81731e411f5e0e0853b020e1f5c93c8f170f3a156440c84451f0d1b7636e929aa5fb484c0c64445877211128f8c1c723e14bee069802523554be636f92aaa5eb499c44252ef8472197c3024ee78e9e45c2670c09f19c2049a458c06d011602444588ee708ea3d52973c06d1ea6104c7ae52cf80da3bd42098ef0a5471dec95149318ade172a003c015000e24c2783c06f00da3c1c2098efc9e4301b479084131e391d2e3a391ee86af0d5c3a552cb88ba0fe2963c415084242f282dc76d24160ffa6c2cd85013d1bde36d83530ded3e460368f91220610b47be4f91882a104c7c84ccd8626333281ac07100da3cdc81a827720b54b16038806d082210ac79b52c380de141295dd1df063d4a9606b80d300de4a942d852b78a524ac636c918ca55701bc25b8504a55324444e1825111994a9625f8504a5470354069807100de0d1436d86f707054a861b1872b071a4a7640388ac9e9b09ac7a64e7186be39c294dc0710ce618b294cc41b1ff54a5e20d8fd8a52b01c420d827520f93c961398f24a523106c81652878e7e093a81bc57b0e413cb6038806d250e4a4481b82751e594a46038806d04de09ec79d528780e2) (q (ReplayFast.packedGroup 6 0x3c1ff4f078d7a0d2a3b0c0512519001e00387609e0712740f287330b61096e10b825a9dfb1b7c25f85a509fd3bce86890e10c9a4242777c1010bad105e37285e90c4910362068416905f10347c5882f1f1d10362068ef294730f441e78a3899d700e46754557823e155a672c06d01ee3392776c42b0b8e12b274cc4b90abd3a2e35f88791d0f17c401b4d638d9246dc3934d4b8b3207e2675c0e31d1601da66ec1dd0672045c40b8161235612fc40f86df09fd336624c85590b61271e2c0835f1c1d22ce371862490ff07fc1ae874507511fce17082628faf49241ff47538cba17f2205c6cb0bc648fc37643fd862644aa1d1c65d224d06862c381ba80c7018c0d0806f00da3c1c78041a18342018c037841525310e7e2c284ec850f15ac25984d484af0e5c34442538ad612cc66e42118e4e447437741f1808233ba0cfc1231c79018e0d0819f0fae102c1088253073e05cc038806d00c60e8c78c828700da01c40b98f190382095a031c40b0a4606840cf87d708160844129839f0826121c0b9850b020e018c2948f21038203cc14392791166271c91a8e8710f61edc16681f10eca1bc21cfc173020e01c40368f831e763c7c24683b9038249e43d292f1080a18647c5425384a6102c203802900320e7c28e83f2873f102c12982110fae05cc0cf810700da117423a83fd0ea63c7c0e0839e8ea7067c020821108161f5c0b980e91e4207041438cee87fb08440d0806d1dda104c777439f90fe3dfa1b5c6a70d42142215ec2410c190ac62c3847e84af07bc0e081070fe5094e78182118342106c20a819f08161f5c0b9807104a6095c1089085056203ac20a803b020e3cb466c42b1873e101c20784150562106c03a90ab05723c72108c415083608447e080eb007600640138f790f3a498c1b5809c8423106c20a803b020e01c415e90850422414215ec0eb082a01c47d293051f39095e20a929084230844136808b01c64ccc3b69227242e1d4c93c83fd0176095a129c1a10fae102c20d841502e640b40d0841b082a102c0cf8107080e094c27082bd109600a400c83f308ba00ec3ce92631ef63f02129c58704a5337695384d484a70684207841500e241e40e080eb033e00ec08380d700c600a42bd845321e6024424683b9109621ec3ce87a50eae4bc4129840485630ac4750440b88160682478c06f0a02035c0698e4125f216c2452c123036120163a0872088ef204c40242bd8052006423b82bc911307043cac10724f117460e281ee894b073c93c41a19dfa0684864842d218906860d08ef31df906860b981a0851716147b141a183423bf4813842d2051068677e806f03420a2c0e08ff5085a3fda145cefd033e01c4037828b20fa3fd4852839f820e0e7a145cefd033e03ac038842d050e07bc3db927d214e0a2c84041a199d617441438efd085a10840cf80eb0076048c20380d5018a00a400c88a5020e07040d0839703de1edc18787951ce2049c26483f321e10a1e2d984a48343068477e85d1085a23c40cf88a5020e03ac01d812301aa22241c48cdd0992161409381bb0f220a1c93592270ee6358c999904a99bb101c0cf8efd0ba2108421688f1114a041c4448389024603540628029003243c41f98e71061d23c60389080914b01bc7fb48899a960cac87245d19dfa067c038806f218a41f47fa81070ba20e241cb92a91a951746091806f1fea041c075803b080e0354062802900320c3c73890fd084e4a54876807707e61dbc2648cdc873f222414542bd89c20fca15dc57908f9068677e819f03421c7c38c85db0b6603ac01d806f05760af403b87730f5e07bc0e081bf1fbd0af61ae835f01aa031445242bb8b2a4bea0d0cceb0342067c09181b103421c7c38e87191dfa01b4351819f057a23c425288cd0ba20e7c15d48f181d600ec06a80d300e201bc83e8ff5202641340e0826d06da21dc1c4832706560df487141a19dfa01c40d088f11f763e8c2528e9926223eaa74cc0711f461c7c38e806d0d460354062839f119a0c3c13682b71f3533ae0cf8123178b01bc036817691e3067c0d088f11dfa00ec5e284a500e241f406a80c5004e0d7c1ae8293212633ac18790a499d703ac01d8e98978b070407580d5018a33ac5e2829b06ba229618788a50ba123c60378fef1fea3e4c25280d500de009c1af829311e23f9c14f82a30e3e1c7403686a3114a3c748214f79820e212a15dc0d5018a0aea2e8c5d1206a09b48214f758032009c6bc8e04914b00644524f1d81aa03141cf830e9dfb01b40cf8f531eea3c747c48f790b6601b40378efd0382041c93c92350f6e03cc0f74f8980da01bc77e819f1ea63dd478e81c1020e49e491a87b71ef203cc0f784a58b7e12927c3c08f042e1d5a7bfc0411ef7039404f4f7580da3dd40b98f7a9eeb01b44178f789ee7161470e42bd8032009c15e824099c301040728ce09ee3160c7b1c4b709d93c0e0368f031eda3de420f8f7e9e073d447814f5b80e23d5e371862a9ea3104c9864f0b854e0282778c88b0de1398e2c787cd0f49067e3eb819f02da3bc21d1c07100da3cec0798f18873f0e8c1cf4d1380de1ae43568508937f1fc419247d780da26fc68987d71ead344e4df841525cd26fe862806d209d067e0cf85891d61267637684e5a3220c82205c06d081a105c20584111f15103620c89be8817) (ReplayFast.packedGroup 6 0x23aa9c8d2bf271f449c442869b24cd4e3634892baa1db43b4378538b8a16048c70e4c518ae215a46285389847208dc4fc51958a3646529c3c51b09cd4e161708682a7074e0c2b6856918bd4e0e64c857118a94e065a68bf106c632929bfc23915f54df611c823714013d8e3a78f62a6f7128c2e449f7847227da7bcc6371ef2318a9bccaf9046629ea816cd9f0f361a4481653778d9632ca635c6c90d9631aa9bac23314e54cbe99786029d171b8c74553478cae4d1a99cc0dd267116e624d86848b6b0d8c2dc85c30b6a0e3c94e872a8b730d8c25e8205110616e488d872aa6e71b947455371995a15c4633536f8cee0982899c2f722654db663c856d18994dae32c865718894da63e384590936407c15e53678e9e1a029b2cadf0ad22b829b1c239267d4d863b286eca6bf19dc0fc535da2de48629adc6571d6a48b2994c2f32651474632f87a690c7474443149ef847208dc4f751978b0e465a8a8d1512459444e3f89112a6b315ac2b98c56a6af16042ea53558d96367a9a9c6650d9e1c9a9a8c4b32241379e189887d1bcd4d3e1e88698989f15ac2b9856f189d4d362b5856f19354d2e2878b50a693142c21c53478cb62ae29a2c49b0d014d0e2bf85d4a6831ac435d8624a67f08cc52f533d846e280a99dc6850c5217c43c3533981960c3c34253378a16174a998c3130da61d7a700c60f0c160fb470053218cc64c82997d1df06494b969728688a5ef4bdc34448518a5221428a6c6e722994cb611c92a9a55212f2995c4bf241123ce373814711e54ca60f48390a64f18f46db53258daa1cd23ffc6630ffd4c8e15e9322a31b198c34045338a66463297fc6cb25fd4c8e7248454a6430bcc342531f84724c6e189831e937f26fc38653198e8e1a02989d3090c521a1420b8830a62308e419253058cae4c4215ec03500420af2724c0dd01964c12631c5e70cca194257dce490e192b6657d865f0cba2b6257dcafb0cc2318a988c65b0cb22b52987c12309ad4c36357855ea60b0c3c98142bd87860eec15e519f8a1e135a5eec6590cae2f7226bd19f09ad46468c886eaa607126c34352ff8c621bb297dc7ef0fe22034386869509b54be632e840a9e2f3c5c26d52e78866014c21c50fb896643ea963c06312e14b1638085e50cae45442ff52a986264bd294fc7010bca195c3ff529b8bd21b8c35f52978e0a4a5a53ec6430c6e29f294cd0ed0ddd4a5e36f86bea52b00cc89b5291832e17626dec7411b794a36031897ea503018c4bd495d80c62572102c363040925e60318978a4f700c4019829901ba44da6cdc0d901b6366a8e7d1ab239d495e0ee83829bb3143c6ec86f0a4ab0c4c191525387c620da926c4ff247f1ae44594d978cae365a91ec1471e4148ee34e831ea4631b441b18728a4531b3437651f383ea037a8f2c3c3226d37662c38885254e37628dbc74d0d0146b63a28734a34f1b8c27f462f8dc618ba87dc7010bce1b2c43e90faa32b1b6427f5181a26e40d61e183bb22d508a6114821b0c15366e14c8035226d152e364850f1b36152a454d035115145b62618036a2b3051c280512b8a1e1444613512987c6484226bc6ef110a463c95384d6a24b0f1c30650ffa5ea1bc27fac6ff1fe943ee44286ec9ef31b247bc886ca1eb221437850f38f4e1e6c4429177258a1bb2878c49b24a644da877c5e921dd391e72384daa1df1b5c31250eda18622122a5c4b30a95438e26186be905f0504284440d881a20ba862c50b0a0138d6261814b1c6942f62c589c2a14b476473a8390a127008412350858e9a176a840c6a10e41137628784dca0ff009c06a8298a0fb0c1c1634e658d82399283cd16d0de1414675c86ee8cab179c3328654a09f035401b47678ece1352826c05f09010f961f28480a0971fc41904205840a12f2821c3e3086d40d644392bea05b45dc190502783a6037a80fc30923f5404e1f684809feb1e9c44292be9fdf1bfc3d3888524313f9e286850f18613f7e44286ea9fa713748ca83249f83018c4b54fbb85d61a0a7d5cbb50cca2eea714c7010cae38a226bcf1709ad38a62f28e289f4b1bfc3648d9e9f474a7c3784f9d86b239ea451c0251dcd19be07788a2892312443374f9b8b0249326a3c1c91a8d3bb60778eec881718c42054f8781ca07c27bdc0ef2501207e0ef881e9e1703ac0f74e8f83ca3a3a672c09319c9010e0218f0a9ea301a47c34ec588363d426e1c1cb24a936de32b92309b6b1b1491d4cd581d233526d3c2e31d89368e3a191288f5704343d5454f8ad2153a68ec0e91a39336616a860890cf03cc433485f80d6217a42cc03910b123c60ef8cd890c338f447848378b0e2182416c74f2249180e32b86028b9f07848ac444186c61caa17fc06705fd0a3e071828e874b03ec41b407580ea20b2166c08d012236dc6da808f1b4e4b8c6d18d831b861acc3558f7a804b009c06a8299004a034c8d6922900de01b422083a5021a1a8c014870701ae44dc379848d0b9e01c429b82cd0e0a071c00891f324e249ec1c34f2d8e8a3cb22abc1df0aad174e39f85d29f2719848f24f8d8e8248f23e7c04d0f9d3e2e06e8454800f18740034f898a3234d27c1c49d05d6037a7bdc61d0c5e25127bcc8870dd93d8e103921e9e7708641304f2d86e64972790c5270a0108d631a82350cbe399a78fc2e104cd3c7610c82649e33)))) (q (q (ReplayFast.packedGroup 6 0x2f2c3328bc6a9171bfc4548bcb170e11cc5cb50d7a1ae1c948595489998630fc9ec8c7108e719642518472a90b4ed4a428bbaa90f15bc2b88c4ca90b2f3c378888d10262e642b885c909462e22237c65908dd520e0cc811702ed520613b826b1e6951fe8c18e4ca8fb06440fa81b4a8f70bac114c2290531473613891cca8f30d6486d54779eba4284138906c9393063c09481f5036126be4d789e90a1e2722a3ad20528e71b9c261831b0d7d51c6a3887268977161425d8037025613a2a34c50d170d512e6098cc18a22143c5bf4bf18ff62fc45fd4ca199422a3461f863b198132866098839050e29c431c8ca0a59f1bbc9678c12a76b51a4a2593b4869b3c0c2d881e30699050e0a18178a8db51b45d15471a4622c54a37c58b162551b65cb83cb170d20ce5dc8baf0b1620ca9f8c6e723354dee442888d254e204c9f88287183231349bd8c82a7e3326c62b93f10b9151ae05891b8a767051c1a24fb79eb233ac7db4be9a7662d225ebc50f16212f465e88bd717d214345fd4bd197a214442878bd2a8d330fc64a850d196d512e288850f18554db69b6921897e32fc4a25546796d2486444292a728cb0a1c5b54f49a0b240fc7a4546386c62c72422cba3175e2e5c5dc8845170d2fc65f8858b17f551865b5856d16cd2d365a68b3b16922cb44228b54a6db4db444292a716220a1c589545f82e606eaa2ec31b068d516e0fe8086a3e707f48f95459a882416413a8f48a8af06dc0b381b8a8ab46ac0d854538af61572a28d0c91eba43547dc841510b10f1626083c4a89f0c4c58a544d96ca2dac5b3884516d12c7e98d8b1e9173246445c86391239512e5f08bf117d221145eb5449a1fe32daa23c1190a09383e2c08e0ea88b01bc06983830689510e263855ea88309cc13e8f34915322a47c8543f9a461ecaa1ec0a705854db61b1883ca6b34d649b6444d889a450aa1dc47d089b3624226914aa8730f3c8a854378bca486a9c8c239272150d603188e6a8670a1421e8652a86317542ef859f03f150be2f28650966315ac2b98b30a85b0804a0e542b8ada367aa14c2e30709509e28f8432a84b1bfc3808c92a8470d8c1c647658eca12f2606c3d1181950862cd8f8ca83f148c6ab541d8a3e38b26abc7431aad31de93180a28a671b5c2994c5598aa15ac2b68c4a98ab31dc2b98c54981b0f3c606473b8b3e1cea6e7c7430b02373aa0dc74f0755505e18994171d5d50663a79175075d505e28584e902461faa9c6d38d0bfd505637186bf1d0f17bc743541387c211e2a08c15d1e41503e31f8a7aa81b1f0c3dd50518d924142778cef10bfd296e2b78a5aa817197c32b8b06a813143c2b78c5d0f4e4d442fd90f4a80f08e462e54058e8219cc34054038e821cda778c7db1de149763a0925ca80318c431f8a749bcf1b346f34ae78cbe195c573539f8cf645d49cf80dea7ff048c70e53fd8e8e4fca9a6d34d19054fee05781a0a67b08e499e49f7846e27da9fcc56f0ad231e28c5c1830369387628d8e1c90fb178c43e45298a52462a9fbc7470dae4fd61aa86f4a7e71b6428d917aa7e3128c61045258a4a1be29f7c56f26c945fe220917f26354fb611b91baa2a31c048a851bba636477c8dd52bb84724aec8dd461f84a2187a9c3c15302b206d2419c83310454c161e3938695b34c1456c53eb85de088a9f4d16b27cf017c12053e58dde447439453e38e8e093a9f0c4990f8d476e26086be8a7b14f47bc4855a3b62042422c3cb0946143442a8286906721144198286a7bf14a42e953dda40a45aa9edc05f236746cc1f94dbb82e636ea9ecc6ff0e02330a9ebc49908a94f5611990fea7a719e434053d191664f3e1778260a79b19d48ba53cb86261faa9e4c2130eb21f443044c4f95a23e92620c3511c1520d62c48f208ff7313c620446f896610fc28683cb0946135423787fb10694f1e116860ca33b1b348ce4b399672198432c8a9896732ce432d8a90a33b467414353c587960a1a8b7d16f0ddd2b3e56786610cb22b9a567cc490cb62b3a411c4b310454f0e0da81b901f202ca9e0c14706994efe56686371609325e00f803507e531ce3818701192d310e1e58c389883310c2b885691881310e621856d18e5094e1298ad0a29b1b0c8a6539d887e152a9cac701272931766dc87f1063e1a5c3488d9e95a34e7432c865b15a12b4e62e86590cb62b4a62ecc5d0cc22bd2609cc130c6e18e451d53bd89aa20e641c880d0fe2223488a47678d3a1a443b34c139826190c53053bb8d9a1b2c5a253b98bda09029dbc05b0371404e2c380af20254ed6641851318314ece5aa850d16590cbe18986cd065d32662b7856b19312f465e88be4a7630bdc1c64bd18a262f429d7cb410a222c9a5f5c56b17d513762b784dc96c31b2436686cb16c11e262c2812f0f123f840dc4d1381a616c468953ad812a024c0dc53ab83fa06ec07b81789b73223c6dc53a985be0a4a093c12723ba07ba9d3c6c310094e961f593a3877611529d0d3a10cb2196c56e53a196121984637523980ce48e2636cc6d0cb2196c56d4c6d960e1984636539f84060eaa9cecaef0cc2314a9cdc233063d4e1e25b93868a7b18dc95f8ff51106446c29e9352a733087c1205397830615429cac6ff0e06328a9c9c23326354d463819350a64b0eec22c473f8e7e4c928cac4b7232940b6816868b0d2e) (ReplayFast.packedGroup 6 0x482076c47105361a1402c8e4d214602cc1ee86890e321c5c779944926a603b42a2ccc127a903b614d80590482086411690a3016611743318e4d078e1f3c2a2840d170e1bfc3e7809b0d9208443778589110a220c3ec92a722361ca40e880ed18260a1c2e487a709aa196c2589453183d1726385856f055a2f4c17b8a3e81db44247c7910b210e42b4048848500ca03b416c82588a8b0a6c02c82410432087472685450cc60f1c3e786c3288a1724519837f06b240fca2c8a2ca07f0d6481f90b894674f049f882f124ae36ea2e4ce4d078e1f3c36486ef110a220c953911b0e520d849e085c906b251c46099459050e28caa24c29b00b2393485180b307ba15141e387cf0d864ed49a9822d0482215ca22840d26ab306461e8c39185615bc380865b26aa30faa22d3bf1e91215e9da8ca110ad4d4e2a2809326a517261e385c9207d215e9da934d10ae1a3ca228c9509663292a22d3950de2367c442865b254e324c1438ca29437286c502503fa07e50d6a318b74a07f33049b685890e4a3d2481f536d9152524281fd36d28cd2fee5fd8f27207e40c29fcc4b928a54f961198280a7ab2e8ca348bb8998333045ce851316f54de689092eb8cb62f2a42bd395269a4bac661885719294bae37892eb11094d369fc934ca5d74a9c26a87a70cb6324a869c0c9018e0e0a779c063124d2c0e9e086bd160d215e32d91208b930164049850b27824ecc188816d02e617241ee8af725024f5461445c986360c6435e83c70f9e026c71c858910ae1722393d48d0e4d206e1198a2c8b931624a4244a385361bc4446881326f208cca4385c909462962238c0590f9e1b0c238881b01f602cc187847507ba035406c80dd05be0b9417082e3018237dc7078ef295bf2b7c3218b029de71f3c36192eb04820874550840d27820d6477988ab277e4f9486b90d2a7cb104c2168f52a77f13c427a821e9de73bcc864906d21c2187458052eb8b0e1f3c049860b1c021ae435d86ad1abe0d640949483031620ba6afd45d069e045c9c34b0b8dce438a40dd47f10352c0e31b89fc95bf2c0c31d8a0091574efc585481b88e250d4344874d0e2e1c3c342866300b21f3c04990a301660fac1ee8adf06b24f94116824125d63c7440d88ab0a162b2c2068ac3958a143c56148ab86b222aca2c89eb2552280240dc031103606640ce81df2356357c0bb53e58d0a1a243a687170e1e4d4e3058e010d721ab441791cd903612740ef81930b612b7ea1a866300b20f1c36193530c1608b4120821d27ca3d2437386bf09624bd48e68ca115621b2460986ef042222149538adf050e2bb28e6d1cd15654f9640d85570dce087a9a9c05901261ae435d85eb0bda00dc53c8e39103612740c9834ca3af1b3c108507796c2367a57bc31920ed2ba603880d528892b2e5658af70a1a2ba2583c6e7028e1412367caad0cca2aba230cab308c2300c58386651605118637f8d63160e2b6c581872715ee31b42f386cf08c2475a97ac50b22b1473655886c904221bac44292a715522b7e9f7858b09aa2b7a8d2c13f02f1428e06480cb0cf93d2625f945297f752047a4447197f60ae42388e4d0b724e9284fd11121d61c948875077863600da238d18308e13fb606a8f6b8cfa1a12658d0a31ed609c483b48ab9eba432485090df21aa41b4455841504e20d84523883d1491286e1b18a1a9853018c4604a7985de098a455cf5d21a2424485090b920da01940768091091e0b2c0e891cc88e31b0c1af8bfb057222ac15a823d0162389423848ab8e9a383c3418545a34a0042239c6c927c911c611683c70f9e1a1434486630e1e1c5c239840d08e22f449da85450ac6206c90484ff0d8e51c4453918f26362c3240dc49d0316036433e4545833206740bc8181028e0d62238c22d0f9e026c40d84710b1248241bf8f1d06b241a48478f5921b6427c86390b5011e07442a244718dfe084439384711851206e60c8c2b187a30fc607856f0cb23172239c66300b20fcc8b2822d078e1f3c28584731036514c71c837f1e3a0d6418e88790d8e13e44558a790dde2fc4a3190b9213a417c8588f4f1fda42bc04881cf0a8929e64428883254e446ca38946516d122ae85b821128c62fc240dc6ff0a16198c8b2805907e60f1c3e7809b0b12127427a867d10f203640c58199033a215c108872708e230a4658863b14f111c645388ab1036204c5cb857108c2172423884a30cb230ea108c6c904211c9e39386cf178d11864558813223615c42e48461112911ce02c83f3013611cc285805907e60f1c04d8ca128a613d443c831125ea30ac659863b14f54bd6a439489290e304c41c84d50d1e4bd437744738a160f1c5cc935328a638e43fd8359177611cc86890d508c231729a9c50b078e13d443c831128922e64a4390ff08e7330c61f93d908e530162f6860a97f3161425c8563033a39025fbcbf90cca2fda5fdd18317f5300e95f8d63111a204c3b88fab0ae2523c2e44bfb80b202c45f0c3f30bd6182a3b5c6ff292230145fd8c0317c24d4c2b886590ed552466b192d196e619945b848a9a57e270c441836322362c6c9a98b1890af0c7442b814725a1215e42b88a91f573eac5db48a991522ee242bc857291715bc2b88b8a90af522c42b85c9291a523e37f86c91b661dc4251865917091dc63b88b9490af215c44392bf291b)) (q (ReplayFast.packedGroup 6 0xaf489b4979808a335241fc6c306ba1c84359882d107e18321ccc74f06ba01d4361839912f21c845f88309241e4af25f8c1ff107d0a5e10d8296907f0d740db81bb17e220fa29fc53f0cd525e60ff8978987f1aec10e93e892f30e643a7835d00ea25e4184823d199a0b0a568c1dd235525e62c3839912f204b412080350bda0fcc8b549798af6161c1cc874f00ea06c443991ab01b6076c0ef80d91c4a1a0433e86e30a1121ce0188d8a908b017c8b543998e9e0d7403a86c307321c84359860d03fe20b601281b7037602545f88113251e017400886fd877600da1ccc1ff073119ae5698ff48a7f358c2c58ad11fe90e961d28ad31fde2ee21d2c3a5108a2eba29bc50f159e3fd2076cc9501da32da1d2c9c30b16313a1ccc07526ce4c242c3857b0e9e182c30786890bd6459418283f30cfa036c02e945485fb29741288c7c85f709b41b6425786120b1a076ccc3187e31c42378ca480eb03b43a786c306ba14dc2c287210e0e1acc03a8e1526d200443e7825707321e7a12bc0ed0e9e1b0c1ae85850e420044359860d00b2385412b882d074a02ca12bc0ed0e9e1b0c1ae85850e421f3c439407581da1d3c361835d0a6e161439087cf0f3e095c3a786c306ba161439092ed0a7e023c383838100220b549b486a30dfa117405883eb00d6121c15e82fd0cd601d40d1840903a20bec12c48458b16211229bc0ed0a6e25e42c3860f00b22f82666c78d075525e63a7835d0f9e1b0c39086b30f3e1834726887380220e5c3f0d28b0b2514de02b80ed0e9e1f3c29b87e10b0e0fcc01a83b504811f86726874f06ba1b0c390879f04ae004229bc0ed0e9e0d743e786c30a6e06bc0ce87210f3e1aac35a835d02da4e1c2824537a42203b43a787cf05fa161c4bc83b586121a221d6d2a7174a2ec45c4887317310bf697680570e9e0d741c486c30e421c1c335879f0a7e0eb40248ccd04820a6c058830926d2164c00886f3059648941cc83b50a6e06d493891e905fa04147a887e0999b0d745f881ff03692fc601a80310e0e46ac8f480db16ab44e400843c18782114a4bcc057016603ec85191fa81db03b43078b55057208f402b89790b0a03b4908809322d61ae42f584ed0256357a5aac057199913669d7851309b12d365f887fb27020d8c5aa858b16993fb63b886611f4a15cc2b68b9a9f1f0d1c0b0834e9ef316548424e31828e4fc47188f1b85da098a689c2f10cf92fe65b8863716c925e65fc805712f2333607682410bda45aa5e9d3b517a5215e3fd885697a74d349ca93a11f462f3a411c3630e4a2c4c588882316292ce69b6858928a610f496892bf110a21ac54f8b7116e6179c32d865094670d8c59c8b1b161a3de458c442f885e3c6a4bcc0ed0d860d7c4bc8e0f0d6645aa4bccbd30bda1ab435c8a33015a02c4076809312f2142c6668b2716064a9401b4ccd8bda02b40589211012633324bccbd30bda28cc05680b10126344c5938037251a25e47e080632502259c96386590ade3e92666cccd0c1d357e8a98fed006d344e0588bd3146617b405680ed2422024c5fc8ccd85721a2438b882f88b21ab435986b9199a20bc8e68684999b454c689803697f303b43074b278af62c9a5e9c0ed22d522a6a27946f11512cb685a90d90e4a4372593c4c703262c0c591d3d70ac52c0e2bd94530abe11540c99152946703b42f5916a918306442af485796d22d945b68b6b16e611bc5b344df80c62fec46044d996462c9c2878b2c89232b7c4f8440d8c722b1a0d5c1af03560602076c0ed261210343a6849105721a2225dc24104323d5a206c0ed2612016404986c309b2103442b858507d60f7c7f080c5018e032c07d84bb0d1200c410e870f0e324e945fc91ab2786137c745485789b2103407685e9261201643618241006a0fcc0548a33061e215a519d309043217a433b862e90af016412082190d121c3c42b86af0c55215e02c8241043a00c401380931d151036076930900b21f3c04980b1047a0ae434286750d121c5c42b83df09764e94942928d12f22fe420686af0dca1bfc4b6896712e225ec48485690cb2505a42bc0ed26120ae4058823d0d121c3c2f4805901261b0c1f991651c4a00a43718e8b0a0a18ac1a0831c89b3460c26c48398dca2bdc35f44d981da17a498486e309b20ae407d830f0cee0b8431344d981da1b8c2f4930900b213642e4c241043218aa26cc0ed26121b8c2f48f5b0a1608b41e3809306be02c4053823d1c4a189431586630cee19d413080df1c721a240ef81f50b12169c38b81b502461fec238c8450ff608449bd86ef0d1e1fec41c84d9205a313432c8c9281db11c414d80ed0e9a124634492e525ad03b6238829b01da0fac7f080fb21461a12225c6430c722e0a16fc03b00f103b6238829b00b20f1c3e786c31c9a03b417980fb01660c3c22e83dd01aa036416482df05ca0b841718df7018217241168241043a112c726849117a24ed46608b0328c633345f4449189224f041ac444b843a00c4116850b288a4f049df939523560d6442b903f1466112c5d19381193212cc9bc444ba11a4034858905f215e42dc85d85470c9a185c2254a338d92304c3778885111e4a9c403828716d6508c58945c98b0e1f3c049860b1c021ae435d86ad1abe0d642e44491a1ba436c84790c7219e0ee430a864d092117260a081292906) (q (ReplayFast.packedGroup 6 0x1843a682cd264607c42068d61089507c63a693231ac216cc36486ef111e201c442886b0fb20d9449b82bd0e160d1c7f682f704664b849d882ad05224a6487f81c301ca1a6c0f884670ca10d9636486ef110a4a9c5528287154d0c565e38b870c7628b2148c70b257e223c4038885231e1f6418f8347062a0bdc97093b1055a0aa40e1836501ca0a44a1f81ee857b3fbc3308ded110a463c5c582bd0ece0c7a49bc93714632da42b98b66926f37b4442918f1fde19845ec8a310ece4e6a42bc70117991c9e330865b17291c962b4857117191bf69c184bb8dfe2f2c5cb8baf087e12ea030d18300c1112e22585b9945628a450e8a230cb614f2251c6610cb62f7a248c49b26710af61198a1e852f1b8c871406180c22f3c15e806127b24a0436184a324224c241e383ed10e630fc120802d15620a5c24844a3857a01849ec839900ea2ac4251847f087a16e2251c81b078e4f6425145b997462ee42b784bb9796196c44a87d318c62f1a251cba3177215bc251923b26f1128e3f892eb0e1912465d18c9926f212cc5d742bd80c22f3c03093d918da11843d388a7141a0af4712849128a616243934491964a11862308c810ae2312a230c56f0ae6317a15ec2bd08b20b3459c93d7065216e2217d0891f4e40ea1d2d487190615cc63042bb81321bf2030c2bb073201d4030842f141a11f49848a0d24220fb4120802d187e21cc94683a4885f01841cc8075094610bc23e84a31c4a4e845e98ab328a64d542c48856885f0aec5198061073201d43788ab3092210bc478893728ad10be442918f0e4901860309211261217a450683ed09750e963618a33052f1c1c21740618576118415d83a500c20b345fc84bf1c720a5c6f68883223648c43d445b99c4a514c2dc8b3880c30aec03084618b12084414bc6630d0901861d28f4907320e9465b91ed059a3bcc15d8075057a0184700829708c212fc71c835923f911861cc83a5196e0b3477991ed057a01847008c3f057601d454f84810e0e1b0c30386850cc620f45ea866a80c30af41d282bb07320b3403a84610d121c6403043a58d920aec1cc8075146611f41d24491a15a3f0c153829f20a60a5c84d43a585760e6403a86890ff61c641d2849101b2036c7b544918922183c8b588730bda46ac9db824089230f1c8b291cf259d103656f840d092128ce15e85b9226d1dc63838cc28e4b12fc71c87248cd70d8c5474347943e15cc510406181ba036c1c1849b27ae01840db81b902ce05945964061a7ae037406d83830cd61dc465b843d00c208b41a381bb024643b21a3c6f1111e201c0f4838f245628ca030c0dd0de2223c403860d0d761ab42f6915304c62c7c0f48197071e0184519816f068d2c7e09681ba8cd748ac33548ab836e05940dc4771a7ae10f4378888f100e0fcc02e81bb037207a42ad8771071e38e451947719c7219aa3b5c56f0b991b3e06180cf061d031606280d5061d118622a85eb1c950aee1668329073201d436184610576484498483dd07da21cc61f8241004e00b4367847c857711841cc807508fa1dc415d86ef0de21b2c61c8643150d0aee166877106520af489b8ef307020aec230859305e60e6403a8885111e463c403839103d21dac1168ff3187e4f0458f4771859a0ca415e91371de60e0415d846105e60e6403a8ded111e201c1c881e90ed608b43b847a9940a18e458c47719bda22148c78df70342048c192476b813238040c98df7036d1c965598a2f04662c7a15dc461059a0e6403a895d057611f4984921107da09040168c3f10e60f7419486c30d9f44dc89c842f897e3a2a15dc2cd16ee1b3c230807505760b341c08593085e2fe4392858929211c9684f817321be438439290b8885f0af4166838108c2164c1cc8df701320b344ae8075034206dc8098113006e380410e82190ec62fe49e0842e8d9f3254230c2cd06521d6c179839900ea283459c83810ed638946fb846103d21b3c9d083911006201c4438db90dde521c9bb46cfa5be37b2230c1b70376044c09191ab28a616243678461094722ac9aa86430c6e2a1a230c46126aa128c87646cf8dfe300c1088c130ee21b3c7d586610f51215e2518b9918ba15cc5d2476b859a28341c0832916721d6c1cc807516ee37b444688131c4a37dc66681e910ae514c2c482110ed62fdc4988c12999b2ddc0db81bb022646aca29858917f21daa661caf717a932de0c9944297ab12fc91b442fa6da0d6478f90d7085e16fc5b6442f885e4074811901b0c3a2f5264ac2cd06520e6403a8bf108f931c639092db036d313e0c5856096730af422a432981ba0ca2335c4bf167114de9da944b0a6e19aa506d21127b64c2229fc05328b50e961d28bd287330e6450643a5874a2c9460187250a7d2c966368ba328da4d445d74a0d8e2e1a2241fcc250c7228fa3f2cded1826221444192a722360a1c9188b250c8628323adc0d923e90e6616685870b0a1c5c1cc868107024f6c9084593a1a63a7a1ccc2cd0e2e4c243408381a1463422194c0cb061d0b3603a86c306ba1d3c1668581040e383c0db81bb107e4a3c99a42cd8e9e0d741c480750d860e642c287210e0e313c14d830904ae483c161823f047a00441d592e30532360c93d945b1b364c0c92382c90eb646ac2c983810d4616c424a82cd25060ca43f24c4f8e9e16140ff883e97e3) (ReplayFast.packedGroup 6 0xf1c1af82cd00ea1b0c38b87110ace15ec2c0840d06061d8c0e98f5710624dcc20b83410cc619d48f9817702fe048c2858e390b1211c20e9c3590dca4dcc19a862a81db074c8d540c180c20d7c03a86c30182161c1b3807500c20a4494080c1073208f411f858706be03b416180970532037418a82b122d617ac8f28037032604a40dc431580c201d41af80ed05860a4494080c1073208f414c80dd01b2025c11f8587078e0f7401b81290372060c08b8193179e2e8c2d890c5106503b603a80c10b0e12040608075059a01841cc8763047a08fc148858725020d7c14d946b0576130c18a40c180ea01841af80c1058e0b0c10d844a81830a44030835f05360b3403a86c306060304236860f047e08f43b18ff3075a45ac35d85eb2502119c9f880ed1a422c9c01b40ed88c212ec076446d81820a44030829b059a01d42b3857b0b0213a43b18ff301da45ac25d86bb047a11b471844e98c1e0306148806106be0a6c16680750a6e1d8c71280c1062b16e418a945081830a44030835f0d8614dc7f98763250208f48b2823f057603047078461059a3894181829b00ea1c5c2bd80ed09d238e425dc35906fe12ea274c681093a19f225dcb4d0975127e0eb81b087330d7c27c4291852201841af80750a6e08fc11e849f0586025c83f829901ba0e64158916b0d721aec2f591e5006e064c2744399852214dc030823d00ea0d7c24f82c3053203242a482e920fe447c04b86c30a7e08fc116858705360b341e383dd006e04a42618141037216e41a28183032612ec29e906d1f7242841cc8f5c893f0a442c38075090201d41668061052214dc361835f0a7e08f411f83dd093d14fe2c383678a460d9a24fc3c71fe61d8c181822d0b0e0d7c14d849f28d60264a28944b0a7e515c0c19257276612ec5fc853d032600dc9468363117114f6a258b610dde22145fc92b91942208c3f2449f88ce1af42dc444ba5aa0a641758684875b1d341008e0f1aea06dc638870702522b4406d87c700210a46148806106be01d436183ad0e9a080429185d90b3a31c21d6c075059a0184148835f09f208f411f822d0536127c8b586bb0d5a17ac2a282c306061d8c7f9846723360dfc25d83ad1a422c9c7798036875b1fec1d6844b06c6330429e446786b2119c4554545812e4b5483f8037164e20ba24fc2cd00ea01841488e2506be13e411e823f05361b0c1e391650c0e0fcc725802f0052151416183030ec63fcc06087210cfe16e4a28944b0a7e515c92b93b316c20c7469c84f528a6127c3fd8123259d16e61ac86e7028e14140b6945e8a8b4b54a3d86848a7f1d8c7f990db1eb23edc13a9068873309c4675429185220b342c0857b0ace1c5c030835f053601d429b822d047a0eb4225840d0ec63fcc1168e2507320dfc25d836309b214f63d488a921fd12ee25d90b88a6f01841af807509f3301409344e98252050409044bb9f5e417c7a7827519d5127e27c8177093e47ca1d6d3b5075a221437786f118d61b2c6508c43182510361618fbb05310a46166807500c20d7c148840d06b245ac236c7170d721aec583868902da05cc1818ff30362119e92b93c088972db45b5858b2899103616282c70c1a0c0c2f68298877b1b9c8ed42bd8252191a148c5810af6159c030835f00ea0f1c14893b5057a00d4093822d075a328487a4291859a0d6438b8291077a0e663738e39028e14142c4850b231a0842148c06106be01d414842bd86be0a461f9801f047e049e16282c706060a62062c24104324fc2030c0c524221034984805f00c20e6403a86c310e6090461f8027005a0af42858127052110360629211261201841cc82cd00ea017c28593db0482009c01685450e9a450c2ef92e51c9247ca1b3c74d1c1e1c1ca1d85d486cb3f04031850f12e10d1e2ca8dd4818b03143a680610a160e6496041f1a0923ee41519090833715ac2b68bd8818b0314030850b0732066c1cc8061018a4f542858cc103370fac69a40c580c203148c193b4818b0314030850b03e2066c9ea41f1818a01842858cc1033704bc72040c580c2142c1cc819b1a6a03120cdc19b059a1c640f8419b859a01841cc80c50a161e240cd86b91b81066e30588732356036406d875b1ed5049e35a882d09d214fc0b2879e818b1fec29b86fd156101861cc82cd00ea01843a6812723aa450c34492e51c9203140fc8f791b11049e09393092422017c2f486c300c20e6403a93db10e6090461f8027005a08640cd82bd8e260a4625b8e8a8337383c35592d9105a4d7c31341278d8601843a68399059a01d4093913f22860f747248d892272383c2ca819a83e30a446fb419ba10a066c765412780c2049c42b93a10e9a0b349918bcf1ac207c2148c3810d1107c65cc8bc917621b2ca154127859a01843a69323024e2ac46b08baf172e15b425d4127859a01843a6932303e213242d982911ac20af46f6888f100e22148c787d90d9216e439382f727624b841b3823325320c7c156831701ca010409342bd894651847d24291a3ae16249fc8aaf154e2a8c5568aa10cb214f20f8c0610e9a0b340f893231ac107c60f882cd00c216cc14882bd068e1b24377888f100e22143ec8fed0b721c9c2258211107a08cc17b92e11f4a074494c82ad08da3e1a1a3c4a314623e9215ecaa515460f2c55041f183e20a4662a8b2483e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9435087150d821b1435388c714be2324532863d0c6228ec5308cf98a0a189427f81e3093a19dc06f868901fe10e230fc6d30c3d33ae4b18f1f0d0533968368ff1065642e266ac6c506be453a666c23912a91a6634c8fde97df007c5f74cc9846e2552273c58307d6139a26cc4d9006d1d9e24e876699871b7c2d78738996f12fc1e04ca199423d347974ca1994209c41369044994340e413b905c99330fe429583f4992b071c0e58ffe84d709e41358f3e99071b2432f939098e312dc5834c6d8d8a1c1c2bb872098d7162c7c84c618e3e0b0a238c04d08e1317e11b89ec98ab2d541dd80109887143c8ce4c039c7a15f428b805d09cd2fe638e871b03692fde857861920bd003630c800c97d3023c046900a97c308641a18e94800f12540034bdf81c601ea175c2eb05312f6e3a286fd0e7113be2c184ee8e934a74901452d8e9214b48bd4bd997b241ec30a908297b3186430b90f895bf08dc1198a9695b701449cc4ac193a208e447d4a0da3ce037a4f4c03d00f1277e1ae83a893ab0d740db49cd8932156493249af9efa151c7bb47b98ee61ee428a498f807201e24c6c01d00660fd24bac7bf0f0519a6028916b048d0b9e0798cc8844308841738260802b329c642850f197100360068401001e0054334496d882233e24b5c3c30ac6157c306896787764f5a034c06700d20cca4b1c2ef04cd257e0a3817e92ab2554346938c92ab4e3c37649278ce6189248ec91d13e5248624284a8923b247456d86390c7e190c56b8ad51582172637185e924221724984491d93e64ff49f1891c8b930fa42e4491d958218ec3208ad7141a2b52292c6d90a4924662f7862a87871ae42af856307864f5a489c49908a52436261850492070d6c184941a8feb017c15d472b8b4a3d2230ec61d0c2e4322368c6d10fea1caa475c1d72401079e03281e691cf025c04982c1116d233e01d810901d60e660c6839900f1073e0e78794915b124c93a487d890e49d23c9c48d07720ffa2dec5bd038a3c2a2fcc03b0f25170e2bb8e9883db070c0f644e58ade467a06bc6d9127213944a7850f01ae17e436f85c28bf3460c4af45c3927213944a7850f0a161ab43738eb10b1221f44678363088222b440385f90b860e3a467d183121917e61b192a122fe270c42d8279045a17e430588ce90fb460c4d744e581ae139443e92b701aa034c47384f50dce1b7c48e89e9070a0d8c1ac90b491cf25ac758487d8db2258a272c06309ca16240378f21124d21862b887a68d8f03d41c844e581ae248437386df0d8e1bbc441911b120611044aa41ed81d607b493f8078881716148b840d790fa102c36c86e7123a0c4c49c86df13d21bfc06b80d3250214643fb8eb110c2264c2d881230ae22b7c1f389cf0cba1faa205c87d0dbe1b8c37386af1272035c06980630816277c48c89770dfe14643fb8eb1131e16c42b88adf0aee0f9c4e6865d282d102e35786e710fa018c36384e512120c4c20588e71ee2160c09184e70a1623aa473c87d0dce1b7c205806309ca24244bf893912ce15c448988e7076b1d3c1da49138dfe018c356866126fe45ac4ba440b8dbe139436c86a1081600a400c806107e9102e1e38063004a0fac2c189750816197c98088e689cb24e436f86e701ae034c28c87f71d6221842d8812315be0f1c1f38913062625b44c684e525fd25b62bb86a10d5e00942b892f913aa1bfca0b8661260223d2489c90b25f2244a43ec0d70dbe034c43e8eb117b616c243ec6d910fa25ae293928090fb1b9c031887d0a4e242243ec6c70a161bbc44280630db21b7c371831317b22f6c4b687030a4e25ac03084b310fa25d24b6c0630a4e25b25edc35d0d4200942bd8de297b3018c293897697ab1b7c0378bcd897e2f325e9c51925552f362d2850897630f9c9084b779dae0a625b5c4871ef50ac605882b096cf195ca174b4d8b06504a596c705274d2c9632b922c963f0794672404381ce010a44cc0e511310d1e2ba8346961715ec65b48578dfe215a56fc5771cb528ce3a08dca946301bc6a5400b80ce002a4b8c421007e01e249bcf7b082a45544258013000a35c245cc08d23e122ae02891889153149c21c4301860e0c0406f483d8ada1e6a419c57d248520be2918da2904701741f947e58cf2371a3d4c44f0ab91e262cf8d308ecf0b9476046fd86ee0dd406f420d841a0eaa323d2f70d01188e8958c150a2631fa2eaceb9243116e62c5872a8a8b029c83e453f80b201740d8453d8126026423f4537812a02642b144f982961412274c14b0695136657b8b0a897719d4459447181ee02ca236c5eb07be45aa0cdc19b17b615cc5f144678ad615cc4c4446197c2183a225c56b26a11036067904e875b1b9c2824399a4261dba1b3c6230d7d0d061ae82071ae9094e4428253159d0cd60f28382862b1b9431542cd89b22fa20e9c291058503066f581d7242901868c1806080eb17b411e860a80c301841af807501824c242f4823d03a60b0c14892e30c5d0a4633b829883a7030490881d307ba161c03082cd00ea46e4984876306be1b0c04c8291261208f411f835f06b222ac3729285006e2bdc4e4811f1ba24b648a641d3818201849848e25047a0d7c16680750d86074c22582c30ec616e4148c79f0e4219fc98941d3818217a49088061261208fc1f98029005e38948b2823d045a) (ReplayFast.packedGroup 6 0x1a8c7b4452d81323d940498ee90dae00bc00d88b10a6614b41fb8ec51ec211ec2328968916302647b280931dd203440178b55019a006c04a818b0b621c5c2bc9193049e0fe47b38ec508c625a2351c1c7021a151c42f92fd102110de3c284370ef6278c04c80971e863d54339864d1ebd193e04b80951e123d1c42f864f1b8510de33980cf005a488c314421791a2085c21b86730d4510de21b89e28d47025c7a280991eee3e0432689e2886f02647bb89d10d46475421b8995135625f41e68f6c842f1b5c73080930036025c01682170dee091c7958cf301263bac04b8f4505461b3c45b82791e95085e30888df019e00b41308f37003633e404b8f4504de085c92d89b2842f025c7a2821701263bac06780cd0546336445848d191a626bc46886350c664f8c46148d1819e006c0168d3511a126be4e8863511b126ae017801b132a0fe421f9193137110de017801b23aa10e464c84368d47274435180d1019a0264017801b012a26bc0c585b10af2464c4ca83f913560f447b649af812a3c3c04c89af23d626e26a5cf810c2e3cda469c8d3019e006c0168d3584c63cdc1378cf9848e3caa66ec0971e8a02647bb8f810c9a278c87789d8999b00d4019831c9993195c9f64cc5964a4d6c43286912095323e3858c818c7e33221b7c70506dd22762d2889c8f731b0c3dc48c78e361c5429185de8b9f341c2e78ed2903f147c6ab45cf882a3af22d1c02d012e006c049915f11c9143642e84ffa4ce1a6c3004331822e142c65542fd820e04e208bc11702b21434741422b890e100a0f9c6cd03db49bc98d411785fa134c2858123198a05e40c0850d0e361c74360812519020d6415281f303762fe44638117045639c405380ad00de142c36186a10e3a1c5435384ff03da380c6ed8cf11d3a4bb415c824701d639141d58e5d043210641658cfd1c4e0cc475641ed87121b0c38e86c507f20fc401a8407048e07b41cb8cdd057d08ae36182431c2d045e285817917f2076c08b871d0e3606ec15286c103020d6403786a10e2a1a9c11583ab09fe45d42d191aa84570c4c36083590a161a84353822b09fd0f669c4937515e508ae1cb8361045a076c08b82a500de04cc35286a90e3a1b043628589103e337415f83870b9e032416482f10456323c02c8fe1006e0f6436893b4991f376c7138ead19e23a74075841904da001a463c1170e361c542ec88c70b2a2b42640c1230a1633145a3c14702f107ce17e8cc50a1a07ca463c7150e3a1b041ac83ab028a0a94037871b0bb216648ba47b98572090a0f6ccdb1b8a07b46ff41f38d8207cc2878b1c8c5f1804199c69b063d07ce091850b03021b041ac8389024a37a46838ebd01d6106403c927f03e50cc6138800685fb142c0918cc502f201bc0c0850d0e361a8438e86c10d8a1a9c3dc82fd0662051c1ac82a5169205040a284ff0b120ccc1b089c30c5e2d2a199c6c514161b0c5a182370d822d24350871d0e2a0eac199873716964afc442885d26162d1a198c331118d18be40f938686671b0c24e8301048638342e38dc486630c4c2858123198a05e419386c103020d6428681330d9a1bb44428883231e461c19883612636240c19986c30d8a323c4fa43338d861b149b142fd80de04cc36186a50d421c7438a86c10d8a1a9c4cf8c8118f605140a384ff06b22d0418986cd0ed20ccc198824b05fa0d8431783ab093a0c046428ae08f7316cc662850d1bd2341c75e803b01d610643dc8078998b14346f48e8302ba364c7698889038248d43db82e699571a843538504991f08dc5714c858cbe3332611c2070bb1304623a83f896bb03a43c984631b0927760e6879493b703bc4b849c18e361c540fd859d0bb126a632b9150934716b469848d798463f9c60848c98e2a1a7c35086a71191233606d8715228d231e36086c517451a7e35086a72585184e3b386808a1b142c463850d0d3e1444287871b0e2a4b04091871b0e3a4eb436188cd147e29cc30994008d3f143428581230d82236446b89a30d3e1a8438a86a7019623268a384fe8d3f1b0446b88d90e2a4b9438a84570d11184e091871b0d4a1a8438e86a70a0a13fc312862b028a1a7a286c50b0a1a18d431f86411192048c35087150d821a9c97286810d12184c4ee89db1346115c24e84fe88af1c6c38e84568c271c5434086a51eb622a433a80850c25268e35086a7028a07d44d485028c271a9435086a70a0a18943158147028a184a464c1230d8225ec4be8c3711921c5497286810cea47ca464c71b0e3a1c5436081bb0f9e06040bc8147028a0d6434093cd0d11184e33b8a0c8a1b142c463871b0d861c5436086130a2214349608caa8c27142c46384cb02461c6c36186a50d421c7436086a71192273c61889d10a0a13fc09981e3028e184c312862b0d3f127417789a30d3e47cc0dd469f81ee10e2309c6c10d862d741898715197233ac12886d31c56331419986130d3d26a638d871d27561c545fc81df228d232628588c70a1e142c38d86c30e2a23249608c2291931a9c350850b09fe232428249a380de048c38d871d275a037a464c1e300de1c6c36187150872055c2ef89c1010a451a463c6c30d4a1a8438a86c10d8a1a9c46388c9134632244d086390c86321467c8c1091931a9435087150d821b1435386350c7e190464789a9135633e460b48c78d86)) (q (ReplayFast.packedGroup 6 0xa6c02f83f908ba1ec44d38d168f631b0c02f82470432009c15786c30d8a00841fc845d0e361c7414d81b710b2347c3d8882924fa01fc13a8d408f63219c2548d3d0906077c3ef478f90b2346a003c4230d861b1415c8e0300b2001c22dc3bb1821001e21182b91c060acc6f9808f1b8a019438d86c30d8a1a9c1818e09090a233c03c80050076353c0ce80b11b3a158c6a383f108b606fc6ff941d000e1ec43c7818d05ae151c70c8f031c25001e70292f10f861f1443386111c26098c7818006919f12143b6877724161f0c254845d08b638143e28e170c2218641318dee88470c0c184829b078e00fc21189ab05723834210807924fa1ddc41488cf12423822467c2b91c1a1f0c4338e130932233c41b87c6919f14ec2ac8d9d037e01e4467876d0ee6353c09b87af05ce0634708810d02aa35ba4d5c29b06120c0c211803f078e1c6c38e8481133e34dc68d8421055e008403c87770f86219c69e89ab093a248469984530ab206da490c45f124126ae6a1848b27ae12a422f8d32933f0a6c4cdc41b10b1108e01f8dc51bc249ac2108d171aba108c3be40079c2e38647028def05b609d4003445b8d861b1400f845a8fbf1b0c38e830b1ba21f7c0499148931728ec2878a3e93130c9c05d80b5039a095474883371c6526163608f9c92fb03bc68a4973866235624b7c3311aa525a636083591cde186470f49598a4e021a4a0c17302ca33fc1988cca8ba31b041ac8ce88a971ebc2e84423a4fa01e220fd2c90951106e1858407083e108c7698ea11d66106c2a58cfa925f447c7f982c48847107c21184271da5108e20f842319f5173e36083591d05008601a802122bd108e20f84070616021c0298ea1083e3b4c2118ecf02ea39da20fc5cf083e10742108ed91a0e05d474145cf880e24bc3e785cf082610b467a492f880e1c6c361871d0d8a0c0c4a083f1125e11f416283bb07ee007c14c49419d5610b42148cf11d4a05d4736492f8e361b0c36283f100be11f4494c3bb07ed19c616b8670924f21ec005892580260ffa48dc91b209241b41368f5c9237246c13a826f1e4d246e818827b1e69241e0fd85d891bb5164a3b48d5987e090a462ca9504722d4242fc363162909f62d8852901bd09e6650827904fa217a461c263069d22fe1b18b0c916327bc51a4279994209e413d826f1e65220636d93f48ca303fc2a5c053010d008e45f8023124a19444838643129a24a44a3891b2422501449583e712b210fc497854b116e24ea328c0230c72249446a89070c6e230c29988c5087e19642f388810e0622543e9865118c6198c45888dc924b008c4a0863f117d22de2c0942c910314ec04c8093012a15ac2b48881116e2d3409786f7040206c245bc8b708cd246e4949129128d241e04c8095126a15ec4e248df8dfe1c044f348d38d721abc49348b7a3aa267a440c56d0ad225a48ea89728a5714ac716436f8b020dba3a5c935125610fc4a647498e0624d237bc6f7131615a44c446f78ada15c44da46d58126025c679446788ce266c2b689848d471d2422045d387ce3e22299c09901260f8c23d45298e0e03440668099012a313a257c2d5245d123e2c0881e842f14d421c4023842e254c19588bf0046174c3a58093012a22da011c0230d46026404a848f0af6158a247c4bf0d45008e04c809523d614a401180cd01a2030c0678a0d04ea1b5404c8097012a123c80090570a8e24d2247c5290046033406880c3019e283413a86d5054a02541c28d8700ca026404980890a6640248038f97200a123c20d80e305aa12ba299c529019e03341c28275004603440618a0d013214cc83990710a8e106c9f1896e8dab033c06683850a6641d2294c6f7239109f613a827d04f640ba21bc77d24921e4a10bc21712a60cae36d852884d305bc4404217842e09a406880cf019a008c0618a0d23f21b5c4a94269842e10dc06880cf12a61d1c46986d5065619f41348cdc91a7024c04a917b0dea22de0b68173036110de06880c30036021c4a992870e8e191a134c0cf01a219f401682691a96186421b4217916e085a468c0cf019a234245bc8b712a52346472837c916f030c00d93e3010d22c63a08680842f085c4a389410c6a22fa42fcf251e45193e06780d10cf910de06780d10cfa10da299c925120e0d8c4ac4437819e00b413480991e72025c21b8f410c2a2762296c0e908c612a2195c6df019e03341c3894d054a033c016826901a2025c33e832b086e18644a344379e6219347a0432b819e00b413480991eca3bfc79c8bd90656246a10bc437042e033c066838707061bdc4a942f9896e145c282424f89c60fda10bc4370c22085c04c80930112025c04a895327ee0a94296824f1b0e193c7718ef71e0a3bfc16a849307723c0403580e905f1093e351919301a200bc5aa80cd0132006c04a853303161c5c2bc824f07f2217a299d193005e006c29983f710bf3b1449446a381a2033429085b08c9f4fdc152852d0c2202543278f150d4602647c283b9091a1012327c611013200bc00d84930c9e217c20284030766101c7b7919507ed217e04a80991e221a8e40892131d4d193e3088093012a217c40892130c9e1a8c772810d1b85193e04b80951e12043432746a38c22217c9248493039a01ac044809505aa1a8c92780e91e2514b63088099012a3d94786852d1df6) (q (ReplayFast.packedGroup 6 0x182c1fc400d81d2118c242841f0139001e003800d009a335c4a0800719d20136026800d021e05bc0ba8d4d06623792087c00d1ba6043c0b88e7a821f25cc026c00d02d2058c6e9400d800e1b04184800d064e0d642e8804d02a205ac6be8985038239dc07982e70f761f0c0108e6e809b0c24360800d064e0d646ac829b009a349400385d1021e35f40af81171309043e44c807d8efa48d4444404d86121b04006832706b2356400385d1061601341988959130900360f4800706120a6c006810f02ca1744667807d02ee332c19b8d7f05fe33b4663879d05660ae492c8ce30276336a03ec6a10d52043c184800702ca174403e816d0692333c67d800d00e21c741858cf5090e0624497825d030e016c6bc4187801a0c2400381650ba21c74497825d0e2a061c1624189838203cc04982b3033a338c669808f021a1e2c917923505ae1edc68581ef19fa16fc681416580fa05ac03e81e90e361c74185894912b1043e03e800702be043a03ec16500fa32ac0a889731cf5061e148868080fb07a403e817e82cb003435086c10d4e0c241ac833b0a0904ee1098cd880ef1b0c325400d800e003466f80771c66387c0b4896e80ef05d470f400d801a01dc03e410f82c233a203ec309000e051c2e84077801a05440ae8d59001a057c0ae83311cf5003614d800d00ee32ac03e81751afa35fc0b581751ab101f60ba8d2480ef003400386a10d520c2414d85d1199e33d4663834b038203946bf8ccb02da33fc09d87a50f8633ec010c4870b8e1044256400d88360ae415980070d421a9c18480770042003413782f519b5003603e8ccf19c633ec67a81c105a603cc243800c80fb1a8435382f48043341c72a8d931da63af40b4808f05a6070407984870042359203bc6a10d4a18ac354834b0b9e25a46fc826f14250086083922e800f01dc075802106121b041ac807d06720cdc19381d70566001c20d89e90eda489c90b810f04aa02ec1368449027635da087cd7305fe1e2c6a9819d1b4101de01083090d820d6403e833700ee0c9c0eb82b3000e00f46e68dc904da112490b876d055d01f603b83090d8200841ac8327000e00f4087816102da05946eb8d4d1ad60734083813522aa1dcc20d8de904f601f20b2c1650042043c0b081871b0203ac0c4418781d6001c18486c100420d6419381c10731059618486c100420d64087816102da01dc19381d70566001c01e8d771aaa373417f80eb0475043e03b83090d8200841ac832703ae0acc003803d00e605940c38179033a043c13a827b1ca9043e0eb80730d820c240108077000e0acc1ac8165030e05e40ce83270536084c08780eb0765043e6eb8d6b021e36621d9c1d700e61b04184802100ee001c159835902ca061c0bc819d064e00f40c48d811b5e21dc13d8e96821f043c3c54189800e084c01e829b19b21f4493e8188873300f409d823ba2aa1dcc0c4c41b00f1061e1938153067635346aa8d5b1aa603ac16a825482cb01dc18486c100420d640398123168d056e04784ae80ef00840ac816503ae01dc6a281990f563522087c79d24b2336203bc0210d820c240ac817306b20c9c0eb82b3000e00f403283311c9e36340478213020e262409a879d0eae0ec436186c5015a02c41fc8ea507663ada010c1d70042068c1598093000e0c2c1818309053638fc1098d59033207d46d58331021239ec0ad80771cd233640c48d0080ef35f46d58e3f0d421aa41be8383064e0d2c391878b00e2199c3d187e5090634c43de8e85093219c47394021800e00846e980eb000e075c1598e3f0426024c01e830b05e60a6c03b876d0ede1ddc69181370f5a1f0c11d845b0732048c0ce8dab19b206fc1b6838d1002463c190810f030d0e6601e8dd301d601dc3bb87c300e605dc0378bf903b61e3c1cc8e6c8f1f1b0c38a86c507e2101c73b8867228e39fa22dc45d073239b422d8e731cee12142548423882a39ba1ccc5fb1d050abe20d807c84eb36946bb8dcd01d621da0ebc007007a0c2420d878f01de01e43b69227133e3494360835903ae0c9c687827502e6058468b82ff1a2109d60eb8d0f066234ea0ebc6c106b20c9c0a981651a22345c014c1c10275008613d8e82800f106c21180ef0052075c15780210d86451400383030732233c13a8d2d12e21ddc3e184a9090612242438d3d1eea3b0213ac3990e2a1a0401481d70d86017c12382191a3e108c38d86c5055e00841fc847d004e03bc8a2800706160c0c24d8d4103aa1f7c6d382751a2206f476e8d28919f1b0c362845d119e017c1fc48cf88ba03bc696845f12e234cc3b688cf1243126c22a48cfa416350c2458cf71a5d1f1607189a68847106c211478f933e34da211c0291a6e0e6614d885883af00a414d899b1a3500a615c8e0506060c2c00384230f1e1ec40148e03076600fc20a8487056637cc04980650332068c6ce8d4f021201e46a3876f1bfe3d440eb88eb1bde19e43334029882a0ae404986c30d8a016422d8e0901620fe4014819903461d9c6ce8d4f1c26042401d854703960e623d8c7150d01116e02c86c30d8a116a3c7c2b91c19108e15c80ef1c19001e1818309000e03ac0718dc524d6345a003c41b08461b0c362830306120a6c0038e0d1d4249ac157805f1a6e008496589a6800f108c14d80070f1e1ec442c8d2c8f630abc01086c30d8a) (ReplayFast.packedGroup 6 0x35f46bc83271ae610c4079810d219102de0678ed10c2203340498097012a35f46bc83271ae6101c05f802921fa02dc14d87608053100c40a9155005102de05b90951f7a43dc80a82d508c643943bf80a2821b070424387ab245e043480b4d779aee429a6bec15102d23fc26bcc21900da3c740a891191a2135de85587ab215935ce0b18169204135c690282469adf105c6b14d6b9fa23f6c7ec8fd51f9e0b3c3d54d6380a2192a6b0c2090205357e038803704c60984263914c86cf126c53c9265098e0d9a6adc4c70241356604b8f829a8b178c11b8d449aab12f488e92309aa714442878ac48b2316440434d4f80a60fe26a6c7370ece1ce20d8c1b1037615ec5684d4b811e0b2c9274a0fa5f60c82505ca0f142e143c5054a4d888a29343c94d319a6201d49024cbda8162bf432d8cbc9a931c6498482b70d11351e2c488409a8b18d430048bf917e2e226a1c50f122134f631e89a88bc317848924d3b8d9618e437645dd8936177269bc35902f51a8e03189090d4625fa546ca67151a14445244d35871e4b3495f4d319a6245aa699c657190134c66ee823f0c1d34be03a93dc9a4f349c3db4d2d8dd20d62694c43912b9349e91a889a9a2b145c68a8e3c9a4b04847434d239716143c5c74d1f8d760c6c9ee4d1b944e195c51542d985b20b5482a4225844a2f0a68bc0d7254934561a3859525212dde35886a90d6e1af45bb4cdd837e33725a6c65d1699344637189a68f5703cc3d5427783824c5a010c0f3004109ae13b826a905b00c4416454586ba1512138c2711d8d11162468444968f1d445a346f986aa1be2257c487095d17be37185ee9383148c4e0498f81c6263a5efc03917bd31c628e8c7091d70b8c47549198dc62462687c5191c5d300e25b8c029a17076c8e94d038e9e4e7a455c06d115528ce2c08a32869b12741a64b278e065022416c01d164d1c4e389882c99f7196c95d4cf98cae46ea12bc35b04ad33d62bd947c99e316cc9f7446f8ad611ba676c74127a529f631e8a7c99c7398c3ca4c618486091c10d8c6099bf016c8c44cdd81ca07ba66cc26504c60c9c164922e90bf0ae442f4cd78ab2452a669c6af1e0d333e33a931299971d349a14cc785da099a34cc57107a2143c34c4cb790ba15c490d865d0d261e9a655c4b10d72397a650c5271df932661318ff3180931b63a78c63861a1a22627c6731e59308e2d48d3098230c24979825697f30d743a78c6c97b30d7c7284bd786be394a51ac7511469153625991a10a9a048c8c54b718dc649325a6c573269d2d1e2c08c22963314449e2473d8402487a39ac6df1b9d07ee2ed874d03f608243f287350e7a1a1c3708ea2953f1d349ab45db8e9a15fc2ed444d815611321d3c35b0e9e0e9a23fc57908a20f7423f4a3f8cae197c55e45d5838a070c2ea4a3b8d821b6465b86be8c27184c344424f80ba093a51cc707206d28d62c085de941b178c4b749e98d9a4ab24a4c5a5265503160a391b512922bdc06249d1846e17fa4bac04507aa25d404f45ff8f421c343ed87f10bfd228e32f823910ba463c2ffc3330bfd21468ba874f0fbd0e0e4288358866b1274178873313a207941c1833506ba228c04a941906a20e1a451c2f103ca1ccc4e88335070e228c03886a906a24fc219ac2f10e660cd24f3c733093a344a49bc487126d27660e081ee870727541c149d18af61604781483b8d760c6c18c93dc8b1b195ca1c44a18a2612842c6935c90131bf408b87e48a2b0f8c307442f8a2a2024528409b81360a7c21748099fba14541e58a408a2b28e47ee40bd890215e489b847a8173145441d880924161edc1ff80bd017207ba44fc89f0e71271617391dd12c926d60db8055036917f63cd86930bf926ce32e8659197d26be52489ab8c7e30ca4d3c5270a09267e36f94029337126c9344959846e256419249898a1e36ca4b9c85d231e48cc2ff49718e9a448a37cc5390db61be24b7c3d10ea525a6349912692b3477c30045ef8bde18924a4c05b00a205f22eec3bb226d13be10485dc893f026424c8eba853b127c7d68f9f053a3ea21d3c309074d139e25b84e687c30f842774941878e20da497d40f1959233e24481d1092d23061788ec290ef3b9c187485f81f6015c05985871dce49aa3f1c47526491f7e1ae83aa893f127c84582a32089127e153829f207907760ee849e8fa303cc69347bd84323fcc12193e72421193602c82ba8b23032413044218b7e164203dc03f084201ea146c64d05191eb620a807a8f57121c0e084110f56003c49347ab8822070400547a3a26e11542bc855e86cf18841b343378f860cda20dc1c508351e3e24582dd249d19c62ca91aa8cd714ec2c7466781d601e22e8c6110805002e00583fe895f102467b44798f4a4bc42014339839a0ce222dc0f3005200843e187a48893121c414924924e910061dc8400883712243f143b380da03fc06f439983860b3c24b4339811e0b54927407b81de01ea19bc0f509590cc624a8402851b0b5c14642f58ab246aa162d24908050abe1af80a703750a469d88e75273509d63a087e50d0d043e380810e8477197c32e8adc844b2dbc1b18b1683af2dc41b18b1883132a7c3358ab2830f50d45e7417782ee217c1b18bd682ef2da42878b6c82cb169c09dc57b1181045e3a08cc2821f1c0c5d6409d8b0e11e2026c035044a)))) (q (q (ReplayFast.packedGroup 6 0x3ac40bf817d034e069410088051a2d034e17a8bc50246034c940806f00da0d147e0817f0a16105a1a2c2f500de01b428e817e85eb0cf4069928100e201bc03682f51f820d9c1a28cd306c20ef449c83650ade116c987817c877b0ef41b3c1e901a64a04031833d12120f041b3850b08010f06069928105ea07a419e836506cf12f4447880725520e4411682f306cd0bd60f4806318e224241e0851d05e9116e2858fc103d2080449c8e390b120e3c23b8930882f135c2b785231271100675885890b361a8a1e0c12301a64a04366833d00e201b4189899d214a510461440d3a546034a1b3c07100da137a069c52501aa034c3bd8385067a1dec0388063121225fc1b1874706ce1bd436b8bf712ed0ef6037807119a638e42cd8ae8872701b49a4436780e201bc672433d867a149c4ae433d80da34a219cc57d0a550c8619083391972190461b43398c7618d46184321948e29fc3198a8485ff1aec35886b70d7a18ac9f5934085eb01b4037817c85df0ba45bb42c596f218f45c8422ba5f60c8434b869d1c8d074e2f682190c15045e1bd8116839b202437e899e82b7118c147404f809e021a05bc095204d003e98483f6801b014410c800d010e0324768800f0ec6091c12087cf1a92074a007c051001a021c0648ed1043202dc2c8400b924e003c005413982260bd209ac08d2471047e2aa8499078102fe2428463094e4b240504029877a1362006c00d043202fc10c8028821b1c1c35f84c70219046e68884c122d904362628036817f014412385e90cd1022635c8d2480ef31dc413400d84320034014c7f314f21a12006c051043201b4218800d0046022401480b71ac64814310807728e61ad48e340b78432105c1234029811210c410c806d00510226006802304320144036808904c23c74177810d0c950226123813f240900a688c91c6801b00a40068ffb02ba4352006c0510432091c9718219023e29e4308800d017e101c0448029016e121c08d8093026a3f147fc8feb1fd23e5420080f500820a7c4378810826b0bbc0a38f3a82370f6c08f82ef1e76086453c8621001a02fc014805100ee01b4902813517c2046c0088838826b481453c86211b2a51ca08fc05100ee0864036811f1ade098c78d80cf01ba3154123860728e9047e10c8f1d00a2091c086c607116502fe10c8051017e047c13080dd048e0eec086411f877608640288d6f04c60374123810d87c6115205fc3bb00a201b410c82bb013201dc1778f3b25122bdc1b383e31ac5003610c805100da3fcc41882e1048e35bc1ed83e3001a047c24d9138801b00a405f80890f7a0a6c15c8407021a055c7e28f95001a3fe2086c4071f923e64815800d8082003205fc8310112014410c824707c60f6c3de829b1fe635bc30882b9086200a405b84870cea115405f8021028e3ff205fc4071052209c924926308023f5c44c8fbe816f3fdc0ae90c880cf122c25640298112101c10c8029016e08844188261237e3c741778067205205bc86440678c22019c09a8487021a100c92481391f9a3f3c05f8fd082732774812816f217104d67ec90e9221a277424a8478816f0224203805100ee08640368327016e3f6487e8ed505fa091c3d283db07c64bc43c9910701320aec68f8367082e3e2c13140b7864e101c10c805100da02dc3f9911f04c63c6c53c80cf01ba091c1ed83e3240a11540828135220a429c84a90e5091603d40e6815a826b04e424380670f4a48d49788793212e42a487380bf81ea0ce205bc4070c2202dc05f810d8f4a4bc411540bf9ade1884193808900a201dc10c806d0f16091c17e8d67021a3f1a05bcd6f0c42097c308832700520224218840700a201dc10c806d1d7e40a48808fd501fa05bc12383db07c602fc0869015023e071c3c587a50f864bc487b8485016d047e04c849b08a6347c6af40b7820e440403690f7016e440c24e811f03b2363c09a80e91f79047e58f852d1f7904361ed8095240a047c41c40bf87c60f6c75f86e50266025c4908d1f240a20e487b8349023e121467e9015192a440c05bc5470b76338a014c0890862101c0e0810d058a0c9c05b911f0c2200a417f87a5246a4bc43db80bf0c2208aa014cfd5090e00a205bc40708620434162832703d204cc044821900a202dc76886111ade091c0bd83db07c6489433a8455067a3f6c22d8fd4867b03cc0e0810705fe455c09ac22b212a439487b848502b502de2038431021a0b1419380f3038207a4099808900a201b406e82c905de0bb41708c551aee35ac05b8135020e4424880909b21d612340ad42c581e607040338219044220c413091bf1e3a0b2417786111aee04d4880909b21d64444243808f058a1e3a09ac0f30382019c2e387ab212a4394882808f0716122c8fb8392821b070404482191fb243f4083810d044220c4130909921560b24177808f01e221ec24a910c821b101c87e843101123f6444487a525e21e4c8838ed503d204cc028806d016f086415d831b00ee091c0bd860707c60cf435f84c726490226044816921a9022604481051ae635f40e08d79064e10c42038135246a1edc05b80bf85ce440205bc10503820c9c09a87a525e203cc0898219090e174488f8be919b1022603682190fea35f46bc83271ae6101c0288d71019e3b44308808921fa441c2468028811302dc044809502d2) (ReplayFast.packedGroup 6 0x446c0d38b8116f62dfc0ff873b06c241442dc858916fa15ec6ea8191143a205c735863f07822de490387aa8e77240c3d54417834e30cc9da92a9046e292206ac20500e20352200c50b107901c62c0807081ab08144318207034e2e0406a836112062a8450e863f1905035620b840101a9105e82883578b123d8a102d18304090cf63a6873a840b069c41d8b0d10c62e045bd8b65067a0d5c5bf84bd0ade221420b82051f4a13940f4865d0246214220bc0b7082d0cf65b2833d0b021d34437850b258121be36680b7040a41446cf81e90b1215cc2ed8b7890c7069c5c448519ce22de2420c751040e1f7a41ec207146903562858cc1171203544e143458b0e0d1241dc8bf16c920e63a093f2906b1d04205c6c50815167e382874119a9091e2cf8246906318e461648098b5a037a401c74507361d8a232c4651006118c22f8fb0900742fc2358fb288cb3ed4866846521811ffe1b988d10d311fd65688cc3235513ae1e384ea8fcb08b43c747bda636476411681230f1d1eae586932d15411e3e738932917ad069e8c181a68f170d7c98e477f83c2142239dc5850a5e4b02106c7450b421cec106868e8ee3323c4e8473b861a1d1439d41cd99da073239dc4df0d1e1cea23bc58108ed006600c8d58821b0064086408980320222014c0190051046e00c811a8ecf006466f4763803235323b0c0191a611d4e00c8d2e818b006406241fb803207ea309c0190c251cfe00c883a893f006424f473d8032490239ac01928291bf600c8850839b00640e6464d8032193236ec0190fe91b5e00c88c084eb006413a46b78032377213ec01904f9115e00c84568d470064466469f80322f6a180c01906011a6600c86fc8d1f00643f2466980321d9a325c01923e50aee00c82ba8c7700643b8462180322bda2e8c0191a05164600c8e008aab0064902454d80323b0229cc0191b4d14b600c8dd08a5700646c741f9803207e2292c0191465140e00c8cfc89bf00648ba44d98032451a06fc01901bd00de00c803688ef00643a19430834f006423b81a706ba12fc36f85a5226a33b409d8bdb243a080c77e8161283111e632e8657181511de3a081a7097e1b7c2d2813b1c72227a22dc0190dc2373a226c01911de165c39a444ba2421a3c6cf4417a3a22a82200c63f14390f062b983d106ca1a3434788630ea50eb65a68fde872708b412b41a7834e2dea123c01923aa1d042d08dd10d0e11343f241a7848e1b040d387410e0a44c405b8b8116fa2a84a02856b0cbe2e0c3cd8821046a28721abccc1170d091e1238b7a86ab1d0438291310d42001c174cbd7240e086c14cc29905d60ba439b434586be02c415881b9087a4e5a17ac65f0cae2b22123c1a717022df45c3856b048e2a8432f82f51982501a17acb81034e091c550865f16fa15ac2bf82f5280d091e5be824716fe2c9c19ec6571709091e3a0824685eb142c6ab42478162080439e85a11f35069e5bc8b7b048e0bd40d3833d280a307219ec1a7183e0f442b98a3d0c6a26a20d3c3d10cba069a17acc1b09660bd47c68589108230ba17acc1b096615cc6168c2f0bce0bd46a3873e85eb10fc32c80b70ffd091e1238b7884df18fc3188a42848f2e045c38b7d16f60f442b9865d170a10fc2258247253d09562878fa2848f198c43a8cc0834f4cdc22540ed982e303461840d786e621fa05dc5a50a0502de3808b8480db038c12a933301764042012c01901622f5c181830b0b0e39c40dc80b728d6113c093803101d9006600c835701ae00940368439185106963a7868881af149c06b417f8cba0ef206bc025185103562c48b46804b009477940718ea2082c8d8406f8cb246a2012c071075a2f5403880d717a6253c0bf801906a200940388939034a035412381a700de161c4c342478b0e242a0d3c06d0d9a12f4376850f0c7e2684821898280df01c401281a501aa22149538939003201bc03685270b0e07fc4c181790246350a0d2c06f1069035600c807102fe0d4449c80d5121e2664366850f0dde22148c79393076a23b206ac019004a01c40ff80d71272159c037806d0a4e05e428281230962467c42089a4804b006403883ad0e8a0d7401285270d3e1c82069c56f0b161532038c51f0689018e2bb8e3a804f121c1ff40198032149c77940199176069c069806306aa0bd41c9806301a60d5400c81a704de273a00cc2f5004e006403181a7048e3bcc19e80d500e201bc69d86cb111e201c13786e7034a1af41a7836127624d8447a82f306be0a6415f426f84de0bd617a8942872718e431a89ce84df018c77980d306aa01b41378d45078e10d2137c7db111634ec4a741a780c61b9c45d80631de6069c35c81a4834f01bc031826f034e034c1aa8ef30d86009435f916b09620f8c4c98f21097e16244db884113c1069e03181a71de509be779806300e201bc1378361034e0d3a13dc659255909be77982f504de0bcc038806f00da06cc1d687410d06250c31c8cb10e663c82137c33d1de601c4036838d1002200c8c7888707261bc488a826f04f6149c79e42f59de601b436e82170759069e35e81a480c7018c17a81a7256e25ea1dec70310790eb606b806f0a4e4a947904367816a01e21b2c65d0d310d16036843885eb034c03683590a7210e20d3cd2d01a5069603785270759034e069817f8a4e0094037806d0d3e)) (q (ReplayFast.packedGroup 6 0x12c437480d50d8601843828741165a44c42bd86370c86243c5418a5308de29b22ebcb2d00c115b6600865b157513b625884ed04de1ba42c0941f00c113b62588c13289615b405b85d3107e15bc75784ed0c72291432d89f08ba7020c5038639165515b604186430c6e243c50989fd150615bc380865b1d5d13565d985711721112e26a844a8a4b1f9c8c3916689f34aa450c44f3967e15b459744d58d2a135226dca1b0e5112c606a86e909475014030414d965214445a140d581061ba406a8643029910ee0b3816d07510fb63808aae869333c49b2856b15d9056688f89068297015c02d81ba8113128c48e86591579020e04483ed010602f62c285d28107175c1f680830dc202240118741022e33b41bc873f01be1a2434080ff193210ec1f4814b06920d3c39981590179052e361802302961adc94b84f3087102f62eb808319da0de4011811701be0fb43a080890d1231b447a80fb017a189407f843b078e32648be86810e7e051c29393c1129205e43998123021e23cc8a084b10c1608b419287ef0fe2203426d84f88877149c21d40bd912e0f8c2f580bc89f32b3c38643ed98e2020c01185250bae020c4bb808907da325c7128e3909f2182c35d886289f3020c67681170e82017c47a824087db175ca2580830e8225dc1e38c1319da045c011837901be022437087050d860fb41ee86210d121a0464c80fb09f208b4303863b0d7e43c4258847d0ace4ef227cc7410d021b8430589430d7213e471a87331f1d149643a859b0a4925de04485d7010645ac2f686bb0d7238e4431c741131646649e0437986f219ec92e45d7a80a020a29ac12910c513be2c0875122e1056629a84ef0bae056436b834e924f1c045454909950e2a0c5298a6d14ea4e74530490784c60b8415f472d8e9a191a236c01d07de11b44bb44ed986a196c563446d88da1b0c011916b0d721acc35684ec8b2704ac1cf41438aaa1adc8b540838112242401186e7028e149c2c980891212008c39f89930a4e249c0a188730105189631289070ade15c431c8a4a8b2724343b04083810615540e993c10b261a24342872d01b6344a041c02322d610ec04186b68c4b260c31285730c72316a4ccccb30c7229ea4c9c0891212261c30586ad0d72052c4d3498b84c629e49c249878046183c6028554930731f431c8a5c924f02240a1890906a2008c39f89268dcb324431c8a668287050c484462782524692248c6e50cee097c313447b95a6143c56740bd88f6124405e497f912e1ab435986b90a2a1b0c1da8adb208513e637384f892f718846da495d8d7625724bbc0230c1e182c1f786b692171aec485495d8d5a0d224a7c3dd22d5250e01185918c1e0f742c8490b987e182a1a4c34b12160d2249cc51d09cd24c63748060924f38c40e993f0921f190c31b8a749217074c78d49098dd2018404445a18dc20dec2d08738920f15bc2b88c468be717cca3948618cba21822bac5750e4123d601188ef8a5a1a22044c0890c6318c45138639177918c6318863f1451230628788c10029234e318863f2802143c53048bf917e214441848c18c72297a43fc87f1181082e105941c906320c453948c1950218e465d48bf8c6218fca00857114a521fe318863f150d20c631c8ca683ef07dc1ae857b032226d405989d482cb12fc0b2426f94fa09bc53e8831148105360a68a1c8c5b0d7493b46258ade15cc52745f786b6304218ac6c50e0e12e435f40898286022212eca670c7e322a0a1c6e50046051c293887f247a344498384bf0c4a234c18a929304ba076408d8083025a050a23cc7150d110be651b863f17fd0b1617c8479185d082632e8bb2829b18f4513408998e208242c4814d0112198c33982110bed02263169341029a08242c4905106c21b9431281470bde008c1a491c702e605b445988c107ee022466b88ef117e027416248c1918223bc45f82c4918337dc9fd48bf8ae63e9468d86590c862e12312c6b90c4918b6a0285f78c5a26ba104cf8d0412053471c84b1097e17dc46088bf0c5a308461e8c330cae2c9a316c6430c5917de6f68885254e23bc46b84d51f4a346c2fb86431701235e2b5856f174d229e003875a8c5b18f454042098a4646dc33b8675029a18b40a388f50e9a008c2ce80df0412177c2b386890a5a0ecc56c8179024640b2316c6770cea1d34011890f120d0be623c8659180d05360a68c710dd2242446b863f1315053628586e500461d3447a88a70afa300c31683f5123217bc12f814d05f228c42ef48a78a1623d4a10874d0046242448580b725ea16242cc859d236e198c33b8f9101be229c10485df0d12159c1858ad90f4d053633b86750046243c06f814d0a01243e3a68eef0d11242e48486e913562a32483c0df0b02241a484c6430c7a144452f48f58e9a008c309cccb0c2608122c5c6c90ad2162c8b748ef973e18f45bd44ed8ece13b2476c58103f238b2466c6750c512306656863d185522fe60c863d191522ee8b1849d1e59035e1a880d691331654995487f828e008c68886b9247a0c542ce859904be037c04288a890df097418a48638326356a428c5710ade311241dc66308e51eae73e8d9e8e771bfc3808cbe8e6b1c045df45b989821cd22bfc0d5170d145e2be8d14882f145c31642058e9a15fc2ef40d5a3060354660820501aa2c3420b8ded1106) (q (ReplayFast.packedGroup 6 0x1d406ac5e927a21882044c3e70c1d01de8c1807701120354929863100ee035404492530162117404183b5280a0dfc487829b080e1ba41ac90b31f5e03a405187830f8612a424390ae80ef022414d80d5080e020c3748023076a0d640f082210d861d84019882d08b206bc06e80db090633b41c28011138e05dc139822d24d601dc31281d70c7213b427c4077a16642c47d7846301d201dc25442738c161ae43568141134d05de04483b503c2088436180d500461d84019882d08b2020c0d780dd19da036c1c28011138e01d41148b6104ca1ba41ac835f0d0a09cc15f8663121208b45fb84db02ee13b20d7c0d50112008c1108761076a0a343a088f50d124b940d7926b139106be0c7835f165a1d0403a860b0243049c0d78120851b02240f0822101aa008c3b08033105a0ed414683030b890a3604480d50e5a008c3b086850cfa03642d881411e4109ce041837f0c72075c82f82732139088631881e1810602240f0807504421e1c3104221811201d404186850cee1b920f0c08901aa008c0f086750442001c296828d0a160bfc35a84aa851b022411082f303c2198ca0283b5121e11cc258876505f108860f08663011250141da80d508f21a2438782ff121e11cc41f41e181121ba404183b506b21a1418186950c521a140448303280a18441da829b010608841308035041e1154487837f216642c485d908d09160a32090c6b90d761ab409081e303c21ce226dc6ef1106446c26d84f88b8b020c37480230b891b8e36686cb16b10bfe28580830dc60bfa372c2610c411a5646682610be212ea312c08303ae18e450d41d783ae2f222e2c1290c96149c0a08d368b2731b40e6446d973e15cc5c8438197ea15bc5f3422382ca08362d2889e8113088c04480d50a4e33b43a0820d0871088e04487410046318c0e6420d80461a24972875b07650626399820c811306241c080d5044611b404485c527420e9442b8189010613b483b446d8046161470383e708da1ae42c986b68113062404483818e9a46dc0d98647093a3d8c1c045c98cb631a2044c5c50b92022423d8223010605dc285818901aa189434a885b045a16243058e1b130d02262e281890c4a02222e4c18901aa020c4c185c88d2b1a54312885708f62bea34ac0830dd2170431c8a0a8b9307fc1ae874f034a1a0432380db093a39ac21c94110751171611180d50b6f145480993b9112d088e8c1818910fe035445b86ff010606245b083db0b8a088c431837f0b6e1a522e2c8bf0b91088e0ff80230106035445b84330e9e06241ed8587225e1a2497286470d02036c24e849b1cd61574008822310ee149c2e246d18e0250942878cb48bdf32442878cb28b832d4c2878b44811306240418fa5011225242e0863908de2cda2e0ca291436285476f89ea89db266428786e487b7234c37488c1280220c2111c0d50e9e1a04331818912fe1ca443f87e71f4906268c1818884232b742b88af8831350140c480d50106008c1119129199e4c2411683db0e9a46dc97288ed0a160844954873c87b7088c06a921107b644a40c480230ff620b42f7855484bb1b0c773422381aa22dc12e86e309da142c0c480830b821fec11182ed097e243c8d385050b1204cc18986d08b83090c28580830dd21ec41ac837f121e42cc82385c107b11ec637180230e9e44bc21991a70a0a078c26c473d967a15cc5a542118e9a198c33a82110b121cf212ec0d5116e0972176c2ed166615cc5a042ed8ae215bc597425d83120974176890f010620ec3d8425d925e15bc12e47b1a67622ca2dbc0830dd2090c1ac90b3208e0f642b785b720a20972176c9930447008c041843303121fec0fb870701061b8c25f82ed01ba19d446687b104450bb601180df0cee18a417681ff0df917161218ecf1c2237942e283d88fdf05146884189831222dc06a44b1810612c22e9cb570a1e2d2a2e4c85715b2174a0c4c0d5280a17240c445ef83a61882219c0c9018e032c10183870df906260c48ad910ae035404185d30a1610cc21c8d4f006a17bc9b7891889db13b449746959b3e25dc48e4189810650144c980d522521ca434a82f9031224ba34ac083280a264c06a912910ae241c48e869512ee143c3f7865b0cbe32a20c4c25d0a1e06224c9c0230e9e1a0433a868909be44bc4c184ab8dc612aa4c1c52701a925de4a489431f49252625e888f100e3554990942283131b3442b8d9f097a2214441911b03120bcc342866324622f0c8e886571611062625e888f100e221442b9423071a2f0c8e881889287250c54b86571531250e32d865f16b5241e48789071f4a216c331850b0b122dc248eca3f268e2ff2487c863107d241e36491af10c7020c50d863f044920fe517863f1785203633b86288fdf27e431f8af28fcf1b3437788832236346c31f8bb318d62ea2394c083140a18fc58b469595ce2b8c32d8c868c431b8c8fc45d381063e946cf86cd0ba6286217fd2e705fe10cc43c83f88ba7020c56f8c5c89db143c12e44b1943218fc5af446f8cc2196458040d5a30611bc27684b10ba6035460945d386be12c437485810bae09ba06ac35f0962020c37480d50bae159c2c3857b0c42512c31c80b70962174c5228a3d0bce12cc6f34621816e2cac61a8c251812143c32c8eae88df13b4374846f06be16042eb80d488df13b42588c1306be) (ReplayFast.packedGroup 6 0x1ba41589183051a320450542b1a3061bc4442886b10ba1c2c14685e51de20ac4592424786de460c17680170e0201dc3748381048e2a5432d8fa3255a0b3436591290b810e068c1836f05da005c38080770dd20e042208fa3255a0b3428791292775110600b865b151d0e061af836f05da1ba4220436fa306005c38080770dd20dbc1b2865713a2282a1b7d18305da005c38080770de22214447918f0f4e201c32b894316422d445a1862509ae1a7409187e5063d0bb600b82ed0e02005c8c1838106de196400b8077255a3fd436585d3280a17021c0c077002e1c047d18659161d0bb68c182ec86df2cbc2878b3286cb4d2c5a141f78cae196459a4017802e07dc36680770dda22148c784b4841b1bb4442888710ba17f20a9c16d02a602ee25f86df017507de366807707021bb4442888f231e201c3de8017172a07dc00b835f0dd208343968540841b01dc0fb801706be0834361836f23062e842b9885713d108360fb8017040216048c1882f0d9a01dc376888510ba2e842b989e90d2625bc39d41f7802e2e5400b8bb708961c241b2801700ee1ba40f9822d097a07dc5d6857b0419112e00b91830aaa31fc2b9836500ee112c4f486230e5231ca2aad183002e15c45d0850f08971b3403b86ed110a4a9c3748eaf08960f2c05b852706b21eaa1b2c017172a460c00b86cd00ee1bb4442885d110e0d946548c7f0cba0f442b985fc86cb005c1b285418cba2efa1b2d183002e0d942878ba086cb15c400b86cd00ee12f41b287351b3d12f68c18ba08703005c5b941f78a1e1502025c911050e048c0fb40178702012c00b86cd00ee1c04374819b0882155425e871900c2088ca02856d11ae4ab432d8aa88adb1b3438084a90cb60c4c55690fb154d12f61c0804b002e24e40cd86cd00ee2e7438086e90882155438c8061044612f4956865b154912f62b48b9a848f1ba411840178702005c32b80698cb62aaa00bc04b03361b3403b870113d201a42548bb30d9a01dc123801680d3012c0cd918300d22e742da8569174a1d041118b9a8703012c03480770d9a1bb44478807110a463c3de41ed8bca4d6c158930a80d3012c1c0893903da1ba42aa819b088201845e88719280a088c18987010d9a01dc25e806900ee196c2b690fb156d12f63808ab517ca2f8c32d856913d1088e36f8222870307b448e804b0e021b3403b918303361bb418992ad11060e0417c8b6883db1ba40f68231009511062c385550bad07b602580770d9a460c0cd81ed0dda22142208bf517da2f9c2598624888321744a08b2483db0d7c8f186cd02ca22bc2968bd7045a07b20cdc5230ce9012e025874d097a148c38086cd00ee1ba41008581230622dc41785d900c216242ca8ad903361bb4441911b088217820cdd183033513462f386650c3d12f626884bd00ee012c8c1874d0d9a1bb4441911b110a217444385230402160445b8d570bb216242ca84410e7a19dc6339327181d1cf663c936b077a3132396c6c306de1bbe45b8060897b12f4268c35f00961ba42c085d7116e012a25ec04b230601dc5ee819b8e02160410085230e9a17642ca819b13d1012e0258077230612f45ce86771a4512f669187010cb21082025d183097a1c0403b86e900961bbc0f9822d0e5a27a41a28567041b059460284d10bae018438c86df04191cb632d8aa28ddf1c0432c867713d215c45ce404b80ee2b6439e804a897b01dc377835f097a220c38086cd0dd21cb42eb80610ace15ec6d98659280a460c3808b8b17262e342f384b326611bbe8c1807700961bbc39ec6770e021b34254801718b119de380867680971c049b589e9002e012a396c52728f11ca62bd8d2100661d82389c5712559093636a852d049a037a37bc7610bad091e3808657048e4d6a377c6570dcb19645c846b59b522d9c6cb82d727910bbe35882eb05de1cda351c65915451a568c986f68cef19642b989e88ceb0804102463181de01e22aac8970a2a17b4809823104811346019860b0c1e1ae429b8554848f134495641fb848e07ea312c0b10961170e25c8b230b85182609183c7198917869ac89e88ba3101c12c45418966310c2f08de6896b28ac9c98aae876f08dc98d423186be161c92985d6825704c409586b68097214463d40178d9a1bac442885d26162c9443586571106461c8c787011b3e4c7c0258016821715bc46240699b6612a45f5404b8cae12f444187010d9a0c4c17c8d9e802f012c6d485e50e021b3418991d90462379c03483b70216005c3ae87d5096a15045b38d9705ae18222e2c5af101116865a18c851525165e0d38c18856308b41e382b0884315c44f443c18e4e2aba190c50f078100961af8024848f165c123426f84de0c82033c0f500cd0e66345839884331224210404d84320132241c0f3090513e6075893688e7032c2394033806620b2276c7110e25136e3a185a0899b17ac4a744b18ade3762255c35d0ba112a62b7898887331c244b4409b85e6026a078c0f10731122e0e287d088430714210404d803e0132241c48712d90f9e1f38aca88e7034435142b18f1650cc15843e79586354c2898ae0870b0f34624434580ee043c3fd8fa285ff01dc95642f98bca4d6c266875e851b2d0c2b78b5084e7235c5cd85691739088628f883c83ef0f1c1a241e1818e07da0ebc2b91cf106be37f892682ef))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc145421180e21d3c18481ff0422240a145c65d0f4d094e53b8a550642298a11dd2b518d508461b092b510a5082e420836106ae270a0c7c43f0de504fe2c08ddf040e240c84285450a06407a038c0ad00e204fc0c7823b010632146408a02831f04fc0388083031e320c55180ad0416020c641821107de27e2108c0ad15b2020c95f888510ba08dc4b9860502460f1c145420b8106320c56c8aa3040e020c64192bf110a2174105833913e250dc4ff420ba57e221411b819f12e5063e09f8071010602b42008253190104fe0568bc300e2020c05686ff0d922aac56c92ad09aa02b409f8083257e22148c788870ea202b40c78a51077a145c535413f810604fa0c7c233033e0c9209fc5d908da3fd2038c07700e202b4105818f027e14dc64186ff13f227cc21089ea831f02b4038820b031e08ec11b8c85073208442ff418f815a01c410592bf110a463c0c786ff0ee1082e10584610a6d082e1d692bf110a463c105834515a9082e95f8885231e1b2437f820b0cc21c4c1ec931b16a1082e57985710a7d01c610580ad00e210045338a031502296450c83d1057e477c9774401827e1bfc95f88850802320c4f989f50ae61e9a200ca5114be15cc2e9420b867a082a1d6cb5f0c122bfa105c565015a10042c08c85153a2b7457586cd075a14441058acc88032d7c57f84010c31165e1e883cd0b2d159603880ad0b86320c95f8885231e0d143308ff5272615922e1d2bf110a463c2e1818f1901170e5718ad50ae614fe56c8ff48a6f280c6428a8088c329cc52883ef8ae2174a1a2d393166908d61a283d9046e143c11a8c8313e90d163028e670bde4afc4428c8312e6134c57242bf94064c7c54042bd83fe1f7a136d40d10cd094e0568ad8831f0edc2f0414d9c2e38dc1368d06829302146b0413f8bbe170a090c35d147104361af81fa815b4c2408680ad0c3e301409f860b0daa1d841af874106f22cb4676824d031e048209fc0ad021a1b543b08c050c160fbc30f86ad0d761ae41af8159027e0af41a787e9057d043605680bd0c1e187c0a686e1015a0fa41e3870907de01dc3058c050d721aec08682530a161d0430583e9131605243678688829333b435d83790e821adc0a480df0d12040407f8626821b1b0c019857b0a6e04320a6c709015a0fa41e380770c16301435d86ad068a1fec0a68252868b1b0c019857b0a520432056c931068a1c143a08cd5180a0d7c09380ad08c10d168c1860f0e221c24498861f00ee1b0c1e3825322ca0de43a086e10e0a142c5838ced0fea1af429f8d3884a71bc412983448a7f006c325853e8e2324c430f86e118462ce439547098e22160440f87088e231c24419861f0e12089400d8460857f1e3415f40bf81d202fa384c5810dd201843a686810c8e1274928447b974219645c5445b8b4a48aa0a6c14d08f6116c95646d181ba468a1f7d3090c3e0d440a386d087bf0fbc1ef81f68da3257430546a383fe0d444af4677a1e64e2c7d1461f802e0ed400b861f06ba1ba433b461fa6121a8c30f87fb021e01dc1e0856c8d4715ec00b86938e0e097230fc61f06ba005a143cba7050e2e7233bc5850112175a30fc6c325a6383a30cc6cd23224e4a30ac4c30dbe511c94b4609846607ca247c74d091d17f628882868bc3197432f8a908bbf197432f89f28bb32e443308aaa8ba71b2437f92bf255a22142e191d10cba27ca1e0c3c10e4e1a8a2e1c9fb0cc2294211acc911916299c11a8aea8a1333b42e2852d28790526370814887872bd432b8af284f3025c13c410d8d6e043213cc023012609e21bdc71707850a760b1843884f30a7413c88e682930dec0a4834e82c3058428445c18e0a20122dcc3b302f1075e02b81d68adb15b47d145b58e0a3b5c14c456d8ada4ab22d5c1d304c916860b185de8b3b12fc94b40ed897203b2124c79704921cda0eec1dd198516562d5813a8aeb00f43d6452f8b36148c8ac423b847614ba2b6c6cb0d9a17022b2cb430ae62cd22b1c56f176515565b6856f16d115062b98b9c8a5f319c3308afe89e724a48a144bda91a2f3a1b2c9e906c912e625c84bd1911135e4c88f9311d112f61e583cf18c912e61e683cf189512d62b293450f45123e383857488b71bfc368444b96c21bb2176c7110e0e004462a82ec888316742cc84de852f0a5c2dc803687d70fac79a4415882a185c30c90ca882b418c30a906e87d7418c20a9066870301741fb436f81ca472a176c4810f8d0ac606e9272848f432c837861921c108962cd845a83f71c1c2bd8ef483ef1adc4bd41938972170c1dd8562829b1b2c36485ee80c7064c01b4017802e018c58d410b8b2a12fc8d3406380c6042c37485230402160445b8da300c1042e00b8b1700c6066c03b801700c6042c0a68523040207dc59884f283ef159c2ca874d0bb1053671e8609082d042e03b801700c6042c0cd81f70e0216040a68ff5255a1e8434687db091e2d2c59e896f16bd05360fb87011fea4ab47d187a10d1a142c0a687db1aae2d2c4b78b3c8217005c03b8063048e1c040858657128614bc10281e9002e245c590807703f62d7c1128d34848f07dc380810b833e43ca031c10b048e0bb400b8063051b2c442b78b1480c7005c1f5812f00c62c4c2b48b148217091c385801700ee0ac48c1828d0b42042c4aa42b1848e1c2c176801700ee) (ReplayFast.packedGroup 6 0xf7411881f505de02c403183e506be159c8f1847f045a2f5c227870b070d113e23e8165889e0594296438799020e1a276cc81144911fe385895485df018c5d9856f05dd0f9603b83dd974615bc5dc437786f2037a1a4d12900c10bbe0318b9e8493522c2a08b8e847b0d8c2aa42318d82159c3a38231047a2f643838272847b28e41a4423186be07d6552856f155106e69cd8325062e201c9d892e1038633842b78f8682530ddc66140638d8602c4031812922621acc276916a82531c3c089c58706be394411840638162161c1af81f5202646e48de81130372009411e806309364c641184113906e0f742c391bd02520f92031c11308fe018a09cc139036d063e3e7818e84371d3c971837905de22ec8b1829904920d3c0f1821b120614ac12b44c7840e16041ae8257029617da24ac5591225114e0208109011a01ac24a82d10eea4ba49109263031a027c29d845d08a512d658f83348873090c70b837ba6fa29fc1198afc85db1c143e780870196470417642b78e1a444c9564241845a01c20c9c0831905047e81a8459206a047c4908684823f1b0c08f874f0241047e0c9811f0ae21594478903501322c2c01b832908a900de11f823d006d064e3059245206a4c642f6811f0ab615c42b288f100c2183c1f48b02823f09040c987190e3e047c6ea4241a06a1ae49eb837b0969064e0c9867f03f5064e81a916b01321a0422a87170e9e037406584990326157c72584c70ea60c3a08fc559023e154c4b587070d024b9477a92450b4e45ac02f82b70932159404c86c3076623541208a3b277e10e403045718e9a1a04922849b274645aa10fc6bf043e047436e45659b7a16949f0455d80d60244246924e8223044443c87668a8b27bc458823315710afe99f8ae2841b083415f8fa28a7f0f8c03045378b02507a279c0770dd913ae06480c706f9124e913920b0926249425244e980ca01ac7a9446181c63a6c3e04401a4de0c921f7cdeb0f960b0a1f2c075006e08fc2c843c38bda08f4306431b8dce0c6a095ce070256343a014d16b0c16017c014412d86be0cf410080b1025a13cc89f4387870e29742b58a68870f15a452d4375846e4b1218dc31b09d10c1e1ae81ff02590ba629582c285ab051c4af804f02f50af608b8ced0e8223ba14ac0d901b619f2057c0b106be2f5c05792f2846b003c00b40af8b0e02bc82641958b0e02bc1f2416181ca33ba007c077001d054e2d487a88277161c1ae81a102c22752089d2952355003e8c18461001e054c1ae85870e8a0bec8b0915d01620ba418388031ce2275408982bd0d3204ea0a9c1ff001e1d1423085870e0a0d743908235075e0654468837706ea0a5415e87ff015206840948152857b16b44578d0b06d50a561ae8745075e161c8b993870b8a0daa11ac00f032a0c3467687fe832b003c3a284610b0e0d741c483ab046a024c05487050e420bec39c8737093a0b9406f940519d637a471b8e9703c6077c7698d931b7e03cc0ca423586ba118400787450b0e06844ea81290275054e0a991aa82770bec39c81df2356156423e400f83fe003a069c4eb0ecd003e230800f0162161c4ea83091206205c903400f88c207fc007809d8e9e44b2007c53f08c21d3c8978235001e0d840f2813b26ce198c42983ef269a1b34200400f86ba11842c3874f05f608d406c8295037a036c22e80d3025a17d412182bd02ca18ac3c3803516aa44dc390809d1bd23a5c7698e551d923af400780f3011e0b54242806b0ba10bee3559080846b1d3c06988e5046a39ac5048386846b1d3c96e86fc81a711843a7853f0b0e0d742fa823501a60484741874f02420d7412183890a8a0af478f8537037a33d40b4843b05f508d62fa82350cbe0f0c2878ae68a8b1d3c15883971a261a0a29bc8e50a8a1bf2069cb610dd6221442e8537046e034a2a2c74f225e161c227812108e6157229bd30b190a2aba069d2b9254e215c2fa8537144628842b580d323a227e211ac5f516c23ad411a412d825a4fea17dce111c66379467f803d05f514fe1038461040a176c285853f0de2221442e88a318be4c2c557453f8162240c19a901e89d700d484944ab97de263432644618bea0ed420d4421990a2a9220dc24300e110063768885272a474455943ef990a2a721d6c3cf0bf90e9621e86b4873319741e8820d841a1a34345915a86cb17d42cb42ef844e0bba0c9c57703250d5e3828834867303cc20d42538cf212aa09ac1c7026904e60ef813883c31ee442f4189837605860898ad0821f1b7c8d6407180e2035c0388745021e0c2489d8545057a0ddc09fc68f203d043e0c480ad027e01c408780ad00ee062456c86730e6a1b8c19c8673239219e41ae874503c21a3c25584df040649b439783af097e058477e410f831202b4087813f80ee460c1ab813f13da33ec129435795b2320219ccbb318a24ab2087c0ad00ee062419c810f15b2460c3fd834586ca3e8a19cc0710e8a227212ad30d2359062603888751bbe0d740c48f62842308dc0f9413f86262812038c077015a0844038813f04aa0ce452c8d3318dd0ce64d98857190229ec545857121e63e8c4d48123057f142c27542558b0a319c39d9371136619da09fc07104220afc1088071074a02b4633873b195a322c4d9825480e304fc03842bf97320afc533832114f50afe32e8c808517)) (q (ReplayFast.packedGroup 6 0x3e8407f905900a6010c35886bd0506419c06480c31c3e388c19f811920c602140a88fcb00822d7483283bb057622ac113809b0582470423b8ac4800b000c0219067018e3cd40fe901b000a3f9419f906316d61ebc17381bf200649847464005a0ce07f480d80050f4a1f0c776400583fa406c0e080430506419c07082771096226c193800520063a3c1c480a28007010c35d86b10d7a0a0c83380cb0192030c70f8e2320be000c7d08065203603f42a68f3520b20b3c08881c92006418c4c7876d2416009c3c983b120ca125410f845d07c9044679a803920b2022c14180e104e2079a032d05f050603840f481c300ca3cd407f9059027a0b3c088906909ee418c0058fe48223019479a80ff20b20e2c16781c300063e8414190670b8e022c1b789610292256a032c1c300063e841419067007203c483485c70cce1dcc3d78f0a80070a0c83380e101ee03ec07c8f3520b2406c1c581c301e241a4051800300c903c615390628147171c72c86668087419c021807b890e418a021c0a31f42010c834824f1e6a03e480d90670b8e25f412c906101463e8407c901b049e3cd403d90670186387c711803b007a3f2c818906309f23f9427e84fb0221019603280f104790966051828f1f41028e15480c3019601ec06482592036153482c824f1e6a0a0c05187c4855301ec833845d070d09661278f350072010c834807b0506419c2e386670ede1dcc93187af19ba400c154906104b21174231832c8553093c79a80390506199c3b7926312f2419a127d06301ee3e84021906900f6419c127906105521174231896720c90aa6833848701fa406c02190690506120c41488272492498c537825b81ee3e8412cc0e1013d093e07e901b01ee3e84833846b0892120a021c07b20c60aa47d0825b0086418407f868500d6419c243846b04b2417c14180e1049e3c0c2d98413094d096607e901b01fe4164045828320ce038416781c304b1093e833846b090e01ac141853b049e400c2ac8a4d20c9093e022906708d603f480d80ff20b221a416784b520bd010e12d80fd203603fc82c82a91f42419c831807b01c2032c0298431008611742319065077612541f9900309c606fc7e58453056a41ba021c25b01fe41641548fa120ce418c243828301c2093c818841f0085093e12d807b0506387c711843100a613d427b84f110f20d2c35f860719ce0fd412785831c3a15fa12dc2a91f42419c831848700f6032c06480c31e6a0ce480d854d20b20f7412d44139052492425743e5a0b240c41f2913d00850f7622e807b05523e84833838788c64194235896720c10ce679a82a720cd0cc6801832d939a4192154d06700f6418c07b8f3501f2406c153c4f709f23f92147c0f71e6a418c14180e1007e01e43b69067241612ba12dc28320ce03843fc838680f701ec10cd063018e0324065906720d616fc80d852b1f42096c8328219018e032406590670b7e406c2958fa10202416405180c70192032c83385bf203614ac7d080fd1e6a122414180e1083e0a3a12dd0670b7e406c0809059018e0324065852b1f4203f479a828304b610dc0ad425b8192028e14d82a7053e0aa4818407ba0d6418c03d8fa10146406c07e810100ce02fc832406781fa3cd401c810120b2019c83384890506038410c84a70cde209c5fd9263051e0a6c14f825a8433419c065845d08d64e8c83040a3811601ac83382830672019c83384890506086479a80ff20b20b2c82a832d1052209c924926301461e4c83240a3a0ce038406482b5008640c46d6829b01450ad622e846b12420eec8304219838a419c244828301c2032c0558829109a129c22e846308d64194830866b24c902ae141927d131d019e837806720b2040480d806b0506419c05588671052209415a88490cda086215ac28324920cc2055d01b0116419c141833880cf022c035906705060b4403383391052406c93e80fd07b901ee831906b00f641ac83283b901f2406c0e280fb20b201ac83384890506038405590550fae352a055d06501f603dc83380c901560f9415a8dac87cb3cd45fd8575206102ae1dc906709120a0c82d407b81f6416483384890506038403d876d0eee482c3e180ab094e019c1d8845d124241ba03dd06709120a0c070807b095902ae141906709120ffa03dc0f9203601ac8338489050620a4412924900f63c64245407b81f6416406582d1059641bc82a807b08aa00d4175407b81f64164165905505a241bc07b8f3520ce02ac23a8db120c22fec03d43dd931e3cd21c3c27117bd0cb6141906701c212b205fcf350072416483384890506032423180bf0cde0a6c14f8bfb055336b482a4291a0d20a36214906c8507419c831841320d909ce213906c84b736c482a424983a64f3a11ec8251dd908c66b38d650e4107d612483270462005c13983dd0e8e088c124823103ea0c4c2aa825b047a0a441c3424984920a3212dcbbb0ade2e92124c2490106096a124c24904b70cac1ee4249870e092422e823103ea1554119870b05ee06e43768d3b0d224e6c3f69179065a4f9414182a9055a096c01c846083730bdc119870b110a223c3ec918f03720ab212ec2ef001d08c61c3825d07ca1c2c640823084bb09cc383856704b90f962b3835d04e61c1c73283dc870f28942b78a2085df020c64242318ac62e7a0fac2490462) (q (ReplayFast.packedGroup 6 0x27a02ac48708d61024021404fa0ce002c7e580411e6a347483083eb009e118c0299064801300240058f730006016423a83bb07f202647f080550fc62c2c01b86b70c15015623a89668013000c23a8fe106be002472684ab0a3613842eb4009a0c6016423a80031fc20eec0058fcb080e10c428c8f3520ce41b41fc803b01de121c03a8079001219343b68829020a482c02e80851fca13dc585405387760264001808b00a6101c21890631e6a13a4833906d01de263c24380090eda20a490583ff0806004c20a805d09363f9427b906b00ce406c03e81d480a7419c02a8f350a3a014a02ac0e900aa418c243800b1f9601041dd8b6b00f248843b6876f0eee482c93187c307fe004c02e8fe509ee41ac033901b00ca400c0e5925f013e14ec22e932480cf16fc03340658776418c02a80e900163f2c02080790eee1f0c243876d24160ffc009805d1fca076c27b906b00d6022c04c800300ca126c06f807d8dae0b24467905e80cb418c243800b1f96010407480790eda482c201841520d901765b59155090e226c252900320d60a8424a40539c9a3e8407480550776418c243800b1f96014c1f9845d00ba41a4032815720363dfc964848280cb002c0018fe50a0205ec24f82c91172335c801405d80163f2c0b8815f20363f947bf81c100ca1de202ac3bb20c6002c7e5840708220fac834805328fe05c428e83f31f42406c0af845d1efe01f47f2403f915a21544b24039839e3f92005ce231c3e00fc0058fa10006015401c800b1f4200fc0d68e1f1c4625c201cc9c70165002e01f85b30016418402e8f350072406c83380670856148c834406781c6263c05087730a9641aa01cc05d1e6a00e40059061007e065c1a3906700ce0fac027845d08c61164832405d8136419c01f805d02d641a42d990630822121c03d81511fc901ee0e089d900ca1eca02ec0e920cd002e00580e301ca026c79a400b801641a40b5807b1e69002e0058fe500ba01ee68e906680bb054479a400b8016205402e9062801700fc2d991550f5e226c4ec800b2005017643e9066809f263c0718d18807f013c834803f20ce01742e3829d20350176833805d029e3f9403d805d20c601fc0e380aa80ff013c8349067007e101c00080650eda01fc3188f3480ff058c02ec04f20d2419c01f8407203601740a890631fca121c0e08065104a0082032d20b244e0ffc009927880bb3cd4833901b00ca41ac02e9061007e101c050807f1f4102860798039131e1dbc3b992630f5e027c7548cdd08ba0cc203fcf35009e41a4833819d200606fc17387af16d6418a032c04f20d2419c01f80651fca054479a80a100fe406a050c065029e3f9203fc40704da16f2032c04f02661624280405d80ba406c0b1803f009e0f1c02e901b00ca3f948338f350146276a02ec3c7009e00fc02e8fe500cb054421a405d8382419c027906905ce1ed493189791f4206746939002809f149c01f4009a0da3cd4711924924fa263c03c807f1f42002446e891b1086105417281e0807f013c0b58f3502ce406c02e906104e600fc07580790eee1f0c83380f110ce41aa027d069025e213c02e9061009e3cd421280bf034e4ed409180c917a2019416683130a4a4762032c12f109e41a402e9061009e3cd421280bf034e048c0018e1f1c42388c16a831b0dce051c9d98cd311d601940508bfb1a35032602e906120d2013c79a8425017e213c351857e817f048c097805d109e013c83090691e6a109471080a1017e0f9c32d8623187502fe02e906120d2013c79a8425109e0a6c1af8f350bae21640d58fa08147065c3b68cd1200502860fa87eb27960c449f882cc80bb418c02e816b1e6a059c0aa901b017e3f9202ed06320d2017479a8419014211748338487019203bc80d80d325e2028a069c45d20c604bc3c983ff20ca002472680791a323e82064c4870832120c414924924fa0ffc00486668143418c20c812f10460eec83280a10f263e8440a81a3033a1ebc80d9003037e031e173906680bb01740018086817f13e4833404f8006013a055c1972005028e3bb898f03463e82050c4190772123482d898e8137058c80d4085a0c61e4c201906513361052033cf3500720eec832906307d62d72032d14501a5010e074841f013d001623589748007010c7d080fb20b2000c83580052036419c2df84890506019419b87ba80cb000c83580052036071483385bf01c207ba021c00320d6001480d81c520ce16fc244828301c20aa42538bab1055001602180cb018e032429581011f424164002829b053e41541138292800b01943be80c70192032c2958fa101fa3cd401c800520ce03846ae815b01424184832845d24c9019606380c9019614ac7d080fd01563cd2002c53b00060864002901b020203f40328fa1000641ac05f906300ce4192002d067000641ac24480e100090196833800320d6122407080f9203600162df81c50b1e1f343dd81ee8007419c0019061000a3cd44ed876d008b482c25790628017065c80d4005a0c6000c83080f71f420114833846b095e2044931825a8007419c03d90670006001483484f71fca002c79a80f103fa406a005d06300860a0c07080c7019203fc07e90592036070400582d1059641bc82a8733044e0a4c1da8dea800b000c002850b00861ac435e906701fa406c2e3850501ee) (ReplayFast.packedGroup 6 0x262cd8a9e8007000c307860b07d210c4983800902821ada004c0030c1e10c430593070a2a02b49f180970126008c67988fb02ba07c2001d3e3001a014431080090006025404b80930132033c06880230a6619f48b4913522760064193814704d2000486a90d11f7242448078ff1090a03a416981348033008c04c8359002e43444dc89e3087e2652001c0090006003431080510d6e1d4c8b58431003231b40d281cd0042009c0e6874f052a1364735850102ae277a013c74f02ba140424e864680430d44062401980120034310801901fe1a243a090a28033000c02886b70286087401a87530012003431093e30d8634240d986890e82006431d834d247900663a0835906fe005c002400980060034310805127c6002435b875302860874342868101fe1d043a78e9f00274f0400b800b86b20012004d1b70d02149c06880cd0132025438787170e82062c280923d054900165e381870011000e00183b510e5000e36180030862181c30a84c3001a18849f18141160e3c8448686b1000900265fb90b8800b050400b8bc706b20034000861d048e127414a86470e9a14d494940038a4e0504983916a80030a0c002901b20ce000400180ef00a5000e004906520c61e4c9788777000a406c000800b1f960b7c02940018002002c7e58fe5020e002483290630772123403580052036024400c879d1032498c2228447000641ac2a3900303323e84020809f01ce02943ab90590536083c14493a920a9000e831800920ca3f9400080190f3a2064222853b24c6484c00180052036002c7e581070042400c680801320be081c7814021800a406c0058fcb012a06643348fa120b20104073809e8027001480d81d900163f2c0838d0120be0bc44504003a0c6002483283b9091a3f940008021080a00643ce8819088e179c2228793080e004c0058fcb020e01ac04880031c4241bc30d86450a9240c40238757042a009c2a19002804f01ac00490650122002c7e581070772011c3ab800b1f96011c9318005203606647d0822f01490066004906520c63f9400080210f26101c1dc848d0026002c7e5810700d6001480d80910006387c71182fd094a226c4ee832720d6400c82f85492062011c00c8447103a1d64107821320aa3a043c0839b072a0e740d482c68033000c04a8503000a406c0048e1f003100860058fcb020e002483283b9091a001480d80031c3e204440a881922aa111c17e84a511362774193906b2006417c04a8503003347fc2ab8e81102e0e7439885b480273f94831800920ca002c7e58f3500760fac009879280033f9400090668027205497891550eee0d9c3ca400188ba002c7e581070012419483183b900d6001480d80910006118c22f8fa120c23f840cc9003038e004c07780f51e6a41640b882b3057241a482a90310002084c5f94013838e002c7e5810720c6001480d800920ca004c3ce9235242615740c682c90a8e41ac0ec852b093a41bc16882d720b20acc82a4013838e002c3ca8fca800b002c7e58005038a419c07985bf03de1edc91a803920ce418c00c83eb0822004a00cc00920ca0ee4924802720cd004e0af9068800b00248328005090a419a002c013008641ac01f906f0006001482f8021009e012416c801903c63f94009906920ce171c03d9062809f01ac8314049800a417c0099069038600248328091092e1ecc06340438522419a01fc00520be0b74009906920c601ac83381c30012419404888ca804303cc8334005802641a4833800320d600147d080930a0641bc1489063001241941dc906d1d1249244148020802741ac01f8013000a0fac3e78fa0802741ac831800920ca002c0098fca807f418c004906500163f2c203801389ee1e4c0248fe48013419c01f901b00864184004800b1f96004c27b90631fca121c2048cf70093455c4444013807e406c83380f320d607142df81ef00261eca022c9c708e100fe833804320c20024009876d13b605c479a4013808601148304009809241ac834906300163f2c0099003021200147d0803f00124182024c0051f42013c058800b1f9641a40028fa1009e11d483084d30092419c20e845d0026400c08489650f321efc1eb85f50486002c0028fa1009e11d48308fcb0026400c084845d20ce41a44b28049083a134c3cc87bf07ae40c42fd906c809f010c830849900163f2c0099003021241a44b28791026e013c80d87c70a76063405a81c70bf23f94029c1571e69013e0058fcb20d2004c8018109037e27148334043800a00247d04013800a3e84009906b0332406c2ac849924d2418483390690086117466b841d00163f2c269804907620f54831880b1052120a021c0051f4241a4833801320d6066480d85c70ab212649349061083a002c7e584d312260ec405c90628027419c0028fa120d216ec0cc901b038a03cc0f787bb0f860a344334005a0ce03a40058fcb0082013c834804320c210742698979000a1df40098e928087013c834906701d2002c7e5804120c61044243804308ba118c83283bb00a6406c9eb906720c6121c834841120d616ec4be84ad1e6a209424981571fc9014e243800b1f960104208804308c6419422e80e90b8e008441587af03de33740e29003092a41aa027d06701d2002c7e58041009e418c02a906102e2014c80d815f20ca3f9423188891af6)))) (q (q (ReplayFast.packedGroup 6 0x221c378850b00ba21c4407808d0122002420b88990201023e048808f03ea38a2077c94b01de03a40108389002e01dc078886d110e017405086f113ae1b2c4a280f90a1603a489484e7130214444d840f181de03c44a280f7127e03e607480210712005c2f49309092203a403b802107120244047920d212e2fa492b811e81ef03bc0788945127e03a4374834881e3024404785e70caa194c4eb865b0cb223fc031899681df24fc07480210712005c045c04f007d002607480770de2142c004402181d2022c0788077004203dc9148914804303a403b80210116248c00780ef00ba03e44f2402181e203a44918021001e2454366808b09e5008601080f681f3313c07c40f781d2022c02e808301e2248c4eb8c4f01f9008611b823901d2022c02e892311b6008445a40f1811603a445e80f1117a022c074804f01ee272c88b800d130103de07486c901ed04064dd8d91136103f637686cb128903e697f894481ef13cc07440f1a80a34ec4a2408b9246022c442886b127e36a44a5408b8d86221495c808d012203c43a7804f009a022c01080f712ad022e3ec808b011e238c45e82330556196c4a540f181e21b0c95c808d0122255c3a7804f009a03de2a78121126503c68c780f111c624149c988bc81e31d1495c808d01220d5c086892d1b2224ca077d30b1cae36a2074d2b712a100ce01986f681cf460c0fa40e586ba1d140fd40e380a607d2070c25d05de005a062c8d90076247a02fc359178e119452b803b167500fe0708ced018a4e8c39587410d12021405180fb0e8233b437080bf022e003407080c5007e182c1df8c7122ca208ca2a403f822e33b438286c300be181c01f94730a5a0f7c8d940c58dc2051c5e68ced01c2021430787c701c6028c08b8741001a1c1436180c510e6039401f80bf01f651547128766818b33b43a0835f0a5a0f0c05380c481cb12dc1cf813103ed038e2f583c481c302140518ced099a00fc07d845b226e46e2042c705010a044c07080c3003600b41bc800d010e4614187930904c609e2070d13b06e6461430586bb188102163a086810ce6220404240d581aa196423440d58df62652042d1350e920214011894712a6253449586cb04f5034e01180990e964342064c70d0fe20c9451682331561031e95783ae818b0a6416140bf8a721d8a05cc68f01be471439b40b5860619ec34140ab8e1a224c3f88332814b3c5c0918025045a18ba051cced022e0dda050c0830dd9027e2f183b7046e18d48f0409b8be221ba044c57902a5021634a81f480ff0d7c284407d8e020be203dc35f049901e6061843280df013c5c0406b8cae07b2033c79b045645dc1e393c70649017604192be80b302c426340558bce01ba013d2a72572009a029c12b00c1013602c8a2500aa01745dc8067176601345d88b9c809b0154512805d1772019c5d992110bd201648948053099203540268f5680cf014c58a863f042101769f1805880ab28940298059176a4f8c02e405380b2014c9f18bb880a7020c0298055176632140428aa9110a501442e918f17761b2403d822d063e1a6c033405580a6020c03c81f500b244a4a028b8f177601f47fa4053810601e40fa8bb50d96014c554806b255a1c045db405381062ed436586ed110a217403c8b9d00b2022403f822d00a6145402a8bb280a72e3c056805280ff020c3768885231e01e40fa831f0d2e4ab41aa807e8113020c5da86cb0dda22148c7885d00f207d45dd8ff500f608b418f869b00ce2ecc031807f971e01f632c8bb680f701e40fa80831fea2e7403d92a7231e009441b8123078e3c5a03dcb8f015a082203cc05900f62ee403e807f176601e4042c08325fe4afc5da9405177501fe02c807b1772020c5d88089176a08b4365840080fb016449d807d02562eca03ec05900f62ee403e8c8f144901f602c807b1772020c091851900b20f847208b8f174e1974381820c80f71b6c298406b8cb62eda033c60107460f1c41b8b8e80b3289495b8067176a017495b8bb9230633045bf8067176a18dc36586eb110a4a9c02c893b00c2045c676837901be01ac22d828680d7460c5ce8b7f078e0f2c8cb8b8e80cf4adc251805880cb142c9584059976601645dc823500ca31c466040659766019402c8bb9046a2dfc31e806b024601ec5b68c850de22aa4442888f10ba201c3c7822d00cd01ee0ff80d71ce22eec6418aa880f3221402a90c280d701548764067a6162eda02ccbb300b24fdc5bf8bb300ca28945da80670b064c1431985e327fe2562033c633173a07d42c68bb680cb28940328b1516fe2ecc0338b8e80cb01941958bb880cf0f3432e8641046e3be41db4065971e2ecc32e84ec80bb01745dc8639162a0944308835903e6000411b85ab176501765dc8639162a01743048aa880bb2ee458a82510d9a18e43b4832f06c21d3c3088309074e240c0b781f319d609ac82e4059944a08d45dc93e316fe19045128b1519922eda02ac2371449014e5068bb2809f1d34100804f243d0146422860a809f14842cd86ee80971b0c94d404995be27ac11c8a10808f4cf4540823315fd010e1bd8df8808307ac363876a807f1d04344403b84a2000201ccceb11b9009e259804a80430c241ad83731176458c37083791206076410d82e880331d1489785950b0e054c29e84df232e09d2006c0031151) (ReplayFast.packedGroup 6 0x2dc16280e70f4d02166478a1c8103133c052407f8116018203dc75b06523b3436785b8809708d40fa8344806f00dc014403f8106189201bc04b006e00fa03ac5110135014639a87a68097012c1af91e30579012e01b81f5002a2214045804b0f4e014455580578cae2aba028c0e10cb62efa025c3ed01c21cd201bc029002a221401b837909b61b7c3c4804f0b021c141af807b138e478c00381f901be052c05392f2806f113411291d508ce1d2426b87a68053001400b400ba212443c2a39016800b0ed401c87450252002c20d8005001600a406b8090805706dc92581ba80530d7410191730152492c0d0400b83fe002a008d0790b95002e48181ff0022002c065813e80330ae4038401386ba06244ea401186ba478a005c3010d32029c081835d0e8a0ebc002813b02d202040388c61037500162d286df000a01dc8b187450e7246b42bd801123da002a008c49b1ad9002e2bd800f01ca1a6410180a7055e048c58b86cd06261bb4442918f07260c8a002c44d01ca458c00780770e6a002c56c84bf28a6239400281911f1a1b8c08792450936094c02684550e5e12a46668315168607d44f4400ba2c6039425f945308a202242bd835d11ca1d14382840b05f61a7c10180a90c5a00646508380800b15ec3a2855f04aa158435784c509361ce422a91730d31000e1da8017000201d41ac8177178e0994062800306fe13ac3a086df0172015c35c84c3098200dc305400386b2099400b8dbd0009000603a83b50d86000c03f800b019a036406d81e303ca169c8c08011002600a400b818706b2098400090b9005617a4028829680570a545e38617217500a63618029278217a413140138e8e1b6495891ef09e20e0c02588c2801701fc001804f001617a425d85b10e0e03ba005c07f000601d41da8085002601fc1af8075076a00ac00b837f02b2002a015c35f00ea004c03f8003076a05649e087cb13ce1a12009c07f06be000c03a83b5047e0214009802b005e024c4a980f707de4f0400b401380fe013c1da800300ea021400980330b61004e06e86d11da2004a042c7470db24ac437a898b09ee0e0c1a787cb13ce1a0a03fc075076a013c3a080b501d200fc2d78017070609841be877b0f0a2f1c062807e8007000c3a080850d62268c2d788ee810b000c03a804f005600fc18e4003809e000c06180cd019e03442d8857b04f9000e1da92b700060d6439f806080074adc03085270ec2000c0a0811502f9019e00a844a80671c1c2bd811306be00ca02fc7031a19016e07a84890201015e2d7877f198500e60458741010a005c36f83830dea28b402d808b010a005c36f874107061bd40859405178e03140008ced009e015c1e381111216460c0fa86c30072246c128875b017e08b44398607169202e47e9859d01f6048ca2a405b8116021400b86df0e820e0c37a810b280a2f1c062804f000233b402b83c70222460c0fa850b00b600e448d8251017e181c5a48a9b16c6060432d87010246019a02dc01714ca285c5448a010da61c042f3865b06260ff42658a0e80af183c8c2916b10e61adc02b86c30d721ab402d89a302165014045874103ba02e408b838304461bd45f8901300bd045e090820328a902e64d18741017104463a086df00060444328868882231c14361860f22d61ae456d410b83a61d04a02898a80bf005c02f40f983ae03ec7f0860e80b7016c382939880cb005444280830f4e3fd4381806481431fdc20d409b8a262e7200ac0150e9a020c378850b01364754309409b81f2044404d8083257e028400a86f10a16042c8c19359171214446268c9306ca34f2088c09b002a013c04186f1257e2e042888c71191503e6050801501061bc42858111153e1664a1380f9042e19d40278d4f005e23b2088c2170e9a15f42d08e3c8143026c00a88b701421b2c04186f1257e30e428891831921026e2978015802a460c04186f10a16028436592bf0dd24ed42f78147238e026c91e84bf247e4a4c06692e70235005604186f10a160284365803f230607d400a8111194e32bc1ba8a74802b07d401f80830de2142c05086cb0dd2143c088801514c20dd464641118ce61e14314923f0686471a086c70b07220e3415681c302c100260048d048213002443d410580121dd2080c009256503f62ed85030d0d03e612f880c81ef103413140f1852e17a412240ef897e012a05ac741016903a603a822905d60c0c3414085809e164c04288e4812323940e640658122329403286f9184102b60488ca500ca4f8c610409180ee02b464f809115e21ba40328c21137a013c0298c9b03ea31e428785271db63e8c32d8ca2815b02440708af0812301dc0488c9f00c6024464f80ad045a460c9ac8c57272a328c32c82b681230244074406580ca29c495b8ca50c861bc4442885d01e2327c11b80ee81e34adc203806081df4c2c651406580ca329428880e9a30631e2048ca71012208dc2fa8ca5190218fc32f865d15e2315c05880ef116e326c28780e881df02c4610812d0a22326c074d0ff0d3a12c2048c74727c630840488881169d02465388641046e33e4651408f80ee0dea046c04f0485017641b946b0bba1a02010c123137d00264a580ef01d201dc6d4886d110e20843788b250a160f1c0048df5011d0026074807701de36a44368821164a0f1c0108389002e)) (q (ReplayFast.packedGroup 6 0x10602d807500f20054442885d01062c94020835f008e2e740378015110a32dc62440758082016c1af804700f201bc03a8015110a21740418db7169a2e5203cc8b7006e07d4041805b00f23fd46408a670732296203cc6570cba016c5ca406d802a2214041805b0a1a0f3c42e930b070a143202dc235002a221442e80830082016c012822d106e0f1c27f405b808208d400a888510d6048c861822d0f160a14058858708fa10f46cb82371455015e024801e8083038402b802301c2460c42b8235002a220c041804110d621743d381f515662abc4708aa50d922c94985828b00fa0f1c1e483d315460c5c1d28d3e8083221400a8234804f132401b853b0ad60192008c1ff002e07fc1009183006e07d40f48015110a223c4438807004e00442878b69284a1e6c1c88b9f05e6218432b805b2306010202dc083084101060578c48804f0804026401183d208048c181ff00b600544478807111a204c0418327006e07d42e680110912009c02089d317fe0e441c780f500d901060f4820123060054446881303ea020c00885890081009e00a888d102607a48c1820103ea020c0088589004e0106721922b003d009e0ff9183040207d401b8083002a07a400880e1111a204c2e68489111e201c193802711fa2afc1c88041071e01b616781d1020a4c541b84027a30608040fa808303d200442c4922b230608040fa8037010600544428321003e0194013865718dd016e0fa8b69173a2e7c0418011002a223440985cd111e201c1938037071e0e4416781d100da26b402d818506e101b67d28657174101ae85e804c80b307cc5af40138e9e004a029c2d105b60a02003c00701e1011600380448093001c0904047800e123a021c0070b8100f600385f28057001c2774029800e271a00cc00712e1004e0038720801f00143748028800b005c8c180070032161c183835d0026003c002806f04861d3c3908a390e7601dc1768443003e1e7c15f8049008e12cc2b58511257e379c7f78755110a36ec95c81830aa2192428340198836004e0078013000a2f0a009c06f0026460c03a800700de004c6f68883223622149538019001e1d3c015812118b22e7458c801e803302c418385f6802701dc0098059040e0d6c01e81231aea0064105403d80ee004c95f8885231e01640078b1704824952009c00f000a001c65f8581040e377c3a8835b0612123c4e38903003e01e400982b101fa1f1c0c78c668057001c1ae874f061208ec51c801fa56e007c0568baf0047460c01b401f80462ebc00b8baf003e064c5d6801f0cb62ebc3918065005624d40718ba8803f2eb45d78aa7007a00ac5d4804d00c61c9400f403d975a2ebc3648015110a21ac42e8083154e01ac37f9183171a0a2c5cd4023975e00f40078015110a21740418005015a1bfc0118071045a4c2c6299183051631d2011c023175e00f40078015110a21ac42e8083000a02b4364806b1759008e5d7803d001e00140568015110a217404185f513ee4c2c011403d975e0014056807717520ed436486ff009e24d45d6804d154e014c32d84a9173500d61e7806e8057013c5d4402395de064c64e401f80ee3fd432c8b8c800f11e400f802b06a2007c7418083000e1b0c36082430085007e361800704861b0400f8e83011e37e200fc00700560c342d183050d4a007c25d80df028a06f40e686c304861c6c38e87150d8a1a9c1cb83a113821fbc0fa806f004601dc03a8e171b263b646f48e970092011c1ec843b02ea0da425082311a0e041c075810880471b0c00382430d820dec0118e0d00de10b42148cdb02ea3842015c02b000e229c36083590d861b141218df906f6151402480372852011c1b18e688057229c354802b05c60b849e0402b800e1b3c19483b30d4e007c0a38d1100561a9c36783290d42115c0b68504805701bc73b842319d1008e36186c10871007e36186c5000e007c04b80930046451401a8e171caa350401b82a30c9e23e448088f70cca3b8200fc01f0e2a00ac01e806d25ca0eca036c47306d500f600f815f0056007c07f88c88057007c07f80070eb6073406d87150c8d007e00f80070d861b04362802b00da0e24182830d0b46073412188a900de09bc683814d1c2e00f41bd8047001e3a0c52f8ecd0a2237a42ea836c80db00ac003871525ca1b0c36086c50486173c1ac917d04de37e4463852706f60f6c4c24035800e1b0c3608023228a2b0470b402b800e1aa400f93c11a560b8c9f8835125ae1b0c1218147064e1c54353868100560cd4904402b8d861b04293816d04de38dc6838d651c2e35046c9810700d9007e03d802b05c2098c00f80350a4e1b0c36086c500de09bc1fb8eab1a0e103c75e407b85c21a8435387f301fe007c0438267028e269a015c2e1000e1c6c133807f1d9a38b436281f505c201fc766833b0e361b0c38e86c106a205e43ad92d700f6048c8dc802b15b202ec42b87a7110a0054064407f8d52257c6958e0a80f70b848be92d70e361c7435381472412257c09c807a80df4adc5c3807f010201bc05b85f5046a005444287a703360b12040cb87010202145c04081809e01fe0408b8100fe2e1c5c0802980520182040cb87016e08d400a88870112039c3cd82f50cae309c11a8015110a4a9c8c7885d00ee02c48c18c1509ca02042584089970e08d400a88850bea) (q (ReplayFast.packedGroup 6 0xdc00a800d000a015c05540098046013c00280010006005c00487ed0fb600bc00580270472180c00840098066013c00280010006005c017800b004e08e4004831f10ca0fea005c04f0dfe00140148011003e17942b5805b112500263ee8807009e1bfc00285b304724c4405581250ae6043417b8014800300cc0118003006e005c004800b03ea22543e98941005a0f1c00183d1000a484402480110082006c02a80008017013c00288b70069002600b80090016001401a88b70099002e027804a8013009c00180370ade1e9c40087c9078e0144091800915f6470c0128311002a0bdc89992e106c207a40a393c104964f9413f80731be200ea004c22d0c1e011a000c00100121d840054017802e00740164017802e001432b8010806300e404e916a802f018c00b8026803b1964008400d801a002a00cc3d10155001e41e800706ba048c1038581036a3d8c0ef8670800f3d8c09182070b020d740da875100b20ebc27b8341076a210402e8019008a013c0018ddf033e00c400e811d016647041938353018e147c01e8007008e00fa02ec7e1163e1a1a02ccddf0881015e11b80048077109c037401f8e0e007a01cc0030a7d005e32d801080170184001c7410d12000c04580030dc21d049fa803b0a6e00e40fa8017003e1c0c001940500920014005804700b100ee001830b06be478c05140398b3e000c41c800b000a50140248017003e1c0c29b8047009615a402c401788b6000e9ef8002801f0c4c0124003a80a1d040018963198e35a2001c00f06aa000a007c011002a000ca0280490072005c01d800f06b100e632d8025280a012404f80390009000e0168057000600e202bc00500ae016e11b801480af001432e94050092016c3f687db00ae399a02dc005002a0edc012403f80de0fc401f8fe3208240cc7948847203101662ff80578c6a0052002c0051781014e002881a80a30014064404b800a2ee2024c005178d011e002837a808700140764041800a12f201fc005097100de00293d8806700145ba402f800a2f3a016c005172d009e0028ab0804b001458e4023800a2e8a00dc00512a5005e0028a9a802b00145164011800a2f2a007c35d0b0e010a005c005011632f2004cb0b003d001600580150b0a0014349800f000a0054004804d0992002c01180370dd2007c2b483b500c2005c008400f800a005405e800e802b001400d85e9002a22cc12486208037006c00a800b000a25fc007401b8046005400481f5001600dc1da874f0036009401381f510ae01dc393856c804f01dc557806711161ff455984d1151d00960128ae516022b5c582939d00ad009642b81f500ee15b423785c88037215c5b08ad305fd0056005874f000a0054443800900461ba400d806100922244026801f0e4e017a00dc00500160024011874f076a1ba403080491122007c0268aaf154a2acc9ce8aa28017008c00286e900c20094005801700c6460c23d40178b6e460c567400b804600143748061004a00240058017078201b428a40178046001400480250dd201843858017002a22149538001009a143c65588f28017132437480610e16005c00a8885254e01dc04a802d003600bc04980990a66035426b8cab00022c0c026801f01a6350c00581731149009600b80230012001401b80e700230054442918f00ee1ba403287a71fea237c01986970e024e6c5844009809e00160208005002a221c008801f001201641de8b90801300240088037000a007c01280270e9a0172013c015110e010403483bd007d00960208011003e001400483b500d2009c19e8b9e8023001400a8009006e1c1c014801106ba009422e803f910a0104034805b00a1009602080090e0e00a40028015110a1d3456c80510a2e11b2008c0470011001600480050442005a004c04d0012001400a88850096009411680110082001400a8885231e0c7c34e803f00a500460208010804b00240028015110a01040088009000a012c1af802301621e2c2c38257024e4b8c06083192781002602580410012013403587f7016200942c382570902048c00b83c7002a221495384dd173d01ae004804100e2005c00a8885002300445df8b910cb20142008c04109a900260268023009600dc0088015110a0d7c0208009003e15ec294918303ea014403580b1032a4bcc0b291b880d7010402cc6e5177d002600a888d1026220c88d888b22f2221411684070ad2010402880090a1e014e8c18b9e801301dc020805918d6390c85e858b00a6070c0798bbf127a1964004405980822f0a008c22d06be010403b80170e9e0c24024801f00220eac02c836100d5012e020807503ea012c00b8015110a01a4028404b80ea07d402080230e9e0124025806900c9012e02080230e7601dc034804a80eb01d400280a1002d01d60208015110e013403a8bf9003e01a402f4075802a2214020802300ea117403c806980d22efa03cc8850082008c39d80370f4e016e020805b155501d6020873b15b213543d3405b808206e45b740378082289c02d80630b0e460c01b83e30a7a183c036c89710e6404c35b4037806e24c202dd183006e06bc02d85b303ea01dc50f8a2f0d924ab432c8a2a80b70104513804f009901068c18235002a2214953807900de010400f83ad00b6221c0bf8b8a808301e4037805b0bea0104217823700d9) (ReplayFast.packedGroup 3 0x12b723060014005800106a2003c001803703ea0ed400b879b22ee002418f4005809e00041da800b0486011c003835d0b02081c0028013040a05b46a8400580020044110804f00020ed40238005000e010c997400b801a002c11680010e9e0ed4001801706ba090c4398031006e07fc1d483af01f200840d8400d801600041da808d03e9002e0058001076a0022005c0011bfa002c1ae85870025002e6fd801503ea003400083b5002e00b4011800b004d005600a8001009e015c6fe802a801700140298018801300340234001801207d400080170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35688 : (runProg 6 (evenMask 217) (s35688,get4 s35688 0) p35688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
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
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h99 h104 h107 h116 h117 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7320,(R u1 Z3 1)⟩,⟨(R u78 (R u76 Z797 76) 78),(R Z5071 u84 84),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1788,(R Z5643 u117 117),Z1788,Z1788⟩,⟨(R Z2584 u58 58),Z6368,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u76 Z178 76),Z3854,(R (R Z7616 u99 99) u116 116),(R u76 Z178 76)⟩,⟨(R Z992 u28 28),(R Z5182 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5772,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z6560 u28 28),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4252,(R (R Z7828 u99 99) u116 116),(R u71 Z368 71)⟩,⟨Z1210,(R Z5303 u117 117),Z1210,Z1210⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6016,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6759 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z598 76),Z4511,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1602 u93 93),(R (R Z5526 u29 29) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6198,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3378,(R Z6868 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3672,(R (R Z7451 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5686,Z1831,Z1831⟩,⟨Z2652,(R Z6411 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z270,Z3879,(R (R Z7695 u28 28) u116 116),Z270⟩,⟨Z1080,(R (R Z5223 u29 29) u93 93),Z1080,Z1080⟩,⟨Z2035,Z5831,Z2035,Z2035⟩,⟨(R u121 Z2949 121),(R Z6610 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R (R Z4370 u29 29) u93 93),Z436,Z436⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5437,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2274 107),Z6052,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6791 u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z686 78),Z4566,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1649,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1649,Z1649⟩,⟨Z2437,Z6242,Z2437,Z2437⟩,⟨Z3427,(R Z6961 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7514,(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5132 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,Z5709,Z1885,Z1885⟩,⟨Z2682,(R Z6456 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z317 7),(R Z4142 u84 84),(R (R Z7743 u28 28) u104 104),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),Z5247,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5868,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6652 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z4400 u29 29) u93 93),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1381,Z5466,Z1381,Z1381⟩,⟨Z2300,(R Z6094 u116 116),Z2300,Z2300⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6817,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4652,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5575 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2465,(R Z6288 u116 116),Z2465,Z2465⟩,⟨Z3500,(R (R Z7029 u104 104) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3780,(R Z7589 u28 28),Z87⟩,⟨(R Z964 u84 84),(R Z5152 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1927,Z5737,Z1927,Z1927⟩,⟨(R u62 Z2792 62),Z6512,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z334,(R (R Z4197 u29 29) u93 93),(R (R Z7768 u28 28) u116 116),Z334⟩,⟨(R u71 Z1161 71),Z5270,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,Z5980,Z2173,Z2173⟩,⟨(R u121 Z3057 121),(R Z6710 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4441,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1553,Z5502,Z1553,Z1553⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3326,Z6848,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),(R Z4714 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,Z5606,Z1749,Z1749⟩,⟨Z2507,(R Z6330 u104 104),Z2507,Z2507⟩,⟨Z3546,Z7185,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7326,(R u1 Z7 1)⟩,⟨(R u76 Z802 76),(R Z5091 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1819,Z5658,Z1819,Z1819⟩,⟨(R (R Z2607 u116 116) u118 118),Z6378,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z194,Z3861,(R Z7633 u28 28),Z194⟩,⟨Z1030,(R (R Z5188 u84 84) u117 117),Z1030,Z1030⟩,⟨(R u7 Z1986 7),Z5777,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6572,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4322,(R Z7838 u116 116),(R u1 Z392 1)⟩,⟨(R u120 Z1223 120),(R Z5309 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6024 u116 116),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u62 Z3181 62),Z6767,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z621 u14 14),Z4524,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1606,(R (R Z5531 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨Z3385,(R Z6874 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R (R Z7472 u99 99) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,Z5691,Z1835,Z1835⟩,⟨(R (R Z2662 u99 99) u116 116),Z6420,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u78 Z288 78),Z3883,(R Z7721 u116 116),(R u78 Z288 78)⟩,⟨(R Z1098 u30 30),(R (R Z5228 u29 29) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2053 u56 56),(R Z5839 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2953 121),Z6620,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R (R Z4376 u29 29) u93 93),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1352,Z5448,Z1352,Z1352⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6066,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z3233 u64 64),Z6798,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4582,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1655,(R (R Z5560 u29 29) u93 93),Z1655,Z1655⟩,⟨Z2441,Z6252,Z2441,Z2441⟩,⟨Z3443,(R Z6980 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R (R Z7529 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5137 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1895,(R Z5713 u117 117),Z1895,Z1895⟩,⟨Z2725,(R Z6468 u99 99),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z321 71),(R Z4152 u84 84),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u71 Z321 71)⟩,⟨Z1129,(R Z5254 u117 117),Z1129,Z1129⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨(R u57 Z3019 57),(R Z6666 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z531,(R (R (R Z4406 u29 29) u93 93) u117 117),Z531,Z531⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨Z2313,Z6106,Z2313,Z2313⟩,⟨(R u126 Z3302 126),(R Z6829 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4670,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,(R (R Z5580 u29 29) u93 93),Z1720,Z1720⟩,⟨(R Z2475 u64 64),Z6298,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3509,(R Z7080 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R Z7593 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z5165 u84 84),Z969,Z969⟩,⟨Z1934,(R Z5743 u117 117),Z1934,Z1934⟩,⟨Z2839,(R Z6534 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z338 7),Z4212,(R (R Z7789 u104 104) u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,(R Z5990 u28 28),Z2185,Z2185⟩,⟨Z3071,Z6722,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z586 76),Z4472,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1571,(R (R Z5511 u29 29) u93 93),Z1571,Z1571⟩,⟨(R u62 Z2351 62),Z6172,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,Z6853,Z3339,Z3339⟩⟩,⟨⟨Z758,Z4730,Z758,Z758⟩,⟨Z1754,Z5615,Z1754,Z1754⟩,⟨(R u121 Z2535 121),(R Z6342 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7236 u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7367,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5096 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z5666,Z1823,Z1823⟩,⟨Z2613,Z6386,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),Z5211,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),Z5782,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6586,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4342,(R Z7851 u116 116),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5421 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2256,Z6034,Z2256,Z2256⟩,⟨(R u126 Z3198 126),Z6773,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4540 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5536 u29 29) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),Z6224,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3412,(R Z6881 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7491 u28 28),(R u65 Z31 65)⟩,⟨(R u26 Z873 26),(R Z5116 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1859,Z5696,Z1859,Z1859⟩,⟨Z2668,(R Z6432 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z293 78),Z3931,(R Z7735 u28 28),(R u78 Z293 78)⟩,⟨Z1104,(R (R Z5233 u29 29) u93 93),Z1104,Z1104⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z6632 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4390 u29 29) u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1364 u28 28),Z5456,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R Z6076 u99 99),Z2282,Z2282⟩,⟨Z3256,Z6806,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z699 78),Z4587,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1659,(R (R Z5565 u29 29) u93 93),Z1659,Z1659⟩,⟨Z2451,Z6260,Z2451,Z2451⟩,⟨Z3449,(R Z6993 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R (R Z7559 u104 104) u116 116),(R u65 Z64 65)⟩,⟨Z926,(R Z5142 u84 84),Z926,Z926⟩,⟨Z1902,Z5726,Z1902,Z1902⟩,⟨Z2740,Z6480,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z326 71),(R Z4168 u84 84),(R (R Z7757 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5260,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2147,Z5964,Z2147,Z2147⟩,⟨(R u57 Z3031 57),(R Z6680 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4415 u29 29) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1426 76),Z5488,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2320,Z6116,Z2320,Z2320⟩,⟨(R u126 Z3306 126),(R Z6840 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4688,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5588,Z1729,Z1729⟩,⟨Z2486,Z6308,Z2486,Z2486⟩,⟨Z3521,(R Z7143 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R Z7598 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z5171 u84 84),Z976,Z976⟩,⟨Z1949,Z5752,Z1949,Z1949⟩,⟨(R Z2849 u56 56),(R (R Z6544 u28 28) u99 99),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4226,(R (R Z7801 u99 99) u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5291,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2216 107),Z5998,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6741 u99 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z4486,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1579 u29 29),(R (R Z5516 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u62 Z2362 62),Z6180,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,(R Z6858 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z783 u12 12),(R Z5061 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1759,Z5630,Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z6352,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R (R Z7255 u28 28) u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7403,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z5101 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z5671,Z1827,Z1827⟩,⟨Z2623,Z6398,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R (R Z7680 u104 104) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5218 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),(R Z6596 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5426 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2270 107),Z6044,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3203 126),Z6780,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4558,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1638,(R (R Z5541 u29 29) u93 93),Z1638,Z1638⟩,⟨(R u107 Z2432 107),Z6234,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3420,(R Z6944 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R Z7499 u116 116),(R u1 Z36 1)⟩,⟨(R u26 Z882 26),(R Z5127 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5701,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2675,(R Z6444 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z306 7),(R Z4130 u84 84),(R (R Z7739 u28 28) u116 116),(R u7 Z306 7)⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z5855,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6640 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z4394 u29 29) u93 93),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1373,(R Z5460 u117 117),Z1373,Z1373⟩,⟨(R u76 Z2288 76),(R Z6084 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3260,Z6812,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z703 78),Z4644,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u1 Z1672 1),(R (R Z5570 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,(R Z6276 u104 104),Z2458,Z2458⟩,⟨Z3472,(R (R Z6999 u28 28) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨Z941,(R Z5147 u84 84),Z941,Z941⟩,⟨(R Z1922 u117 117),Z5732,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2780 62),Z6492,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4184 u84 84),(R Z7763 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5264 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),Z5972,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6694 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4420 u29 29) u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5494,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,(R Z6130 u28 28),Z2336,Z2336⟩,⟨Z3321,(R Z6844 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),(R Z4696 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1739,Z5598,Z1739,Z1739⟩,⟨Z2503,Z6316,Z2503,Z2503⟩,⟨Z3528,(R (R Z7165 u104 104) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3830,(R Z7607 u104 104),(R Z163 u12 12)⟩,⟨Z983,(R Z5176 u84 84),Z983,Z983⟩,⟨(R (R Z1971 u104 104) u118 118),Z5767,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u120 Z2859 120),(R (R Z6552 u28 28) u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4240 u117 117),(R Z7822 u99 99),(R u71 Z362 71)⟩,⟨Z1203,Z5297,Z1203,Z1203⟩,⟨(R u107 Z2225 107),Z6008,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3121 u116 116),(R Z6754 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4498 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1597,(R (R Z5521 u29 29) u93 93),Z1597,Z1597⟩,⟨(R u126 Z2382 126),Z6188,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,(R (R Z6864 u99 99) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z788 78),(R Z5066 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1763,(R Z5634 u117 117),Z1763,Z1763⟩,⟨Z2573,(R Z6362 u28 28),Z2573,Z2573⟩,⟨Z3609,(R Z7281 u116 116),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7322 u28 28),(R u1 Z4 1)⟩,⟨(R u78 Z798 78),(R Z5072 u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1790 u43 43),Z5645,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2585 u58 58),Z6370,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u76 Z182 76),Z3858,Z7622,(R u76 Z182 76)⟩,⟨(R Z996 u28 28),(R (R Z5183 u84 84) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1977,Z5773,Z1977,Z1977⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z6562 u28 28) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4314 u29 29) u93 93),(R (R Z7830 u99 99) u116 116),(R Z386 u104 104)⟩,⟨(R u120 Z1212 120),Z5305,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2238 107),Z6018,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6760,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,Z4514,Z599,Z599⟩,⟨(R Z1603 u93 93),(R (R Z5527 u29 29) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2391 126),Z6200,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,(R Z6869 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7452 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,Z5687,Z1832,Z1832⟩,⟨Z2657,(R Z6412 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R Z271 u14 14),Z3880,(R Z7703 u116 116),(R Z271 u14 14)⟩,⟨Z1082,(R (R Z5224 u29 29) u93 93),Z1082,Z1082⟩,⟨Z2041,(R Z5834 u117 117),Z2041,Z2041⟩,⟨(R u121 Z2950 121),(R Z6612 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z440,(R (R Z4371 u29 29) u93 93),Z440,Z440⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5444,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6056,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3211,Z6793,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z689 78),Z4568,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1650,(R (R Z5549 u29 29) u93 93),Z1650,Z1650⟩,⟨(R u107 Z2438 107),Z6244,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3428,(R Z6964 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7515 u99 99),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5133 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1888,Z5710,Z1888,Z1888⟩,⟨Z2686,Z6460,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z318 71),(R Z4144 u84 84),(R (R Z7746 u28 28) u116 116),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),Z5248,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5871 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6656 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4402 u29 29) u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1384,Z5467,Z1384,Z1384⟩,⟨Z2304,Z6098,Z2304,Z2304⟩,⟨(R u126 Z3293 126),(R Z6819 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4654,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R (R Z5576 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2467,Z6292,Z2467,Z2467⟩,⟨Z3501,(R Z7032 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3782,(R (R Z7590 u28 28) u99 99),Z88⟩,⟨(R Z966 u84 84),(R (R Z5153 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R Z5739 u117 117),Z1928,Z1928⟩,⟨Z2825,(R Z6516 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4199 u29 29) u93 93),(R (R Z7777 u99 99) u104 104),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5271,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6714,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4462,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1560,(R Z5504 u117 117),Z1560,Z1560⟩,⟨Z2346,(R Z6152 u104 104),Z2346,Z2346⟩,⟨Z3328,(R Z6849 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),(R Z4716 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,Z5609,Z1750,Z1750⟩,⟨(R u57 Z2509 57),(R Z6332 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7207,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7341 u116 116),(R u1 Z12 1)⟩,⟨(R u76 Z803 76),(R Z5092 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1820,(R Z5659 u117 117),Z1820,Z1820⟩,⟨(R (R Z2608 u116 116) u118 118),Z6380,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R Z7641 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5189 u84 84) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1987 7),Z5778,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),(R Z6576 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4326,(R (R Z7844 u104 104) u116 116),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),Z5312,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,Z6026,Z2242,Z2242⟩,⟨(R u62 Z3191 62),(R Z6769 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4528,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1614,(R (R Z5532 u29 29) u93 93),Z1614,Z1614⟩,⟨Z2404,(R Z6216 u104 104),Z2404,Z2404⟩,⟨Z3386,(R (R Z6876 u104 104) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7477 u116 116),(R u65 Z28 65)⟩,⟨Z859,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),Z859,Z859⟩,⟨Z1836,Z5692,Z1836,Z1836⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6422 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨Z289,Z3885,(R (R Z7725 u104 104) u116 116),Z289⟩,⟨(R Z1101 u30 30),(R (R Z5229 u29 29) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2054 u56 56),Z5841,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2954 121),(R Z6622 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4380 u29 29) u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1358,Z5449,Z1358,Z1358⟩,⟨Z2279,Z6068,Z2279,Z2279⟩,⟨(R Z3234 u64 64),(R Z6799 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4584,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1656,(R (R Z5561 u29 29) u93 93),Z1656,Z1656⟩,⟨Z2443,(R Z6254 u28 28),Z2443,Z2443⟩,⟨Z3445,(R Z6985 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R Z7532 u99 99),(R u1 Z45 1)⟩,⟨Z917,(R Z5138 u84 84),Z917,Z917⟩,⟨Z1897,Z5715,Z1897,Z1897⟩,⟨Z2732,Z6472,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z322 71),(R Z4160 u84 84),(R (R Z7753 u28 28) u99 99),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5256,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2140,Z5958,Z2140,Z2140⟩,⟨(R u57 Z3020 57),(R Z6668 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,⟨Z2316,Z6108,Z2316,Z2316⟩,⟨(R u126 Z3303 126),(R Z6832 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4671,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1723,Z1723⟩,⟨(R Z2477 u64 64),Z6300,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3512,(R Z7097 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R Z7594 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z5166 u84 84),Z971,Z971⟩,⟨Z1937,Z5746,Z1937,Z1937⟩,⟨Z2842,(R Z6536 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),Z4216,(R Z7792 u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5276,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,(R Z5992 u28 28),Z2186,Z2186⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6724 u99 99),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4474,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1574 u29 29),(R (R Z5513 u29 29) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2354 62),Z6174,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,(R Z6854 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z778,(R Z5058 u84 84),Z778,Z778⟩,⟨Z1755,Z5625,Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z6344 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7246 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R (R Z7378 u99 99) u104 104),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z5097 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨Z2616,Z6390,Z2616,Z2616⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R (R Z7668 u99 99) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),Z5212,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5785 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),Z6588,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4346,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5423 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2259,Z6036,Z2259,Z2259⟩,⟨(R u126 Z3199 126),(R Z6774 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4546,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1634,(R (R Z5537 u29 29) u93 93),Z1634,Z1634⟩,⟨(R Z2427 u43 43),(R Z6226 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3413,(R Z6910 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7493,(R u65 Z32 65)⟩,⟨(R u26 Z875 26),(R Z5119 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5697,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2669,Z6434,Z2669,Z2669⟩⟩,⟨⟨Z296,Z3947,(R (R Z7736 u28 28) u104 104),Z296⟩,⟨Z1105,(R (R Z5234 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),(R (R Z6634 u99 99) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z493,(R (R Z4391 u29 29) u93 93),Z493,Z493⟩,⟨(R Z1365 u28 28),Z5457,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,Z6078,Z2285,Z2285⟩,⟨Z3257,Z6807,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z700 78),Z4622,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u1 Z1663 1),(R (R Z5566 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6264,Z2454,Z2454⟩,⟨Z3469,(R Z6995 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R Z7562 u116 116),(R u65 Z65 65)⟩,⟨Z930,(R Z5143 u84 84),Z930,Z930⟩,⟨Z1919,(R Z5728 u117 117),Z1919,Z1919⟩,⟨Z2744,Z6484,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z327 71),(R Z4172 u84 84),(R (R Z7760 u28 28) u104 104),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5261,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z5966,Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R (R Z6682 u104 104) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4416 u29 29) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1427,Z5489,Z1427,Z1427⟩,⟨Z2323,Z6118,Z2323,Z2323⟩,⟨Z3317,(R (R Z6841 u28 28) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z733 71),Z4689,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,Z5591,Z1732,Z1732⟩,⟨Z2487,(R Z6310 u28 28),Z2487,Z2487⟩,⟨Z3522,(R (R Z7153 u99 99) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7599,Z141⟩,⟨Z977,(R Z5172 u84 84),Z977,Z977⟩,⟨Z1950,Z5761,Z1950,Z1950⟩,⟨(R u120 Z2856 120),(R Z6546 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4228,(R Z7803 u104 104),(R u7 Z343 7)⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨(R u107 Z2219 107),Z6000,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3118 u116 116),(R Z6743 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z591 76),Z4488,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1586,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1586,Z1586⟩,⟨(R u62 Z2365 62),Z6182,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,Z6859,Z3355,Z3355⟩⟩,⟨⟨(R (R Z784 u12 12) u14 14),(R Z5062 u84 84),(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨Z1760,Z5631,Z1760,Z1760⟩,⟨(R Z2556 u117 117),Z6354,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,Z7262,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R Z7413 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z5681,Z1828,Z1828⟩,⟨Z2630,Z6404,Z2630,Z2630⟩⟩,⟨⟨Z247,Z3876,(R Z7683 u116 116),Z247⟩,⟨Z1076,Z5220,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5822,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z6600,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4352,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2271 107),Z6046,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3205 126),(R Z6783 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z681 78),Z4560,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1640,(R (R Z5543 u29 29) u93 93),Z1640,Z1640⟩,⟨(R u107 Z2433 107),Z6236,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3422,(R Z6952 u99 99),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R Z7502 u28 28),(R u1 Z37 1)⟩,⟨Z887,(R Z5128 u84 84),Z887,Z887⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5703 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2676,Z6448,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4134 u29 29) u84 84) u93 93),(R Z7740 u28 28),(R u7 Z314 7)⟩,⟨Z1116,Z5242,Z1116,Z1116⟩,⟨(R u121 Z2117 121),Z5856,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z6644 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4396 u29 29) u93 93),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1375,Z5462,Z1375,Z1375⟩,⟨Z2295,Z6086,Z2295,Z2295⟩,⟨Z3261,(R Z6813 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z704 78),Z4647,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1692 65),(R (R Z5571 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6280,Z2459,Z2459⟩,⟨Z3475,(R (R Z7017 u99 99) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7581 u99 99),(R u65 Z69 65)⟩,⟨Z943,(R Z5149 u84 84),Z943,Z943⟩,⟨(R Z1923 u117 117),Z5733,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2781 62),Z6500,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4187 u84 84),(R (R Z7764 u28 28) u116 116),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5266,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u58 58),Z5974,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3048 121),(R Z6695 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4421,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1541 126),(R Z5495 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,Z6134,Z2339,Z2339⟩,⟨Z3322,(R Z6845 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),Z4702,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,Z5600,Z1741,Z1741⟩,⟨(R Z2504 u104 104),Z6318,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3531,(R Z7168 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z164,Z3833,(R Z7612 u99 99),Z164⟩,⟨Z986,(R Z5177 u84 84),Z986,Z986⟩,⟨(R (R Z1973 u104 104) u118 118),Z5768,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 Z2860 120),(R Z6554 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4248,(R (R Z7823 u99 99) u104 104),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R Z5299 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2228 107),(R Z6010 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3123 u116 116),Z6755,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u76 Z595 76),Z4506,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1598,(R (R Z5522 u29 29) u93 93),Z1598,Z1598⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6192,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3373,(R Z6865 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z791 76),(R Z5067 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1764,Z5636,Z1764,Z1764⟩,⟨Z2576,(R Z6363 u28 28),Z2576,Z2576⟩,⟨Z3610,(R (R Z7285 u104 104) u116 116),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7323,(R u1 Z5 1)⟩,⟨(R u78 Z799 78),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1791 u43 43),(R Z5648 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2586 u58 58),(R Z6374 u99 99),(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R u76 Z185 76),Z3859,(R (R Z7625 u104 104) u116 116),(R u76 Z185 76)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5774,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6566 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z387,(R (R Z4315 u29 29) u93 93),(R (R Z7832 u99 99) u116 116),Z387⟩,⟨(R u120 Z1217 120),Z5306,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6020,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6761,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z612,Z4516,Z612,Z612⟩,⟨Z1604,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1604,Z1604⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6204,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3382,Z6871,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7459 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5688,Z1833,Z1833⟩,⟨(R (R Z2660 u99 99) u116 116),Z6416,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R Z272 u14 14),Z3881,(R (R Z7713 u99 99) u104 104),(R Z272 u14 14)⟩,⟨Z1086,(R (R Z5225 u29 29) u93 93),Z1086,Z1086⟩,⟨Z2048,Z5837,Z2048,Z2048⟩,⟨(R u121 Z2951 121),Z6614,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4372 u29 29) u93 93),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5446,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2276 107),(R Z6062 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3231,Z6795,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z690 78),(R Z4574 u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1653,(R (R Z5550 u29 29) u93 93),Z1653,Z1653⟩,⟨(R u107 Z2439 107),Z6246,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3430,(R Z6966 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7520 u116 116),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R (R Z5134 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,Z5711,Z1893,Z1893⟩,⟨Z2722,Z6462,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z319 71),(R Z4148 u84 84),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),Z5251,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),Z5903,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6660,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z4403 u29 29) u93 93),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1388,Z5468,Z1388,Z1388⟩,⟨Z2308,Z6102,Z2308,Z2308⟩,⟨(R u126 Z3294 126),(R Z6822 u99 99),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4660 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1706 u99 99),(R (R (R Z5577 u29 29) u93 93) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2469,Z6294,Z2469,Z2469⟩,⟨Z3503,(R Z7051 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R Z7591 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R Z5155 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5741,Z1931,Z1931⟩,⟨Z2836,Z6524,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4200 u29 29) u93 93),(R (R Z7780 u99 99) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5272,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z5984,Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z6715,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4467,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1562,(R (R Z5509 u29 29) u93 93),Z1562,Z1562⟩,⟨Z2347,(R Z6162 u116 116),Z2347,Z2347⟩,⟨Z3333,Z6850,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),(R Z4719 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,Z5610,Z1751,Z1751⟩,⟨(R u57 Z2512 57),Z6334,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z7217 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z7353 u28 28),(R u1 Z13 1)⟩,⟨Z804,(R Z5094 u84 84),Z804,Z804⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨(R Z2611 u118 118),(R Z6382 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R Z7643 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5192 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5779 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4330,(R (R Z7848 u104 104) u116 116),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),(R (R Z5419 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2253,Z6028,Z2253,Z2253⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6770,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4530,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5534 u29 29) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2409,Z6218,Z2409,Z2409⟩,⟨Z3388,Z6878,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R (R Z7481 u104 104) u116 116),(R u65 Z29 65)⟩,⟨Z864,(R (R (R Z5113 u29 29) u84 84) u93 93),Z864,Z864⟩,⟨Z1837,Z5693,Z1837,Z1837⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6424 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u78 Z290 78),Z3886,(R Z7728 u116 116),(R u78 Z290 78)⟩,⟨(R Z1102 u30 30),(R (R Z5230 u29 29) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2055 u56 56),Z5842,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),Z6626,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R (R Z4383 u29 29) u93 93),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1359,Z5452,Z1359,Z1359⟩,⟨Z2280,Z6070,Z2280,Z2280⟩,⟨Z3246,(R Z6801 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z695 78),Z4585,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1657,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1657,Z1657⟩,⟨(R u107 Z2444 107),(R Z6256 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3446,(R Z6990 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R (R Z7547 u99 99) u104 104),(R u65 Z62 65)⟩,⟨Z919,(R Z5140 u84 84),Z919,Z919⟩,⟨Z1898,Z5716,Z1898,Z1898⟩,⟨Z2735,(R Z6476 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4162 u84 84),(R (R Z7754 u28 28) u104 104),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5257,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2141,Z5960,Z2141,Z2141⟩,⟨(R u57 Z3022 57),Z6672,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1392,Z5486,Z1392,Z1392⟩,⟨Z2318,Z6110,Z2318,Z2318⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6837 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4674,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R (R (R Z5583 u29 29) u93 93) u117 117),Z1724,Z1724⟩,⟨(R Z2480 u64 64),Z6302,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3517,(R Z7116 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R (R Z7595 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5167 u84 84),Z973,Z973⟩,⟨Z1942,(R Z5748 u117 117),Z1942,Z1942⟩,⟨Z2843,(R Z6538 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z340 7),Z4222,(R (R Z7798 u99 99) u104 104),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5285,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,Z5994,Z2187,Z2187⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6726 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4482,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1577 u29 29),(R (R Z5514 u29 29) u93 93),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u62 Z2356 62),Z6176,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,(R Z6856 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R (R Z5059 u29 29) u84 84) u93 93),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1757,Z5626,Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z6348,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7248 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R (R Z7381 u99 99) u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z819 1),(R (R Z5098 u84 84) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1825,(R Z5668 u117 117),Z1825,Z1825⟩,⟨Z2619,Z6392,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,(R (R Z7671 u99 99) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5215,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5788,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),Z6592,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5424 u29 29) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6040,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3200 126),Z6776,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4548,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1635,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1635,Z1635⟩,⟨(R u107 Z2428 107),(R Z6228 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3415,(R Z6915 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R Z7494 u99 99),(R u65 Z33 65)⟩,⟨Z877,(R Z5121 u84 84),Z877,Z877⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5698 u117 117),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2670,Z6440,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z304 7),(R Z4123 u84 84),(R Z7737 u28 28),(R u7 Z304 7)⟩,⟨Z1108,Z5237,Z1108,Z1108⟩,⟨(R Z2105 u43 43),(R Z5849 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2959 121),(R (R Z6636 u99 99) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4392 u29 29) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1369,Z5458,Z1369,Z1369⟩,⟨(R u76 Z2286 76),Z6080,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3258,(R Z6808 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z701 78),Z4624,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u1 Z1666 1),(R (R Z5567 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2455,(R Z6268 u99 99),Z2455,Z2455⟩,⟨Z3470,(R (R Z6996 u28 28) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7568 u28 28),(R u65 Z66 65)⟩,⟨Z938,(R (R Z5144 u84 84) u117 117),Z938,Z938⟩,⟨(R Z1920 u117 117),Z5730,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2745,(R Z6486 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4176 u84 84) u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5262,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u58 58),Z5968,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3045 121),(R (R Z6684 u104 104) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4418 u29 29) u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1430 76),Z5492,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2332,Z6122,Z2332,Z2332⟩,⟨Z3318,(R Z6842 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z736 71),Z4690,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,Z5593,Z1734,Z1734⟩,⟨(R Z2501 u104 104),(R Z6312 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3524,(R (R Z7156 u99 99) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3824,Z7602,Z160⟩,⟨Z980,(R Z5173 u84 84),Z980,Z980⟩,⟨Z1957,(R Z5764 u117 117),Z1957,Z1957⟩,⟨(R u120 Z2857 120),(R Z6548 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4230,(R Z7808 u104 104),(R u7 Z344 7)⟩,⟨Z1187,(R Z5294 u117 117),Z1187,Z1187⟩,⟨(R u107 Z2221 107),(R Z6002 u99 99),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3119 u116 116),(R Z6746 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z592 76),Z4490,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1588,(R (R Z5519 u29 29) u93 93),Z1588,Z1588⟩,⟨(R u126 Z2377 126),Z6184,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,(R Z6861 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z5063 u84 84),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1761,Z5632,Z1761,Z1761⟩,⟨Z2560,Z6356,Z2560,Z2560⟩,⟨Z3575,(R (R Z7273 u99 99) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R (R Z7446 u28 28) u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z5682,Z1829,Z1829⟩,⟨Z2632,Z6408,Z2632,Z2632⟩⟩,⟨⟨(R Z268 u14 14),Z3877,(R Z7688 u28 28),(R Z268 u14 14)⟩,⟨Z1077,Z5221,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5824 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z6602 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5429 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6048,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 Z3206 126),(R Z6786 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4562,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1642,(R (R Z5544 u29 29) u93 93),Z1642,Z1642⟩,⟨(R u107 Z2434 107),Z6238,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3424,(R Z6954 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3727,(R Z7510 u116 116),(R u1 Z38 1)⟩,⟨Z897,(R Z5130 u84 84),Z897,Z897⟩,⟨Z1871,(R Z5704 u117 117),Z1871,Z1871⟩,⟨Z2680,Z6452,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4135 u29 29) u84 84) u93 93),(R (R Z7741 u28 28) u99 99),(R u7 Z315 7)⟩,⟨Z1119,(R Z5243 u117 117),Z1119,Z1119⟩,⟨(R u121 Z2119 121),(R Z5858 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R (R Z6646 u99 99) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4397 u29 29) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1376,Z5463,Z1376,Z1376⟩,⟨Z2297,Z6090,Z2297,Z2297⟩,⟨Z3263,Z6814,Z3263,Z3263⟩⟩,⟨⟨Z705,Z4648,Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R Z5572 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6284,Z2461,Z2461⟩,⟨Z3489,(R (R Z7020 u99 99) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R Z7586 u116 116),(R u65 Z70 65)⟩,⟨Z958,(R Z5150 u84 84),Z958,Z958⟩,⟨Z1924,(R Z5734 u117 117),Z1924,Z1924⟩,⟨(R u62 Z2789 62),Z6502,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4188 u84 84),(R Z7765 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5267,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u58 58),Z5976,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3055 121),(R Z6704 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4422,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5497,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2342,Z6136,Z2342,Z2342⟩,⟨Z3323,(R (R Z6846 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z5602,Z1744,Z1744⟩,⟨(R Z2505 u104 104),(R Z6324 u99 99),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3534,Z7179,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3835,(R (R Z7613 u99 99) u104 104),(R Z165 u12 12)⟩,⟨Z989,(R Z5178 u84 84),Z989,Z989⟩,⟨(R (R Z1974 u104 104) u118 118),Z5769,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2877 u117 117),(R Z6555 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4249,(R (R (R Z7825 u99 99) u104 104) u116 116),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),Z5301,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2234 107),(R Z6012 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3124,(R Z6757 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z596 76),Z4508,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1600 u93 93),(R (R Z5524 u29 29) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2386 126),(R Z6194 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,(R Z6866 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R Z5068 u84 84),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1768,(R Z5639 u117 117),Z1768,Z1768⟩,⟨(R Z2581 u58 58),(R Z6364 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3611,(R Z7288 u116 116),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7325 u99 99),(R u1 Z6 1)⟩,⟨(R u78 Z800 78),(R Z5090 u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨Z2596,(R Z6376 u99 99),Z2596,Z2596⟩⟩,⟨⟨(R Z190 u84 84),Z3860,(R Z7628 u116 116),(R Z190 u84 84)⟩,⟨Z1027,(R Z5186 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1984 7),(R Z5775 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6568 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4316 u29 29) u93 93),(R (R Z7835 u104 104) u116 116),(R u1 Z389 1)⟩,⟨Z1222,(R Z5308 u117 117),Z1222,Z1222⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6022 u116 116),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4522,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1605 u93 93),(R (R Z5530 u29 29) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6208 u99 99),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3384,(R Z6872 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R (R Z7469 u99 99) u104 104),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5689 u117 117),Z1834,Z1834⟩,⟨(R Z2661 u116 116),Z6418,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z3882,(R (R Z7716 u99 99) u116 116),(R u78 Z287 78)⟩,⟨Z1088,(R (R Z5227 u29 29) u93 93),Z1088,Z1088⟩,⟨Z2052,Z5838,Z2052,Z2052⟩,⟨(R u121 Z2952 121),Z6616,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4374 u29 29) u93 93),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6064 u28 28),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3232 u64 64),(R Z6796 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4576 u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1654,(R (R Z5559 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u107 Z2440 107),Z6248,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3441,(R Z6972 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7522 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5136 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,Z5712,Z1894,Z1894⟩,⟨Z2723,Z6464,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z320 71),(R Z4150 u84 84),(R (R Z7750 u28 28) u99 99),(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),Z5253,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z4404 u29 29) u93 93),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1389,(R Z5469 u117 117),Z1389,Z1389⟩,⟨Z2310,Z6104,Z2310,Z2310⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6826,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5579 u29 29) u93 93),Z1712,Z1712⟩,⟨Z2472,Z6296,Z2472,Z2472⟩,⟨Z3505,(R Z7066 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R (R Z7592 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z5156 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1933,Z5742,Z1933,Z1933⟩,⟨Z2837,Z6532,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),Z4206,(R Z7785 u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5273 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,Z5988,Z2183,Z2183⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4470,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1563,(R (R Z5510 u29 29) u93 93),Z1563,Z1563⟩,⟨Z2348,(R Z6164 u116 116),Z2348,Z2348⟩,⟨Z3337,(R Z6851 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z754,(R Z4720 u117 117),Z754,Z754⟩,⟨Z1752,Z5611,Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z6340,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R Z7231 u99 99),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R (R Z7360 u28 28) u116 116),(R u1 Z14 1)⟩,⟨Z811,(R Z5095 u84 84),Z811,Z811⟩,⟨Z1822,Z5662,Z1822,Z1822⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6384 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R Z7648 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1047 u29 29),(R (R Z5208 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6584 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4338,(R Z7849 u116 116),(R u1 Z404 1)⟩,⟨(R Z1229 u84 84),(R (R Z5420 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,Z6030,Z2254,Z2254⟩,⟨(R u126 Z3195 126),(R Z6772 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4534,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5535 u29 29) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6220,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3390,(R Z6879 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,Z7490,(R u65 Z30 65)⟩,⟨(R u26 Z869 26),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1838,(R Z5694 u117 117),Z1838,Z1838⟩,⟨(R Z2665 u99 99),Z6428,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z3918 u29 29) u93 93),(R (R Z7734 u28 28) u99 99),(R u78 Z291 78)⟩,⟨Z1103,(R (R (R Z5231 u29 29) u93 93) u117 117),Z1103,Z1103⟩,⟨(R Z2056 u56 56),(R Z5843 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2956 121),Z6628,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R (R Z4384 u29 29) u93 93),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R Z1363 u28 28),Z5454,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2281 76),(R Z6074 u99 99),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3255,(R Z6804 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z696 78),Z4586,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1658,(R (R Z5564 u29 29) u93 93),Z1658,Z1658⟩,⟨(R u107 Z2446 107),Z6258,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3447,(R Z6992 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R (R Z7550 u99 99) u116 116),(R u65 Z63 65)⟩,⟨Z922,(R Z5141 u84 84),Z922,Z922⟩,⟨Z1899,Z5725,Z1899,Z1899⟩,⟨Z2738,Z6478,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z325 71),(R Z4166 u84 84),(R Z7755 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5258,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z5962,Z2145,Z2145⟩,⟨(R u57 Z3029 57),(R Z6674 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4414 u29 29) u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1393,Z5487,Z1393,Z1393⟩,⟨Z2319,Z6114,Z2319,Z2319⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6839 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4686,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R (R Z5586 u29 29) u93 93),Z1726,Z1726⟩,⟨Z2481,Z6304,Z2481,Z2481⟩,⟨Z3519,(R Z7126 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R Z7596 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,(R (R Z5168 u84 84) u117 117),Z974,Z974⟩,⟨Z1945,(R Z5749 u117 117),Z1945,Z1945⟩,⟨(R Z2848 u56 56),(R (R Z6542 u28 28) u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4224,(R Z7799 u99 99),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5288 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,Z5996,Z2188,Z2188⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6729 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4484,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1578,(R (R Z5515 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u62 Z2360 62),Z6178,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,Z6857,Z3352,Z3352⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5060 u84 84),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1758,(R Z5628 u117 117),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6350,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R (R Z7250 u28 28) u99 99),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7393 u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5100 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z5670,Z1826,Z1826⟩,⟨Z2620,(R Z6394 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,(R Z7676 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5216,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5819 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),(R Z6594 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4348,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5425 u29 29) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2269 107),Z6042,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3202 126),(R Z6777 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4551,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1637,(R (R Z5540 u29 29) u93 93),Z1637,Z1637⟩,⟨Z2430,Z6232,Z2430,Z2430⟩,⟨Z3417,Z6919,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7496 u104 104),(R u65 Z34 65)⟩,⟨(R u26 Z879 26),(R Z5126 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5700,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2674,(R Z6442 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z305 7),(R Z4124 u84 84),(R Z7738 u28 28),(R u7 Z305 7)⟩,⟨Z1113,Z5239,Z1113,Z1113⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5852,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2960 121),(R Z6638 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4393 u29 29) u93 93),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1372,Z5459,Z1372,Z1372⟩,⟨(R u76 Z2287 76),(R Z6082 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3259,(R Z6811 u99 99),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z702 78),Z4642,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u1 Z1668 1),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2456,Z6272,Z2456,Z2456⟩,⟨Z3471,(R Z6997 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7572,(R u65 Z67 65)⟩,⟨Z940,(R Z5146 u84 84),Z940,Z940⟩,⟨(R Z1921 u117 117),Z5731,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2777 62),(R Z6488 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4182 u84 84),(R (R Z7762 u28 28) u104 104),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5263,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u58 58),Z5970,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3046 121),(R Z6688 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4419 u29 29) u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1439 76),Z5493,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,Z6124,Z2334,Z2334⟩,⟨Z3319,(R (R Z6843 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),Z4691,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1738,Z5596,Z1738,Z1738⟩,⟨(R Z2502 u104 104),Z6314,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3525,(R Z7161 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3825,(R Z7603 u116 116),(R Z162 u12 12)⟩,⟨Z982,(R (R Z5174 u84 84) u117 117),Z982,Z982⟩,⟨Z1968,Z5766,Z1968,Z1968⟩,⟨(R u120 Z2858 120),(R (R Z6550 u28 28) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4236,(R (R Z7821 u99 99) u116 116),(R u71 Z361 71)⟩,⟨Z1193,Z5296,Z1193,Z1193⟩,⟨(R u107 Z2222 107),(R Z6004 u99 99),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3120,Z6752,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z593 76),Z4494,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1589,(R (R Z5520 u29 29) u93 93),Z1589,Z1589⟩,⟨(R u126 Z2380 126),Z6186,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,(R Z6863 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z787 78),(R Z5065 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1762,Z5633,Z1762,Z1762⟩,⟨Z2572,Z6360,Z2572,Z2572⟩,⟨Z3579,(R (R Z7276 u99 99) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R (R Z7448 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,(R Z5683 u117 117),Z1830,Z1830⟩,⟨Z2635,(R Z6410 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R Z269 u14 14),Z3878,(R Z7693 u28 28),(R Z269 u14 14)⟩,⟨Z1079,(R (R Z5222 u29 29) u93 93),Z1079,Z1079⟩,⟨(R (R Z2024 u99 99) u104 104),Z5827,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6604 u99 99),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5430 u29 29) u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2273 107),Z6050,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3209 126),(R Z6788 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4564,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1643,(R (R Z5545 u29 29) u93 93),Z1643,Z1643⟩,⟨Z2435,Z6240,Z2435,Z2435⟩,⟨Z3425,(R Z6957 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R Z7512 u28 28),(R u1 Z39 1)⟩,⟨Z909,(R Z5131 u84 84),Z909,Z909⟩,⟨Z1879,Z5707,Z1879,Z1879⟩,⟨Z2681,(R Z6454 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z7742 u28 28),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),Z5246,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5859 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2964 121),(R (R Z6648 u99 99) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4399 u29 29) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1379,Z5465,Z1379,Z1379⟩,⟨Z2299,Z6092,Z2299,Z2299⟩,⟨(R u126 Z3291 126),(R Z6816 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4650,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R Z6286 u116 116),Z2463,Z2463⟩,⟨Z3498,(R Z7025 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R Z7588 u28 28),(R u65 Z71 65)⟩,⟨Z961,(R Z5151 u84 84),Z961,Z961⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨(R u62 Z2790 62),(R Z6508 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4196,(R (R Z7766 u28 28) u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z5269,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6708,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4430,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5498,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2344,(R Z6144 u99 99),Z2344,Z2344⟩,⟨Z3325,(R Z6847 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z746 71),Z4706,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z5604 u117 117),Z1746,Z1746⟩,⟨(R Z2506 u104 104),Z6328,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3545,(R Z7181 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3841,(R Z7614 u99 99),(R Z166 u12 12)⟩,⟨(R Z991 u28 28),(R Z5181 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z1975 u118 118),(R Z5770 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2913 120),(R Z6558 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4251,(R Z7827 u99 99),(R u71 Z366 71)⟩,⟨(R Z1207 u56 56),Z5302,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6014,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6758,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z597 76),Z4510,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1601 u93 93),(R (R Z5525 u29 29) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2388 126),(R Z6196 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R (R Z6867 u99 99) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R (R Z5069 u84 84) u117 117),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R Z1787 u43 43),Z5642,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2582 u58 58),Z6366,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3613,(R Z7290 u116 116),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35688 ok35688)
