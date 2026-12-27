import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s19504 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85765396955164) (lf 155653) (lf 155653)) (node (lf 11879669925) (lf 9150593972437638709312) (lf 11879669925) (lf 11879669925)) (node (lf 119311441649815) (lf 891809488611885104) (lf 119311441649815) (lf 119311441649815)) (lf 3211553)) (node (node (lf 13758603405) (lf 112155286732840) (lf 13758603405) (lf 13758603405)) (node (lf 100617327796375) (lf 2007224) (lf 100617327796375) (lf 100617327796375)) (lf 15101321423) (lf 3506539)) (node (node (lf 84023517546408279848181766) (lf 112155286782004) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125907840311491) (lf 118753162035208) (lf 125907840311491) (lf 125907840311491)) (lf 1630361895557480490) (lf 105557411659783)) (node (node (lf 53328528777241) (lf 1026920777309962294) (lf 53328528777241) (lf 53328528777241)) (node (lf 6376005711) (lf 118757322850326) (lf 6376005711) (lf 6376005711)) (lf 16712130791) (lf 3892740120))) (node (node (node (lf 1597579) (lf 1026906483658752028) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 8855473095452583051340) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 13154844740) (lf 8120901719) (lf 8120901719)) (lf 3473717)) (node (node (lf 1695919) (lf 112155286781992) (lf 1695919) (lf 1695919)) (node (lf 532509) (lf 999880487445102600) (lf 532509) (lf 532509)) (lf 123709958095064) (lf 3187075)) (node (node (lf 48929945329673) (lf 105560230330420) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393151171) (lf 9395896332) (lf 118211393151171) (lf 118211393151171)) (lf 131957436235982) (lf 1008906381149601846)) (node (node (lf 1008911880453079196) (lf 100064014712886) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 62128917192781) (lf 101165807829024) (lf 62128917192781) (lf 62128917192781)) (lf 2007277) (lf 100064014286872))) (node (node (node (lf 11074183301) (lf 85769020981276) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446953) (lf 116556689129556) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930389) (lf 891817185193279550) (lf 136904298930389) (lf 136904298930389)) (lf 3490121)) (node (node (lf 1543675923) (lf 1008918473160097832) (lf 1543675923) (lf 1543675923)) (node (lf 105015575691422) (lf 87966299193352) (lf 105015575691422) (lf 105015575691422)) (lf 195719848542276) (lf 100064618266648)) (node (node (lf 10477894764999764770828) (lf 1080980466318344244) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5973352457) (lf 972878684514615316) (lf 5973352457) (lf 5973352457)) (lf 974947) (lf 1008922873824018516)) (node (node (lf 1351717) (lf 1080976068271767610) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 91270471270436) (lf 14430134419) (lf 14430134419)) (lf 3227913) (lf 954875276826345496))) (node (node (node (lf 221195) (lf 954848890023739420) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 1117019159881777254) (lf 1499191) (lf 1499191)) (node (lf 1810637) (lf 130855172161606) (lf 1810637) (lf 1810637)) (lf 3342687)) (node (node (lf 46732801187861) (lf 126450951569448) (lf 46732801187861) (lf 46732801187861)) (node (lf 6644359235) (lf 108863999754248) (lf 6644359235) (lf 6644359235)) (lf 13208400238163494748198) (lf 85765396856843)) (node (node (lf 4228112411) (lf 1080989262411497524) (lf 4228112411) (lf 4228112411)) (node (lf 44535388872717) (lf 91269531746326) (lf 44535388872717) (lf 44535388872717)) (lf 1728691) (lf 918820090991050776)) (node (node (lf 819750800901554310) (lf 1080989262411497530) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9003002018649834406036) (lf 999900283486847014) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227925) (lf 1080981565829988376)))) (node (node (node (node (lf 548899) (lf 954848888546983964) (lf 548899) (lf 548899)) (node (lf 15906250893) (lf 1026926276613275712) (lf 15906250893) (lf 15906250893)) (node (lf 9076798002144061571222) (lf 882809992917844030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559)) (node (node (lf 1187975) (lf 125351036878888) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 16443293766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1008928926440472734) (lf 3441009)) (node (node (lf 819742003734659206) (lf 125351036928052) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907840311429) (lf 14496235528) (lf 125907840311429) (lf 125907840311429)) (lf 15906676941) (lf 125351036878859)) (node (node (lf 87045020344130017658339344) (lf 7527136373262611120182) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6375989319) (lf 12349292570) (lf 6375989319) (lf 6375989319)) (lf 16577781943) (lf 117653515960344))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548339228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 9150666036628746534988) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 999907981276201030) (lf 66526963769429) (lf 66526963769429)) (lf 3178813)) (node (node (lf 2214731789) (lf 126450682773544) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244535) (lf 882787994900283400) (lf 35738356244535) (lf 35738356244535)) (lf 1859683) (lf 3383707)) (node (node (lf 1269787) (lf 954875276826345524) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 675621313334919188) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1080995317645164718) (lf 7114014731)) (node (node (lf 2617548835) (lf 963875879145439290) (lf 2617548835) (lf 2617548835)) (node (lf 62128917192721) (lf 104464342564896) (lf 62128917192721) (lf 62128917192721)) (lf 69826438225983) (lf 117653516009496))) (node (node (node (lf 73735) (lf 7527136358968959959068) (lf 73735) (lf 73735)) (node (lf 16174686383) (lf 1026943868799320160) (lf 16174686383) (lf 16174686383)) (node (lf 136354476007638) (lf 7969885260326791331908) (lf 136354476007638) (lf 136354476007638)) (lf 3490125)) (node (node (lf 10403094675) (lf 1117004865827602472) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047604256) (lf 972867685371379720) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 195719848296484) (lf 105557411430407)) (node (node (lf 88521223348365) (lf 1026938369496236084) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477229061658411016) (lf 891794095449096212) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 811059) (lf 1117015861950873696)) (node (node (lf 10773132748219717271556) (lf 116555346772026) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1531272257522516036) (lf 855785095276511268) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195149) (lf 112158642372632))) (node (node (node (lf 1269899) (lf 1008892085552283676) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 16443179016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 14496235600) (lf 15101304989) (lf 15101304989)) (lf 3490145)) (node (node (lf 117108525670547) (lf 131949851967528) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 1507336) (lf 14161584323) (lf 14161584323)) (lf 135805189808295) (lf 9328558120)) (node (node (lf 10805829787) (lf 1080990361923141684) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920055308) (lf 101165136740374) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2007253) (lf 1035913683047514136)) (node (node (lf 8486322024707295297670) (lf 131948912394298) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 891803991053746214) (lf 1761367) (lf 1761367)) (lf 3227927) (lf 1080987063388209176)))) (node (node (node (node (lf 1204357) (lf 1080949679992406044) (lf 1204357) (lf 1204357)) (node (lf 129754184630412) (lf 9150539935839179931724) (lf 129754184630412) (lf 129754184630412)) (node (lf 1777753) (lf 999903583229689918) (lf 1777753) (lf 1777753)) (lf 3457321)) (node (node (lf 1302667) (lf 136347495333928) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 16443621486) (lf 136352328261814) (lf 136352328261814)) (lf 53332689952801) (lf 3359091)) (node (node (lf 7896026205551422750854) (lf 136347495383092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1026932878448541828) (lf 828750301761896460) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129856929895) (lf 9329000500)) (node (node (lf 123705863954589) (lf 8265060179407863906358) (lf 123705863954589) (lf 123705863954589)) (node (lf 14966972619) (lf 118757591285786) (lf 14966972619) (lf 14966972619)) (lf 25233924214) (lf 7113965592))) (node (node (node (lf 1409392645) (lf 8412535038512355262492) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 9150593983432754987092) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865689) (lf 122058139484240) (lf 66526426865689) (lf 66526426865689)) (lf 3506497)) (node (node (lf 3288473609) (lf 8456192040) (lf 3288473609) (lf 3288473609)) (node (lf 69823216672815) (lf 999881586956746760) (lf 69823216672815) (lf 69823216672815)) (lf 7181459491) (lf 3506559)) (node (node (lf 10537361555) (lf 1080976068271767604) (lf 10537361555) (lf 10537361555)) (node (lf 5436399685) (lf 87970862596116) (lf 5436399685) (lf 5436399685)) (lf 202317723713616) (lf 8456192011)) (node (node (lf 11476967587) (lf 105560230330426) (lf 11476967587) (lf 11476967587)) (node (lf 5704933395) (lf 891800692518862880) (lf 5704933395) (lf 5704933395)) (lf 3195139) (lf 131948912001048))) (node (node (node (lf 1237127) (lf 864776897476165660) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 8855473108646722584676) (lf 1466419) (lf 1466419)) (node (lf 14966939803) (lf 122058944790596) (lf 14966939803) (lf 14966939803)) (lf 3490133)) (node (node (lf 12013723795) (lf 1026938369496236072) (lf 12013723795) (lf 12013723795)) (node (lf 106115288670369) (lf 999890383049900040) (lf 106115288670369) (lf 106115288670369)) (lf 1099008066820260004) (lf 117656804573208)) (node (node (lf 990879889489084564) (lf 117656200593460) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175328513094792527882) (lf 9932767252) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2007267) (lf 131950455947370)) (node (node (lf 1368103) (lf 117654858416186) (lf 1368103) (lf 1368103)) (node (lf 1531272257522401300) (lf 107763145932836) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162383) (lf 1035944469373550616))) (node (node (node (lf 9887580933094851559428) (lf 8855473069064303984668) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 16442900502) (lf 101717107957927) (lf 101717107957927)) (lf 1826911) (lf 3424613)) (node (node (lf 116558702747794) (lf 954863182198259764) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235342531) (lf 107757508788232) (lf 15235342531) (lf 15235342531)) (lf 1108012517094375590) (lf 105557411561483)) (node (node (lf 10671579287) (lf 136347495776308) (lf 10671579287) (lf 10671579287)) (node (lf 130305886822541) (lf 7305793441184017317910) (lf 130305886822541) (lf 130305886822541)) (lf 8121147479) (lf 85770362912792)) (node (node (lf 26940786647049) (lf 136347898544186) (lf 26940786647049) (lf 26940786647049)) (node (lf 65426780905495) (lf 8191327237512327004198) (lf 65426780905495) (lf 65426780905495)) (lf 3408153) (lf 126450951569432)))) (node (node (node (node (lf 1335431) (lf 918820090991247388) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 9150593979034708475980) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 909834889216999492) (lf 48934106603545) (lf 48934106603545)) (lf 3309867)) (node (node (lf 1433735) (lf 1008906378532012072) (lf 1433735) (lf 1433735)) (node (lf 532539) (lf 855765297221763080) (lf 532539) (lf 532539)) (lf 1585320401054597152) (lf 3424633)) (node (node (lf 18143619768329) (lf 963875879145439284) (lf 18143619768329) (lf 18143619768329)) (node (lf 5839052867) (lf 882806691430170636) (lf 5839052867) (lf 5839052867)) (lf 69826572574799) (lf 136348770959412)) (node (node (lf 123708011454621) (lf 8486511180285328752694) (lf 123708011454621) (lf 123708011454621)) (node (lf 6510223439) (lf 6494001599448057430048) (lf 6510223439) (lf 6510223439)) (lf 136905708437720) (lf 100059450884120))) (node (node (node (lf 4630683653) (lf 954848888547131420) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 1035944469642133588) (lf 12819226791) (lf 12819226791)) (node (lf 8120901657) (lf 14899675230) (lf 8120901657) (lf 8120901657)) (lf 3293511)) (node (node (lf 5436219409) (lf 1026926274868150312) (lf 5436219409) (lf 5436219409)) (node (lf 105565935550638) (lf 747685501624123400) (lf 105565935550638) (lf 105565935550638)) (lf 15504007363) (lf 85770966892568)) (node (node (lf 15944730714125) (lf 1008922871206674484) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973270537) (lf 855785094202769428) (lf 5973270537) (lf 5973270537)) (lf 132507124990128) (lf 1026932871938015243)) (node (node (lf 12013854883) (lf 954875276826345530) (lf 12013854883) (lf 12013854883)) (node (lf 14295916739) (lf 118757993938976) (lf 14295916739) (lf 14295916739)) (lf 3514795) (lf 105560230330392))) (node (node (node (lf 2751668233) (lf 8855355975473992138780) (lf 2751668233) (lf 2751668233)) (node (lf 100067571941522) (lf 1080989263351119972) (lf 100067571941522) (lf 100067571941522)) (node (lf 120960373571738) (lf 13288210502) (lf 120960373571738) (lf 120960373571738)) (lf 3473751)) (node (node (lf 1220629) (lf 125351439925288) (lf 1220629) (lf 1220629)) (node (lf 106115624206496) (lf 972874282441244680) (lf 106115624206496) (lf 106115624206496)) (lf 1892455) (lf 126452897726488)) (node (node (lf 2214846491) (lf 1080987063388209204) (lf 2214846491) (lf 2214846491)) (node (lf 1679437) (lf 828750302432985110) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 85765396856856)) (node (node (lf 88859811120685952419553286) (lf 123152416636986) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510599237829) (lf 828759099599880230) (lf 121510599237829) (lf 121510599237829)) (lf 3293455) (lf 116556688949272))) (node (node (node (lf 10537279629) (lf 9150666010240467468316) (lf 10537279629) (lf 10537279629)) (node (lf 135802505339063) (lf 16443031590) (lf 135802505339063) (lf 135802505339063)) (lf 69825498701855) (lf 3457383)) (node (node (lf 30238650343447) (lf 1080963973643681844) (lf 30238650343447) (lf 30238650343447)) (node (lf 6778626117) (lf 972886377069330440) (lf 6778626117) (lf 6778626117)) (lf 61030076604459) (lf 117656804573224)) (node (node (lf 14966579351) (lf 136347898544180) (lf 14966579351) (lf 14966579351)) (node (lf 1062970472097464460) (lf 7969885235038023893014) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8523800631) (lf 116553870016536)) (node (node (lf 10994520702000933650442) (lf 8855355995265201438784) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311441748119) (lf 11409162282) (lf 119311441748119) (lf 119311441748119)) (lf 3277083) (lf 136347495776280))))) (node (node (node (node (node (lf 286725) (lf 819740897712603164) (lf 286725) (lf 286725)) (node (lf 11879669901) (lf 1008911878103760960) (lf 11879669901) (lf 11879669901)) (node (lf 122609976533143) (lf 108863462883376) (lf 122609976533143) (lf 122609976533143)) (lf 3244321)) (node (node (lf 7526974222789667537028) (lf 116553870114856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 1103490773510832196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321375) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 116553870164020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182403) (lf 122052099571720) (lf 125908377182403) (lf 125908377182403)) (lf 16175177957) (lf 105557411659787)) (node (node (lf 53330676293661) (lf 1035927976698921014) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449747535) (lf 122055857782806) (lf 7449747535) (lf 7449747535)) (lf 16712130775) (lf 105557411659800))) (node (node (node (lf 1335443) (lf 1035913683047710748) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1035940072937799756) (lf 7449468971) (lf 7449468971)) (node (lf 5973401625) (lf 1071964475802632260) (lf 5973401625) (lf 5973401625)) (lf 3506485)) (node (node (lf 7600842271574581133446) (lf 116553870164008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 434205) (lf 9932275720) (lf 434205) (lf 434205)) (lf 1013431976714764448) (lf 3219847)) (node (node (lf 48930482233353) (lf 1080969471201902644) (lf 48930482233353) (lf 48930482233353)) (node (lf 127008023044291) (lf 118756651761676) (lf 127008023044291) (lf 127008023044291)) (lf 131957436235950) (lf 1035927978913873974)) (node (node (lf 8265006124671624773776) (lf 1116992771602710582) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7584096337) (lf 972878685319921696) (lf 7584096337) (lf 7584096337)) (lf 2007261) (lf 105557411708952))) (node (node (node (lf 13221666949) (lf 1080949679992553500) (lf 13221666949) (lf 13221666949)) (node (lf 62125695639569) (lf 1080980467258097748) (lf 62125695639569) (lf 62125695639569)) (node (lf 1117015867454570708) (lf 108864402407486) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195211)) (node (node (lf 1812111379) (lf 1026932871938015272) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 999887084514967560) (lf 1581121) (lf 1581121)) (lf 195719848542244) (lf 3892510727)) (node (node (lf 88521223397525) (lf 1117009263874179124) (lf 88521223397525) (lf 88521223397525)) (node (lf 1477229061658427460) (lf 12349243412) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 974931) (lf 1008923973335646294)) (node (node (lf 29139809902627) (lf 1117004865827602490) (lf 29139809902627) (lf 29139809902627)) (node (lf 1728707) (lf 828759099465662500) (lf 1728707) (lf 1728707)) (lf 3260681) (lf 1008918473160097816))) (node (node (node (lf 352267) (lf 8855392004271011168284) (lf 352267) (lf 352267)) (node (lf 30239992635415) (lf 1117024657037197418) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810589) (lf 13556645962) (lf 1810589) (lf 1810589)) (lf 3375457)) (node (node (lf 46732801122309) (lf 1080990361923141672) (lf 46732801122309) (lf 46732801122309)) (node (lf 6644392003) (lf 12348686344) (lf 6644392003) (lf 6644392003)) (lf 131407143526567) (lf 85765799510027)) (node (node (lf 4228112407) (lf 1117018059967332404) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104516) (lf 855785094336987158) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1108019663920054450) (lf 954848888546885656)) (node (node (lf 1035923583015338118) (lf 1117018059967332410) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9002984002601856041108) (lf 12349390886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277077) (lf 1117010363385823256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880736284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906152589) (lf 1080969471202246720) (lf 15906152589) (lf 15906152589)) (node (lf 9076770979996205891734) (lf 891817192172601406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943)) (node (node (lf 1302673) (lf 126450682724392) (lf 1302673) (lf 1302673)) (node (lf 136902151184567) (lf 16443326538) (lf 136902151184567) (lf 136902151184567)) (lf 1843297) (lf 3457393)) (node (node (lf 963857191810515078) (lf 126450682773556) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377182341) (lf 14898937864) (lf 125908377182341) (lf 125908377182341)) (lf 1941733) (lf 126452897726516)) (node (node (lf 87046200935750735069642768) (lf 7822284278442500816950) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7449731143) (lf 7305793443383040573466) (lf 7449731143) (lf 7449731143)) (lf 16577650871) (lf 123151745187864))) (node (node (node (lf 872488965) (lf 85770363109404) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1080976069211586636) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332377) (lf 13289062470) (lf 53332287332377) (lf 53332287332377)) (lf 3309885)) (node (node (lf 3288473613) (lf 7114014760) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 891795194289242120) (lf 69823350956091) (lf 69823350956091)) (lf 6913040483) (lf 3408255)) (node (node (lf 85231410240267290920763402) (lf 1008918473160097844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1035945575395639430) (lf 82473304375316) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131407076245678) (lf 9329000506)) (node (node (lf 2885984291) (lf 1008911876090232890) (lf 2885984291) (lf 2885984291)) (node (lf 1728595) (lf 7305793446681575456800) (lf 1728595) (lf 1728595)) (lf 1720444884563640414) (lf 123151745237016))) (node (node (node (lf 188423) (lf 7822284264148849655836) (lf 188423) (lf 188423)) (node (lf 12953460881) (lf 8855473106447699329120) (lf 12953460881) (lf 12953460881)) (node (lf 136354476007636) (lf 108864805060676) (lf 136354476007636) (lf 136354476007636)) (lf 3375445)) (node (node (lf 12013707411) (lf 1026937269984591912) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389105) (lf 11006148616) (lf 106115691389105) (lf 106115691389105)) (lf 125909316706469) (lf 105562176487448)) (node (node (lf 121506840682645) (lf 117654858416180) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 7969885233938512265236) (lf 1663051) (lf 1663051)) (lf 679987) (lf 1080989263955099748)) (node (node (lf 15369281699) (lf 1080980466318344250) (lf 15369281699) (lf 15369281699)) (node (lf 1531272257522515988) (lf 891813892295540772) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244301) (lf 963886874261880856))) (node (node (node (lf 1400971) (lf 8855446047466539712540) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 2007048) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 15972810832) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 117108525670533) (lf 100059450884148) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235326147) (lf 104458973855752) (lf 15235326147) (lf 15235326147)) (lf 1108016365720846534) (lf 100064618266664)) (node (node (lf 10805829783) (lf 1117019159478976564) (lf 10805829783) (lf 10805829783)) (node (lf 121509793849541) (lf 972878684648833046) (lf 121509793849541) (lf 121509793849541)) (lf 2023543) (lf 85769020735512)) (node (node (lf 26940786663461) (lf 136347495776314) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232775720983) (lf 108862791794726) (lf 52232775720983) (lf 52232775720983)) (lf 3277079) (lf 1117015860944044056)))) (node (node (node (node (lf 1335429) (lf 819740897712701468) (lf 1335429) (lf 1335429)) (node (lf 129753781928076) (lf 954875279644983372) (lf 129753781928076) (lf 129753781928076)) (node (lf 53332287348821) (lf 12752191550) (lf 53332287348821) (lf 53332287348821)) (lf 3195179)) (node (node (lf 1433739) (lf 8456142888) (lf 1433739) (lf 1433739)) (node (lf 16644571321) (lf 101164465094664) (lf 16644571321) (lf 16644571321)) (lf 53332287299617) (lf 3252619)) (node (node (lf 18143619768341) (lf 8456192052) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026937276495052932) (lf 90169349013516) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826572574827) (lf 131950724382772)) (node (node (lf 123708011454623) (lf 8855355989767643299894) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966972615) (lf 6125057710773940551712) (lf 14966972615) (lf 14966972615)) (lf 206716307161176) (lf 131948911951896))) (node (node (node (lf 2483134469) (lf 819740901202378780) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 8855464092651374805076) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 1507408) (lf 8120967257) (lf 8120967257)) (lf 3547567)) (node (node (lf 5435957257) (lf 918839882200645672) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672799) (lf 10066509832) (lf 69823216672799) (lf 69823216672799)) (lf 15504023779) (lf 9059893259)) (node (node (lf 711654513434574986) (lf 1117004865827602484) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294601) (lf 90169885884436) (lf 4765294601) (lf 4765294601)) (lf 202317723713584) (lf 963875882433953856)) (node (node (lf 12013838499) (lf 1080969471201902650) (lf 12013838499) (lf 12013838499)) (node (lf 5839151123) (lf 7969885240535582031904) (lf 5839151123) (lf 5839151123)) (lf 3260675) (lf 136347495383064))) (node (node (node (lf 1368199) (lf 9150449837458353291292) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 1035953267077333092) (lf 3691421747) (lf 3691421747)) (node (lf 122060556353738) (lf 130855037943876) (lf 122060556353738) (lf 122060556353738)) (lf 3539285)) (node (node (lf 14161207443) (lf 1035945568885194792) (lf 14161207443) (lf 14161207443)) (node (lf 869299194036617376) (lf 11140382728) (lf 869299194036617376) (lf 869299194036617376)) (lf 1099004218327990436) (lf 123154362794008)) (node (node (lf 990879889489084556) (lf 1026943867054456884) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13893214411) (lf 118757188632596) (lf 13893214411) (lf 13893214411)) (lf 2007251) (lf 131948912394251)) (node (node (lf 56628540153895) (lf 1117010363385823290) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307530437) (lf 11006509092) (lf 119311307530437) (lf 119311307530437)) (lf 3211535) (lf 116555346771992))) (node (node (node (lf 81000833945388945089052676) (lf 1035913684658733084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107957911) (lf 134702523744288) (lf 101717107957911) (lf 101717107957911)) (lf 53332690001999) (lf 3457381)) (node (node (lf 116558232961156) (lf 1008906378532012084) (lf 116558232961156) (lf 116558232961156)) (node (lf 8338874188302428700867) (lf 999906875724562440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108016365720617126) (lf 112155286634503)) (node (node (lf 12819095707) (lf 8456585268) (lf 12819095707) (lf 12819095707)) (node (lf 1062970472097464516) (lf 882787995705966614) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8121147447) (lf 3489988632)) (node (node (lf 1333088032240467976) (lf 8265060184905422045248) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 103367511432038939215151174) (lf 118758396592166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424537) (lf 1080990361923141656)))) (node (node (node (node (lf 1597575) (lf 954848888547082268) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 9150611993433217990732) (lf 4228259887) (lf 4228259887)) (node (lf 6510288983) (lf 107764488208452) (lf 6510288983) (lf 6510288983)) (lf 3178801)) (node (node (lf 1695879) (lf 1035927976698888232) (lf 1695879) (lf 1695879)) (node (lf 483381) (lf 891794094777597960) (lf 483381) (lf 483381)) (lf 123710025212121) (lf 3449251)) (node (node (lf 48930482233367) (lf 1008911876090232884) (lf 48930482233367) (lf 48930482233367)) (node (lf 6912860231) (lf 909828289194442764) (lf 6912860231) (lf 6912860231)) (lf 69826572574767) (lf 8456142859)) (node (node (lf 123708011454609) (lf 8855446061760190873654) (lf 123708011454609) (lf 123708011454609)) (node (lf 7583965263) (lf 91270202834976) (lf 7583965263) (lf 7583965263)) (lf 136905708437688) (lf 864791188308672536))) (node (node (node (lf 10000375941) (lf 963856087936090140) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 8855473099850629562452) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509781) (lf 15973417070) (lf 123709622509781) (lf 123709622509781)) (lf 3408201)) (node (node (lf 10805715085) (lf 105560230330408) (lf 10805715085) (lf 10805715085)) (node (lf 105565935550622) (lf 792721498568917000) (lf 105565935550622) (lf 105565935550622)) (lf 15504007331) (lf 9060024344)) (node (node (lf 18143888187405) (lf 1026937269984591924) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973352517) (lf 882806691967041556) (lf 5973352517) (lf 5973352517)) (lf 132507124990128) (lf 1035940073541779532)) (node (node (lf 15235080355) (lf 1008918473160097850) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 122056528871456) (lf 14295916691) (lf 14295916691)) (lf 3383707) (lf 1080969471201902616))) (node (node (node (lf 79790579942186610048679940) (lf 9150503880653881835548) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3557187621) (lf 1117019159479009382) (lf 3557187621) (lf 3557187621)) (node (lf 122059885199514) (lf 8191327255104513048646) (lf 122059885199514) (lf 122059885199514)) (lf 3490135)) (node (node (lf 29139004497941) (lf 1080989262411497512) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115221553312) (lf 11811553288) (lf 106115221553312) (lf 106115221553312)) (lf 61029808136231) (lf 131950455947288)) (node (node (lf 2214846487) (lf 1117015860944044084) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921925) (lf 720658409120333846) (lf 44535388921925) (lf 44535388921925)) (lf 2023603) (lf 819740897712504856)) (node (node (lf 88859811120685952352403462) (lf 1080987063388209210) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510599237781) (lf 7969786164642314584102) (lf 121510599237781) (lf 121510599237781)) (lf 3326223) (lf 1008923970718318616))) (node (node (node (lf 10537246853) (lf 100059182432296) (lf 10537246853) (lf 10537246853)) (node (lf 101717107859607) (lf 16443064362) (lf 101717107859607) (lf 101717107859607)) (lf 69825364418591) (lf 3391851)) (node (node (lf 47832447000599) (lf 1116992771199516724) (lf 47832447000599) (lf 47832447000599)) (node (lf 6778691653) (lf 999907975236206600) (lf 6778691653) (lf 6778691653)) (lf 1630363545429098570) (lf 123154362794024)) (node (node (lf 14966841503) (lf 864791188308705334) (lf 14966841503) (lf 14966841503)) (node (lf 8707854107422429315212) (lf 108861718052886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798679) (lf 123151745089560)) (node (node (lf 10994736874783047434250) (lf 918839885556187200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 122610110881991) (lf 118758665027626) (lf 122610110881991) (lf 122610110881991)) (lf 3293467) (lf 1117024657037197336))))) (node (node (node (node (node (lf 286739) (lf 85765799608348) (lf 286739) (lf 286739)) (node (lf 11879620749) (lf 1026926275271098432) (lf 11879620749) (lf 11879620749)) (node (lf 9076798002144061571270) (lf 972874282441506864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277089)) (node (node (lf 81605370723245044590002182) (lf 117653515960360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925142) (lf 16443277380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967038159) (lf 3375473)) (node (node (lf 118209782145171) (lf 117653516009524) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377247941) (lf 655368) (lf 125908377247941) (lf 125908377247941)) (lf 16175177933) (lf 112155286732807)) (node (node (lf 53328528744465) (lf 1080963973643714614) (lf 53328528744465) (lf 53328528744465)) (node (lf 5302214727) (lf 828750302701420570) (lf 5302214727) (lf 5302214727)) (lf 16712130743) (lf 112155286732824))) (node (node (node (lf 1597587) (lf 85769020932124) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1080976068272013388) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 108863999836230) (lf 66526426882073) (lf 66526426882073)) (lf 3522869)) (node (node (lf 1187857) (lf 123151745237032) (lf 1187857) (lf 1187857)) (node (lf 1423172670513905692) (lf 1071938082556772360) (lf 1423172670513905692) (lf 1423172670513905692)) (lf 123709958095008) (lf 3416479)) (node (node (lf 10330573015638421454868) (lf 1116998268757737524) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 127008023109831) (lf 828744804740546580) (lf 127008023109831) (lf 127008023109831)) (lf 1080995317645164718) (lf 125351036928007)) (node (node (lf 1008911880453079184) (lf 918839882200645690) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6510223377) (lf 12349341728) (lf 6510223377) (lf 6510223377)) (lf 1941725) (lf 112155286781976))) (node (node (node (lf 13221798021) (lf 1116978477548388380) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681310224) (lf 9150593984532266614870) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123159866687700) (lf 12751339582) (lf 123159866687700) (lf 123159866687700)) (lf 3342667)) (node (node (lf 1812127763) (lf 112157300195368) (lf 1812127763) (lf 1812127763)) (node (lf 4362592305) (lf 10737680392) (lf 4362592305) (lf 4362592305)) (lf 1603336999258325028) (lf 9060171800)) (node (node (lf 88521223397517) (lf 116556688949300) (lf 88521223397517) (lf 88521223397517)) (node (lf 1477229060987322376) (lf 104463537258516) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 974899) (lf 1035945571099918422)) (node (node (lf 55528088969251) (lf 112158642372666) (lf 55528088969251) (lf 55528088969251)) (node (lf 1728659) (lf 7969786163542802956324) (lf 1728659) (lf 1728659)) (lf 3293449) (lf 1026932871938015256))) (node (node (node (lf 614411) (lf 9150539909450900865052) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 136347898544234) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 118760812511306) (lf 15101305045) (lf 15101305045)) (lf 3408225)) (node (node (lf 83417800140907063963435012) (lf 131948912394280) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13356277955) (lf 118759604551688) (lf 13356277955) (lf 13356277955)) (lf 127008828350631) (lf 1116978478823964700)) (node (node (lf 6375596055) (lf 125352782102580) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104460) (lf 882806692101259286) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2040053) (lf 963856087935844376)) (node (node (lf 1035927981061849222) (lf 125352782102586) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9003002017000365523092) (lf 7969849215037097885734) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162391) (lf 117656200593432)))) (node (node (node (node (lf 1106053) (lf 1026906483658653724) (lf 1106053) (lf 1106053)) (node (lf 96768433094796) (lf 105561572851776) (lf 96768433094796) (lf 96768433094796)) (node (lf 9076798002144061472918) (lf 104465953325118) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309863)) (node (node (lf 1433745) (lf 7113965608) (lf 1433745) (lf 1433745)) (node (lf 12886417590) (lf 2007120) (lf 12886417590) (lf 12886417590)) (lf 53332690018385) (lf 3482023)) (node (node (lf 963870385950048390) (lf 7114014772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026937276964839618) (lf 15972810760) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1941709) (lf 9060565044)) (node (node (lf 87046201075363972919820304) (lf 8265006136212335362102) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7449862223) (lf 882790194729222170) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 125351036878872))) (node (node (node (lf 1409359877) (lf 819740897981153308) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 9150548947436481200212) (lf 11879702695) (lf 11879702695)) (node (lf 8120901717) (lf 111063023091786) (lf 8120901717) (lf 8120901717)) (lf 3309887)) (node (node (lf 5435957261) (lf 131948912001064) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956087) (lf 82468740972552) (lf 69823350956087) (lf 69823350956087)) (lf 7181475939) (lf 3441023)) (node (node (lf 10404098780955983101962) (lf 1026932871938015284) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1035945575865442438) (lf 828750302298767380) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1974385) (lf 131948912001035)) (node (node (lf 2886000675) (lf 1026926274868150330) (lf 2886000675) (lf 2886000675)) (node (lf 5839167571) (lf 882793493264105504) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640382) (lf 125351036928024))) (node (node (node (lf 319495) (lf 8265006121918684200988) (lf 319495) (lf 319495)) (node (lf 16174817457) (lf 9150666047623862812768) (lf 16174817457) (lf 16174817457)) (node (lf 14967005387) (lf 13153992772) (lf 14967005387) (lf 14967005387)) (lf 3391829)) (node (node (lf 14161191059) (lf 116556688949288) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389089) (lf 101166210138120) (lf 106115691389089) (lf 106115691389089)) (lf 130307497435301) (lf 112159246352408)) (node (node (lf 121506572181645) (lf 1080981565829988404) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829174317131) (lf 108861583835156) (lf 58829174317131) (lf 58829174317131)) (lf 1666396739890462770) (lf 1080989262411497483)) (node (node (lf 15369281669) (lf 1117009263874179130) (lf 15369281669) (lf 15369281669)) (node (lf 12544182333624451366932) (lf 12349374500) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3260685) (lf 1008922871206674456))) (node (node (node (lf 1663115) (lf 9150593952646429409308) (lf 1663115) (lf 1663115)) (node (lf 11437512780695877238806) (lf 16442818572) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 130856380121176) (lf 14832803997) (lf 14832803997)) (lf 3375461)) (node (node (lf 85771907383428) (lf 864791188308672564) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624729795) (lf 999903577189629960) (lf 13624729795) (lf 13624729795)) (lf 1108016365720846502) (lf 3892641799)) (node (node (lf 12819112095) (lf 126452293746740) (lf 12819112095) (lf 12819112095)) (node (lf 130305886871749) (lf 999900282413105174) (lf 130305886871749) (lf 130305886871749)) (lf 8523817079) (lf 1080949679992307736)) (node (node (lf 22542605918217) (lf 8456585274) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106488855) (lf 972868784883367974) (lf 48934106488855) (lf 48934106488855)) (lf 3293463) (lf 1080989262411497496)))) (node (node (node (node (lf 1597573) (lf 85765799706652) (lf 1597573) (lf 1597573)) (node (lf 129754184581260) (lf 8412724216084984234060) (lf 129754184581260) (lf 129754184581260)) (node (lf 5973401685) (lf 1071961177267748926) (lf 5973401685) (lf 5973401685)) (lf 3244331)) (node (node (lf 1695883) (lf 100059450884136) (lf 1695883) (lf 1695883)) (node (lf 4228341803) (lf 9395339272) (lf 4228341803) (lf 4228341803)) (lf 1585320401457315920) (lf 3375481)) (node (node (lf 13745439023113) (lf 918839882200645684) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026937276964839556) (lf 91268860657676) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 62129856929871) (lf 136347495333895)) (node (node (lf 106113677893777) (lf 918834387998048310) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040714439) (lf 6493992592248802672672) (lf 16040714439) (lf 16040714439)) (lf 25233924184) (lf 136347495333912))) (node (node (node (lf 4630618117) (lf 864776894657544220) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 9150611997831264501844) (lf 12819226795) (lf 12819226795)) (node (lf 6510288921) (lf 999917876880851032) (lf 6510288921) (lf 6510288921)) (lf 3211591)) (node (node (lf 3288604689) (lf 954868679756480552) (lf 3288604689) (lf 3288604689)) (node (lf 96111964126363120197550110) (lf 10334978056) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15369789635) (lf 9060024331)) (node (node (lf 1286173) (lf 112158642372660) (lf 1286173) (lf 1286173)) (node (lf 5973352519) (lf 91269397528596) (lf 5973352519) (lf 5973352519)) (lf 202317723467824) (lf 1026926274868150279)) (node (node (lf 15235063971) (lf 1116998268757737530) (lf 15235063971) (lf 15235063971)) (node (lf 14430150867) (lf 108862389141536) (lf 14430150867) (lf 14430150867)) (lf 3318163) (lf 8456192024))) (node (node (node (lf 1630343) (lf 7822338307344378200092) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 1080989262411546724) (lf 12282388643) (lf 12282388643)) (node (lf 122060556353690) (lf 972886377069412422) (lf 122060556353690) (lf 122060556353690)) (lf 3359063)) (node (node (lf 12013756563) (lf 1026943867054456872) (lf 12013756563) (lf 12013756563)) (node (lf 106115624272048) (lf 11408850952) (lf 106115624272048) (lf 106115624272048)) (lf 9003074083391570215076) (lf 123154631229464)) (node (node (lf 990878240020267148) (lf 1035951066443415604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758980291) (lf 122055723565076) (lf 13758980291) (lf 13758980291)) (lf 2007219) (lf 1117024658043895920)) (node (node (lf 88858040197222780681601030) (lf 117656200593466) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311307530389) (lf 118758262374436) (lf 119311307530389) (lf 119311307530389)) (lf 3244303) (lf 1080980466318344216))) (node (node (node (lf 9887797105876965343236) (lf 1080949679992946716) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091751) (lf 16442982432) (lf 105015777091751) (lf 105015777091751)) (lf 69825498701911) (lf 3506533)) (node (node (lf 116558702747780) (lf 1026920777309929524) (lf 116558702747780) (lf 116558702747780)) (node (lf 1613893) (lf 13153894408) (lf 1613893) (lf 1613893)) (lf 9076870067985174806694) (lf 112155286634507)) (node (node (lf 14966579355) (lf 1117024657037197364) (lf 14966579355) (lf 14966579355)) (node (lf 990904631520952460) (lf 107762206408726) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523800679) (lf 3892641816)) (node (node (lf 1333091880732508168) (lf 8412634137495366893632) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 103367511432038939215151126) (lf 130853024677926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163) (lf 126452293746712)))) (node (node (node (node (lf 1204363) (lf 963856087936040988) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1026932873683042380) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 972885284000301124) (lf 66526963769431) (lf 66526963769431)) (lf 3244337)) (node (node (lf 1433759) (lf 100064014286888) (lf 1433759) (lf 1433759)) (node (lf 483357) (lf 81369229328392) (lf 483357) (lf 483357)) (lf 123710025179297) (lf 3473785)) (node (node (lf 48929945346057) (lf 1026926274868150324) (lf 48929945346057) (lf 48929945346057)) (node (lf 6912925767) (lf 101164465651724) (lf 6912925767) (lf 6912925767)) (lf 69826438324327) (lf 954863185621057590)) (node (node (lf 864779649745649808) (lf 1008906380545622070) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6510223437) (lf 855785095008075808) (lf 6510223437) (lf 6510223437)) (lf 1121531563521802424) (lf 954863182198259736))) (node (node (node (lf 11074117765) (lf 1008892084880883740) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1035944470984310868) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 7305793463174249873470) (lf 136903762043093) (lf 136903762043093)) (lf 3424585)) (node (node (lf 11879456909) (lf 105561572507688) (lf 11879456909) (lf 11879456909)) (node (lf 105565935485086) (lf 101165807435784) (lf 105565935485086) (lf 105565935485086)) (lf 1035953273856082082) (lf 9060122648)) (node (node (lf 2214830101) (lf 1035944469373550644) (lf 2214830101) (lf 2214830101)) (node (lf 5436383241) (lf 891813891221798932) (lf 5436383241) (lf 5436383241)) (lf 16175186096) (lf 112157300195339)) (node (node (lf 12013887651) (lf 1026932871938015290) (lf 12013887651) (lf 12013887651)) (node (lf 1761491) (lf 828753601907441700) (lf 1761491) (lf 1761491)) (lf 3178761) (lf 1116998268757737496))) (node (node (node (lf 1138699) (lf 8412670146501176623132) (lf 1138699) (lf 1138699)) (node (lf 3557072917) (lf 126452293779558) (lf 3557072917) (lf 3557072917)) (node (lf 1843421) (lf 118760544075846) (lf 1843421) (lf 1843421)) (lf 3277151)) (node (node (lf 46731190542357) (lf 1117018059967332392) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033746499) (lf 104465953177608) (lf 5033746499) (lf 5033746499)) (lf 13208400242012121219142) (lf 136348502523928)) (node (node (lf 6375612447) (lf 123153758814260) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921869) (lf 87970996813846) (lf 44535388921869) (lf 44535388921869)) (lf 1859795) (lf 85765799510040)) (node (node (lf 127005875298467) (lf 123153758814266) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311307415701) (lf 96768163708966) (lf 119311307415701) (lf 119311307415701)) (lf 3178773) (lf 1026938369496236056))) (node (node (node (lf 112710479093893) (lf 3892740136) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669479) (lf 134703463465030) (lf 135802102669479) (lf 135802102669479)) (lf 12913153249393488019486) (lf 3441003)) (node (node (lf 84022336846697872777953286) (lf 100064014286900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042086981) (lf 13288128520) (lf 55531042086981) (lf 55531042086981)) (lf 1630363545429098538) (lf 100064618266676)) (node (node (lf 1318945) (lf 918834384642457654) (lf 1318945) (lf 1318945)) (node (lf 1062970472097415308) (lf 999881586957221910) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7986798647) (lf 125351036780568)) (node (node (lf 90068884532267569981440010) (lf 954868682575216704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122610110881943) (lf 855785096081817648) (lf 122610110881943) (lf 122610110881943)) (lf 3391773) (lf 131949851967512))))) (node (node (node (node (node (lf 548883) (lf 864776894657396764) (lf 548883) (lf 548883)) (node (lf 15906250917) (lf 8855464081656258527296) (lf 15906250917) (lf 15906250917)) (node (lf 8191327264458147414166) (lf 11811815472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195173)) (node (node (lf 1187979) (lf 123151745187880) (lf 1187979) (lf 1187979)) (node (lf 9076626847213796245654) (lf 134703462613062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967038111) (lf 3408241)) (node (node (lf 118209782210711) (lf 123151745237044) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747289221) (lf 999917870841004040) (lf 117111747289221) (lf 117111747289221)) (lf 1974509) (lf 112155286732811)) (node (node (lf 53330676293657) (lf 1116992771199549494) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449731147) (lf 720660608143589402) (lf 7449731147) (lf 7449731147)) (lf 16577781975) (lf 116553870114840))) (node (node (node (lf 1597603) (lf 1080949679992504348) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 112158642618444) (lf 7449468967) (lf 7449468967)) (node (lf 6510288981) (lf 972886383511928902) (lf 6510288981) (lf 6510288981)) (lf 3359031)) (node (node (lf 1140957193) (lf 125351036928040) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 101165136265224) (lf 1564735) (lf 1564735)) (lf 123709823844512) (lf 3359103)) (node (node (lf 10330573015638421454856) (lf 105561572507700) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 963883583311200390) (lf 7231799298206673846292) (lf 963883583311200390) (lf 963883583311200390)) (lf 131957436039342) (lf 125351036928011)) (node (node (lf 1008911880453062800) (lf 954868679756480570) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7583965201) (lf 855771895499833376) (lf 7583965201) (lf 7583965201)) (lf 16376496348) (lf 116553870163992))) (node (node (node (lf 1105927) (lf 85770363158556) (lf 1105927) (lf 1105927)) (node (lf 12953460911) (lf 8855464099248444571744) (lf 12953460911) (lf 12953460911)) (node (lf 136354006221012) (lf 118760007204926) (lf 136354006221012) (lf 136354006221012)) (lf 3391821)) (node (node (lf 10134659219) (lf 1080976068271767592) (lf 10134659219) (lf 10134659219)) (node (lf 4362592289) (lf 101166075904008) (lf 4362592289) (lf 4362592289)) (lf 1603336999258325028) (lf 3892510731)) (node (node (lf 86322065875085) (lf 1008923970718318644) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477229061658427400) (lf 107762072190996) (lf 1477229061658427400) (lf 1477229061658427400)) (lf 811091) (lf 1035951068658057312)) (node (node (lf 55528894308389) (lf 1008922871206674490) (lf 55528894308389) (lf 55528894308389)) (node (lf 1744981) (lf 96768029491236) (lf 1744981) (lf 1744981)) (lf 3178765) (lf 1080976068271767576))) (node (node (node (lf 1155211) (lf 954848891365916700) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 1117024657439916144) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 999917870841004112) (lf 15101305037) (lf 15101305037)) (lf 3440993)) (node (node (lf 83418980732527781374738436) (lf 8456585256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13624713411) (lf 122058139484168) (lf 13624713411) (lf 13624713411)) (lf 135805726941351) (lf 9060122664)) (node (node (lf 6375858207) (lf 126450951569460) (lf 6375858207) (lf 6375858207)) (node (lf 1495237412451287052) (lf 891813891356016662) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007269) (lf 1026906483658555416)) (node (node (lf 1035927981531652230) (lf 1117019159478976570) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9003002018649834291348) (lf 7305793449980110340134) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211543) (lf 1026943867054456856)))) (node (node (node (node (lf 1138821) (lf 85769020833820) (lf 1138821) (lf 1138821)) (node (lf 129754184630436) (lf 1116998269160849472) (lf 129754184630436) (lf 129754184630436)) (node (lf 9076798001593970114710) (lf 972881985465417790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408169)) (node (node (lf 1695889) (lf 131948911951912) (lf 1695889) (lf 1695889)) (node (lf 16644513974) (lf 16443441240) (lf 16644513974) (lf 16644513974)) (lf 53332690018337) (lf 3506545)) (node (node (lf 963870386419851398) (lf 131948912001076) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 954875284410613892) (lf 828747003226963980) (lf 954875284410613892) (lf 954875284410613892)) (lf 1957999) (lf 7113965579)) (node (node (lf 106113677910173) (lf 9150449851752004452406) (lf 106113677910173) (lf 106113677910173)) (node (lf 13893198023) (lf 10335420442) (lf 13893198023) (lf 13893198023)) (lf 206716307161176) (lf 126450682724376))) (node (node (node (lf 2483101701) (lf 7822239228152575868956) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 8412724220483030745172) (lf 12819243183) (lf 12819243183)) (node (lf 5973385241) (lf 118759604551760) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 2214731785) (lf 136347495383080) (lf 2214731785) (lf 2214731785)) (node (lf 69823216705591) (lf 972859988789870600) (lf 69823216705591) (lf 69823216705591)) (lf 7181492323) (lf 3473791)) (node (node (lf 10671595675) (lf 112157300195380) (lf 10671595675) (lf 10671595675)) (node (lf 8486466157489704943750) (lf 720657309608706068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856716849) (lf 136347495383051)) (node (node (lf 11208532131) (lf 1035933474257109050) (lf 11208532131) (lf 11208532131)) (node (lf 5704933443) (lf 107762877497376) (lf 5704933443) (lf 5704933443)) (lf 1720444884563509310) (lf 7114014744))) (node (node (node (lf 581639) (lf 8412580074508629049372) (lf 581639) (lf 581639)) (node (lf 1080969475564880016) (lf 1035953265735155812) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967005339) (lf 118760409858116) (lf 14967005339) (lf 14967005339)) (lf 3473749)) (node (node (lf 10403111059) (lf 1008923970718318632) (lf 10403111059) (lf 10403111059)) (node (lf 106115691323553) (lf 972868784883023880) (lf 106115691323553) (lf 106115691323553)) (lf 1099008066820260036) (lf 116557292929048)) (node (node (lf 720662262378037388) (lf 1117010363385823284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175202411205714526218) (lf 972858889278717972) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2023669) (lf 1080990363466727526)) (node (node (lf 125355399856260) (lf 116556688949306) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531270608053633044) (lf 7305766427282834440228) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293453) (lf 1026937269984591896))) (node (node (node (lf 1155085) (lf 1035913683316555804) (lf 1155085) (lf 1155085)) (node (lf 105015777091763) (lf 134700107169812) (lf 105015777091763) (lf 105015777091763)) (lf 14832738461) (lf 3391845)) (node (node (lf 954848892909928580) (lf 918834384642424884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161600707) (lf 12751192072) (lf 14161600707) (lf 14161600707)) (lf 1071983720075411622) (lf 105557411561479)) (node (node (lf 14966595743) (lf 131948912394292) (lf 14966595743) (lf 14966595743)) (node (lf 112713566560397) (lf 12349259798) (lf 112713566560397) (lf 112713566560397)) (lf 8121147495) (lf 1116978477548142616)) (node (node (lf 26940786663433) (lf 1117024657037197370) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232641372183) (lf 11140726822) (lf 52232641372183) (lf 52232641372183)) (lf 3326231) (lf 125352782102552)))) (node (node (node (node (lf 1204359) (lf 864776894657495068) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 8486511192379956658252) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 891820490707484740) (lf 66526426882133) (lf 66526426882133)) (lf 3260715)) (node (node (lf 1302663) (lf 864791188308672552) (lf 1302663) (lf 1302663)) (node (lf 34638576050203) (lf 101165002031112) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401457315872) (lf 3408249)) (node (node (lf 48929945346069) (lf 954868679756480564) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630279) (lf 855785093665898508) (lf 1630279) (lf 1630279)) (lf 69826572574823) (lf 136347495333899)) (node (node (lf 123705863938193) (lf 8265105215404137693238) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040845519) (lf 90170691190816) (lf 16040845519) (lf 16040845519)) (lf 136905775325369) (lf 8456142872))) (node (node (node (lf 2483200005) (lf 918820090991296540) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 1026937271729553492) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 14497022040) (lf 66526963769369) (lf 66526963769369)) (lf 3227975)) (node (node (lf 5436088337) (lf 1008911876090232872) (lf 5436088337) (lf 5436088337)) (node (lf 106115691372719) (lf 738678302235164680) (lf 106115691372719) (lf 106115691372719)) (lf 15369789603) (lf 100064618266635)) (node (node (lf 18143888236565) (lf 963886874261880884) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436399625) (lf 96766955749396) (lf 5436399625) (lf 5436399625)) (lf 16175186156) (lf 963882479503720524)) (node (node (lf 11476983971) (lf 105561572507706) (lf 11476983971) (lf 11476983971)) (node (lf 1745107) (lf 10738073632) (lf 1745107) (lf 1745107)) (lf 3482023) (lf 1026926274868150296))) (node (node (node (lf 2751602697) (lf 8265060165114212745244) (lf 2751602697) (lf 2751602697)) (node (lf 12282388627) (lf 125352782151780) (lf 12282388627) (lf 12282388627)) (node (lf 122060556288154) (lf 999907975236288582) (lf 122060556288154) (lf 122060556288154)) (lf 3408215)) (node (node (lf 7748434236364146507923) (lf 1080987063388209192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624272032) (lf 101166881308680) (lf 106115624272032) (lf 106115624272032)) (lf 1099008066820014244) (lf 125353386082328)) (node (node (lf 990879889489035404) (lf 123152416636980) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 927853687049044106) (lf 130851816718356) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023651) (lf 85764591550488)) (node (node (lf 88859811084653856798556166) (lf 1026943867054456890) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117112149942421) (lf 130852890460196) (lf 117112149942421) (lf 117112149942421)) (lf 3260687) (lf 1117009263874179096))) (node (node (node (lf 9731940485) (lf 85770363551772) (lf 9731940485) (lf 9731940485)) (node (lf 105015777091735) (lf 16443015204) (lf 105015777091735) (lf 105015777091735)) (lf 69825498701903) (lf 3359079)) (node (node (lf 1237015) (lf 100062672109620) (lf 1237015) (lf 1237015)) (node (lf 5704884293) (lf 108857020432392) (lf 5704884293) (lf 5704884293)) (lf 61030076801067) (lf 116557292929064)) (node (node (lf 12819095703) (lf 131949851967540) (lf 12819095703) (lf 12819095703)) (node (lf 1062962225558880396) (lf 891795194960723990) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523800663) (lf 105557411561496)) (node (node (lf 1400875) (lf 918839884214009920) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 12349423658) (lf 119311441748167) (lf 119311441748167)) (lf 3244315) (lf 131948912394264)))) (node (node (node (node (lf 1335435) (lf 1008892084880834588) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 1035940071595622476) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348761) (lf 999906881764573252) (lf 53332287348761) (lf 53332287348761)) (lf 3391797)) (node (node (lf 1695903) (lf 105557411708968) (lf 1695903) (lf 1695903)) (node (lf 532533) (lf 972858889278226440) (lf 532533) (lf 532533)) (lf 123709890961569) (lf 3506553)) (node (node (lf 18143619751945) (lf 1035933474257109044) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217821735768159698950) (lf 108861046964236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438291503) (lf 963870384875814966)) (node (node (lf 1008894837821505680) (lf 8855473083357955145782) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7583965261) (lf 882806692772347936) (lf 7583965261) (lf 7583965261)) (lf 136905573990584) (lf 1116992771199516696))) (node (node (node (lf 13221601413) (lf 1026906483658801180) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688745) (lf 1080980466318524500) (lf 62125695688745) (lf 62125695688745)) (node (lf 136904298930391) (lf 107764890763326) (lf 136904298930391) (lf 136904298930391)) (lf 3457353)) (node (node (lf 11879587985) (lf 954875276826345512) (lf 11879587985) (lf 11879587985)) (node (lf 864796144030826654) (lf 891800691847462920) (lf 864796144030826654) (lf 864796144030826654)) (lf 1876069) (lf 9328558104)) (node (node (lf 2214830093) (lf 116555346772020) (lf 2214830093) (lf 2214830093)) (node (lf 5973254153) (lf 101165002522644) (lf 5973254153) (lf 5973254153)) (lf 16175169712) (lf 1080976069815566412)) (node (node (lf 15235113123) (lf 112157300195386) (lf 15235113123) (lf 15235113123)) (node (lf 14430134467) (lf 7969741127546529169444) (lf 14430134467) (lf 14430134467)) (lf 3211529) (lf 105561572507672))) (node (node (node (lf 106507) (lf 8486457122796149047324) (lf 106507) (lf 106507)) (node (lf 1387137825643986964) (lf 9150666050922397696102) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1810645) (lf 122059079008326) (lf 1810645) (lf 1810645)) (lf 3318163)) (node (node (lf 46732801155093) (lf 125352782102568) (lf 46732801155093) (lf 46732801155093)) (node (lf 5570617411) (lf 107764488110088) (lf 5570617411) (lf 5570617411)) (lf 13208400242012121219110) (lf 9060728856)) (node (node (lf 2080595991) (lf 125351439925300) (lf 2080595991) (lf 2080595991)) (node (lf 42336231399437) (lf 8191102048734865047574) (lf 42336231399437) (lf 42336231399437)) (lf 1859763) (lf 864776894657298456)) (node (node (lf 127005875364007) (lf 125351439925306) (lf 127005875364007) (lf 127005875364007)) (node (lf 9003002018649834406084) (lf 891813892429758502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195157) (lf 117654858416152))) (node (node (node (lf 13758472325) (lf 105557411659816) (lf 13758472325) (lf 13758472325)) (node (lf 105015642841239) (lf 134704671424600) (lf 105015642841239) (lf 105015642841239)) (lf 15101321431) (lf 3457387)) (node (node (lf 84023517438318590189256710) (lf 105557411708980) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111747289283) (lf 13556596744) (lf 117111747289283) (lf 117111747289283)) (lf 1630363545428901930) (lf 3892740107)) (node (node (lf 35736342732825) (lf 1008906378532044854) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436465223) (lf 10066984982) (lf 5436465223) (lf 5436465223)) (lf 7986667575) (lf 100059182432280)) (node (node (lf 95668988559498) (lf 8855446067257749012544) (lf 95668988559498) (lf 95668988559498)) (node (lf 135804250415303) (lf 12349472816) (lf 135804250415303) (lf 135804250415303)) (lf 3178785) (lf 136347898544152))))))
set_option maxRecDepth 524288 in
private def p19504 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169a68ac46d0b4d344e0b6819c9a230bc4177856283ab182c0ea432f87260cba687c5bd1a1b0e042e84c8b8082322a685c29702c20182684c10b004a0c9a681c18b00e618062e4860099cf0ba41894cd799ae062a660c393064d32ee1888027039d17ae0da81ce801717ac00548e985ca0c3a354c02706211a962b285a68d47174466046a18bfe063233cc20b0b4d185633c86148d370984146469385ca0c4a348c033035601c42e781fa85d30bac174856283fb04e40fe468d8cd21252341c0f30cff11b40a946798c16190a0fec0c303f9171e02f85c683fb08840fe4677844a340a339c15b11d119c60ad8cba8257017c673405b8092016a030c0610255075602681d480eb017c03a41fb80c607ea096c061025901c602f8070863f013c18f41db809a076a0ebc04d03ad076602681d88207012c08140ff809603fa080c04b020103f602580fc869f01941a7407380be01ca335c3a106c50d4603283508c7b1a6c31e45f38d3617ca323c69b0ce118ce35286468bfb1a942fe45e18d2617822e8c6a10ba1189631986248cd319ac334465b8cd6196a328c66b0ca1192633586488c8319ac32046618d1a19fa32fc68d0cf118fe346863e8cbb1a34339454d8d521532317c6a90ced18ae31786608b67197c2d946298d061972302c6830c09181e35186068a9b1a442a642a58c520a922d9c62b0549002e2d9800a8c8701343214ce380a6338a0ddc583037532360208c8c89a3159c26841e180a607821abc06d06ad07a602981e883cb014c0f241e380a6078a0f3c05303cd07fe03581fe87c315a41f0432980aa0ca2084c0510211043e028810e82230144088408380ce020a086c0510219042e028810a899f159c26744d78ace135a269c56709a513562b384d487cf15a41f343e38ad20f8a1efc56907bd0f962b483e48b3715942cd459d8aca1672099c06902650cae02a832a865b0154196432780aa0c9a676c06b19d9341e2c08598990b0bb46424d058c06062265ec16b00a232f2668c0b119a107f60318161052e07f40954cc98a1a0dca2fcc16f093a067a197c055065d07f62fc81fc996f122430bc3bd08b117e630b85f88c5b197c31646458c5e1912474c0c1022603f22ebc1c718fd02162eb80848b8f171c03a45e38d06178a321c21f196d18d631a86a30c8523960428cc901fd238e47188e50a3a23a2681c16100c2340a0e4c1c9053e09122e2c2650b89340e062826519a93406047824e99cf00ac03a41f980c207e22edc5db010933361ee844a9977012408c80fe912b046467345d18ba20212306c2ab112917b602080ec805f01240f6802f00b5171602485c50cbe18340ea8005000632ea2e2c0490b8a17b466645d38bd217da2d8c00b010a174c2d846198cbe1862661c06b198533fe118852a99fb01440bc83fd021533ee0d8821099f3031c65c45c78b8e02123e9c06b0fa533de13a82d899eb0a6c4f04cf38b82172a0fcc29703f133c603181f899df0a7c14c890c93db0a6c4f64ceb99d62432676c22b03fd33ae14c892099d30a6c14f89b0941b0a645064ce7809202bc0ad818901fa17a430146178d06185a2e7c6190cbe173a420c29b1081339614d87ae8fa706dc11981fe8ed71dac3c8893f01ba20923b5c76b01b6037c430476b8fa603843b54ce3845a0782308c68d0c2133862b68590992b125c64a85928d331a6c34c45d98bb2021266fc65b0cd61ac2326c6a50c993376455829b1119336e14d88aa99b3066416c4cb18aee11d42d742c182e60b02353c6a90d4e32c265cc05102ee32e2305c6930c15335e30185c18d261702668c04d03de334266ac04b010a33240814cd3813e0b02668c02d00b5172635185c8999f1824309c6a30c2521ce0cc82da8b8f174435085c68ffb144c43945d58baa021231bc6930c6d18e6306865f0c711fde3f987fd0a3a1fda666c05b000203f2665ccc9010917a634985e8999317a434985d48bcb1a842f24cc78d0617e22fac6a30be93316108821500d608d4661c1b103fd174e35185d2998317fc0c54cb5816a06240428cb50bfd32fe160822f05b532f60638108997703f402d85e50d4216f22efc6a30bbd16d62da860c8cf71a9433d4cb984ee042265bc1ad03a9186e12280850c3632d635085d09967022c04682c08d170f7407945b78b6e1a2a63cc56d0b7616b215dc56d18f10ae615d809d0571325e21983a3192d06ee2b4843d0b3906e60dc81bb0ac516e632885930b721a7a2ddc5bb0d4d32c62b685ae995f1a5c30fc6a50c3d16ee2dd86950b2532b62bd831d07e532ae0508488995316142b2828b0b3916662b28598994f15b42c94ca5848214ca651c1b5005132862bc85ae8c4f1aa43134c9f88c2169a557c05908462aba64ec199094d326e32586558d52195264cc5ab0a621a9c3548684992f163c24a8c958d321a6c3334c93882a32461d683c8991f0044012830e991b032c0764c8b818e03b2644c08f013e067a2f5c6830bd5321e04a809b005106d60d981b50ac5321602a838f064d320e2338378834f155c2ae84088343069c04581a08b3f14342d3440d8aca167a203c40d0ab2101a640c46f0b4d31fe2c884c318fb1a5c337c6a50cdd154e2a9850d18f7119c2d34c798b2216b463bc69518eb1aa43534c7388661652638c5730b2531be1dc83bb005128661cf83a31431) (ReplayFast.packedGroup 6 0x2b4c00b800d0d961bf41ce83a30e46074c18e871f087a03cc6f8871c8e470144559805315a61d3c391873b0a0a099429f82cb15dd1bae02a8afd00aa014c028805917d61bac5bd46c180aa1d1462f453987da166c29c86c10e8b0cdc58547418a16169a37cc0df07a1101e37c83ed080e0154583833718b51cce02a8051066e2de408c8bb28e171b4c1d186da8df31be42c187328dfb1bf40e9870a8e4307ac0f68ad88df31be439087338e66108c21a87428e671b4c20d86d08e43015402883b508151be637c86d3084e1b3a37cc42f086a1d02365c72103a61d1a29cc09b012e160c24443ed87da14e4203c4070b3b160c2cc44078136025c24443ed8a72319c0288b7d0a72101c1f6811d08361b4a1f6c05500a22c1c55883ed15f5101e028853900aa101c2ce87430e8a1be458386cb0e661b4404b8089030e069456146cb80a22ac414586d10e3e046c36582cd15851be629c805100aa101c36880590df12b4629384f28e8b014402a840700a62fc45688b5f023a1b422cec53915da014402a840700a630d46148b6d17c20fb42ce85810b0a1d1438f81d30df12bb604d80971b2a122229cc53916aa2bb2618c113154d2d665ac8119023e2c925accb2d022a2d62556caad02262a72608c017001a03ca5ddc11916fd2d5604d8097091210f46f78df495db14e404b808900a22d5421e8c3115da06941458b7d1bde378a576c53915da2c0a5c1c3db0b4d2bb65c18aec96ab2d5429c4b8382322eea5aac017001a03cc5858aed022a2d52576c05117051b2e0288ab104ca2bb2362cd670cc51b0602a8c288a73104404d80970da61b7c29c8d570d82166c2c184890d8a0a9c36546c598220abc36246cb8d1a328229cc6d30dbe104400680190b2e37a429c86c105161b2c0e78df71bbe1b642ba8deb8d1a16ba29cc6df1bd615e40068019039e377c28586d9092a198c63a85ab0a1e145c29c86da9bd715e4130805500a612543318c750b56143c27986d91bd6145c36d4de99bd21aea346c68d0d6137e60f58ada9bef0aac3624b298232047c5944df58dce1aec00b800d0dee03cc06f8b509be7377c1894df181be2a8a375c28b0dd61aec00b800d023204546f18265087a03cc59882cd168937be02c8b049bdb118c2d34deb849a0a326f4c053160a2fbc0f68bd29bcf016455e4de58db20c743684de38d761be407d86ea978707bc0f68bc29bc307b45824ddf80aa014c663c4b309e12f2e02a8ae103da2f2a2fdc50d193d173e23181568b9b11b41ef41f9872a0ca2038c09f011e0692002c1b903c1000614b807100c2000400285ce80e317ec66386190b9a07e400180708b9f085c2e74ddd82be031408141db843e076a6edc043062137660b1810286a711841a984849baf0a7c4874dd5887612820c8c1911b8d21766ea8dd70ece037c42e4dd781b603843e74dd58f1a208406e893a9ba71a5c33784c09ba30ed42c585629b9f16142cc4dcd8a92097a6e5c2fb1b9312b42604dc788d212926e2c2f9098132be6e2865d098615042a48591195e097a6e2c6210d3a097c2a285909b87071c12f86210c46197432884c30a8e0f2a6e0c42705f6352a6dfc58b080936f62898315895a0c5427d4dbb8a2212bc27d4db98a1a02041084db78c8e1a226dac1d317c536ce1cf85309b6316042cd4daf887e36526d6cc750b5936ae32883c89b53140c2d34da788de0de26cfc06700d2367a6d2c4650876350a6d1c2af0575368625684c29b3f11a40cc81529b3b142c0e74d9b80da01a422f8d9a99370eb420c83ca8d0715fc07d841901ba0fd464d83ca829f019c00e800f00d21a0c0a74d9b876e11626ccc5a502a5365e007801f039d36562c1859c9b2708cc0db81e28c6b232c17c88be837b06f40df856286a3018c10b85d885bb0e1416e831f0c6a0d426c8c49d0911124e1c382dd09b60c7a247c48f09262c0a6c7c5750b59363605f8d8b82de028a60ecc1d067a30ba6c4c39506591a9e35386949b0f13246c2cc7d0b2135ee0288d7a9b0701146734d7d9afa0a426c0c5331aff16dc34e4d7d8b0605b40d2843f051a16726bdc055080d01ce1ae80729af3010407945cf80e2173c6784d7782be03140304cf399e601c26bac23903c1239602588e49ae706ac6784d71897235be2c485629adb05c406781109ad70fec6a7c3930659332e1c78d4e8203056c66581009ad311bc04081569ac3358423a864b1acf31d42d54d6590720a844d34d638956130a6b0c3ad08260f2a6afc62f0cd9357633486b09ab711942d34d5988ca0f7a6abc5850b3535561de845481eb032409940f181ea00440784d538a2616b26a8c3b707bd353e1768328862b1304323867c861b0c3400a83149a9b117c1db83e09a97193433784c10a8e0f226a4c5670b4d351e1db83e49a8b162c20743e3876a0f8a6a1c3b507c1350618284d489ff144c27f4d3f83320b5a69ec64d08ea199424a4d3b830e126269cc4b7096a00a269bc3b708a506460cb8191014534d612682d89a67093429d4d3180ca018c6964d2f8d3219f2696c4ad0a010b0611a82c09a57019c05d80a28c030b941934189831218040384d29807e020a693c041039d34962348156890b12141de84529a4714341bd4d2182e2042207ec16304ca03f268fc0c902d2050c0994d1d893e169a68dc4bd0ac534662358d178ad2)) (q (ReplayFast.packedGroup 6 0x14c028809917d22ddc60080c119a207bc10c85bd0d761794245867107d6315435a8442813318dc00b811f015e015402980e70316180c2e0809919a22faa04cc055180500be1b78637015e005c016805501b2014c02884730132039c0178a7d17be2d9c558815b0d7611a46928679179500be04c80e70c6e0dbc00b811f015e011c2df815b005e0b2c0c586030bd21a6c33940e789160e62017c4730c6e175400b85bf01820dbc08f80af005a036402a85df078e11b407381570bba178c10285e50b8603f40178bce8bbf005c31b8099067a11cc06c8055003600346258d69061d175602a805317d516fe02a805116f50266239836f0c6e005c02a805300a230945f48b770182026416182cb0baa225204cc0990112093c2838055150e37b2239c36f0c6e005c08f86b88887056c060811f015e00b402385bd0b7e170c2f285d10bbe181433880e703160fa41e3848b08e60064221436f802e04d409d8055163e18dc39f8089001a020c286846100aa0dbc3a585a68e7f022400680830a1a118439f8372956318dc00b811f00aa3094369839989220e622a2c01b001a11942a24a9f8276340a3a4c4cf0aba0f92391c58f0e460d121f5c3eb0836108400c874884cf11ac1da83e4802f005c13386fb80aa1bec57e4a9d88e2129254dcd7f0a611aee08c8cd700b5099e54d833d04ce1aea54dc267002e01546254a838a061ade25984ce8d171a742ca4007808e02bc08c86b30dba1adc00386de84cf0cdc1998017189903be1ec873e802f03bc00b800d0d162d4413383371545099e02a8b4d04ce03ba3a1c72306851cfe16f85a6891f15842ad840e84c715c42c940ef8e86098c02a873f01de2a0c353848e9507025c044814b033d03be00b800d08d21194077474384c62a0c353805508e235ec0288af715f22aac24683eb09421d0a541c6cb0ea1001e0038c788e7f015439f8a8316960d045a44a8386720cdc5a7473f80aa1cfc54d475586823092353c6cb0d4d1d2e543833d1505123e18f84711af601540288abf15f2123c55583eb0e85098e3a5875504c61b2a3aac2630e961d4602a831e8b8b058c2e2474b84c6015435ecafd0d4f2c2419a8b048b8f1a9c670454588ce0c3a279c5070b4d0c6e10c81a90b8e01d418d85cb0c16075a16fc01b001a15a42b3831284c713cc16f854504c62c0c198826715e5098e16f826309e6151424d86bd06621d2c57a83dd05c11d2e00b800d1a2e03ca35ec4f31609151631b84f38822098c16f805500a60144279833d0666304421d844118ae2fa45bb849d176202bc08c815b0dba1b442b8858f0d2e1a5430f8c750caa151436f85af044a17140f6825f0d7913ce16f8c1107ba313402a833718950b8600d800d06261424187426787ba3042131c4f305be0b8413182670032333437dcaf506622c12131c2e104c61b2e19b86ca84c7098c58442e185c218de02a8afc84c713cc00c82628bab0994620431f98b20d0462e42e189e6099a16fc74b15460cdc5a842678da6016437d42638da610e43a4400789b6089c2ea8637063e001c17082df19aa099c131858f0a9a1a5239fca9f066a2a72279c48b09e51cee2ca86dc8e6712cc26845578aba155c20546d79bf22b4a279c4f30dad1c8e320869e8daf0e6458246cb867231a2279c39909e61aee02a8c5889e70e641998c4d067200642798ccd073231a2279c39916a113be279855709dd131604b80890349101e5b28119173d0e6600c8055080e0e6457083410d96309c2628ccd16791316203805507322b840288b67022a0d046138019098a112233bc3710b4d0e661cc873b0682101c00c8055089231722a2c54b0a8a0fca1ccc73b067a0d042038399073a0e941d1801900aa01441f486bb0ea219dc3998ccd16e204645d546778032025c044805500a6014400d800d033e06940a1814b059a1cfc36b85690b4e1c8c1888b7117ce30f433b8b8a8e7f159c2d385090a061cfa3a8c6bb0e76101c02a80510ea204545bd4751880e1d2e02a8b4c8e47141439187550e9612b46e985948daf015400d800d08960c4c62446bb8e76131619e8341080e0e7400c80550dba1b342ca86970d3a1a54337865f18ea131436b8c5d18960c1422544c5898a1b643a8850f0dbe13862b685aa898b15bc25584e1098a07b435d475180aa014c2c384f50e9f12a4260410184ca0894080473b80aa101c57e471f8a1a02041be440780320e8c38f8755066a165434f866906620cdc584874715ea33342038aa28e3f0cdc19a80191612112c19a833716120cc457a83d90e1629ac2d3470b80360034282850306211b0622f85a68d6f011c13282250d6e0402203c70b0226125a1f6c669092d006600c840707da1c7c360843d012e02240d28017001a03cc39d8ac50e8e044c55146c1812e0fb404d84890d811d1e0288ab28e770154028833716f604645da47238a0a1d4238fc3ed0aca1b4c375839d193e1b3200cc01907da1c2c375871d849a14fa37ec4ab09811bde12682da8dd71b4c385839d0a0a1b32373c0fb154d1b2e19b833d182d006600c85398b0a0a2c2cd4019880e0fb40288017001a14e43758337156600643738de3087a03cc6f886f680330144375833715660cc457a805315a6165c00d800d00321b2c6ef81cf06262b2c1ee81eb15462b6c08982d115891b2e3758053066e) (q (ReplayFast.packedGroup 6 0x278e14d89b492c70a6c4db491781be23fe129825e91fb0efc01448e58af20ab42d64895804a005407948618d6216aa425c6510ce906fe0df81b109a11a9e35386ac907b152c1e5483585460a7c429481b90520a8449247538546218a3a8c6970b211d3634b85948ce712cc339474b8cf61d1e34385308e8b0e8c298473f8aea145c2d5473d895a0d9a39dc73b147d19ce2c084ea8bc7178c339473b8a2e28e239cc5130a3a28ea39bc2a310cd1c7e07080df0ee11c3e289851d12d11c2e1e483f306621252383c3c10ac51bee6a586968dd7038406f875e8dbf0a8c42746dd895a175a36dcc1d15c91b6600a81ce8b7316e41e846d385322422368c29b13d51b3e367829b053e269a367c9030532245a366c09d03491b2e14c89128d7b144451e45ef85f6324a2dfc5ef0b7d1aee328869f194d1ae62898c788d6b01141be46b3839a1352353c69919c11a6e34b8ca68d070a8c43046818ada31fa33eccc30429179634b858e8bab17942ea46779a5e13fa339c82505422482338c1870eb11926487829d104d191e14d875c8c6318c431bc2a3053620f2318c9070c570a7440f460585360a8c41c460390360a7448145ef854621022f2c29f05460a6c41a45e3853e0a8c42845df8ada15cc47e45dd92120a7441045d58b8a16ea2e5c4290826253a2e2c2a1053220522e1c29910f916fe48685bd853a20922ddc817053a23fa2a2c42908561e52000c21b0001148e2bb8d608a4315a46e844c5875a1a0a1f8c16f1b210fbe237871e86d705ac0854359819e3482095c0a702550b8617383e480bf0b8418d83ef06d6019402f850b0a0e0d643a643ef8a0e1d4a1f5c3a109290b8618d82e107130a6c39442e18a160a6c1b5806500be018c1c485010d021924170438b8332371a1c4c4ad0e4d0dbe0d781e086d7142c1b5850d0e710dae286873d1a6212b433e86470dea0d9e0e384c286b334c4340864905f20d9a18dc70f063619f4323850b0a1a1c24383831f895a371218dcd310a161c22170c39f06c90b7e11681e68453008c00881ce83b706bc0f241d58abe13c20c5c5351afe16520b2c2cd1af903f6168802e81f306b40ed40ef85360a643c140e79aca0a6414e884a816711941f0409b866e062a02ac6bd0d960c7a015c02b00a902661db8454812f12ec014407592c60a6c4f140478ada011a02ac0a719e6016a028c0cf197100be05f819d034a093c016c46909e5006e06382730211006629080a10a45001e0038747005a001c028800d866e2dfa003c02d001a0ccc19b80071899005e23583e4801b1bec003c02f002e001c08a8b04800f0dbc0168075000e110421e80990031001e07e836f00ea165c003802f05ea1044016805500a2006c00683130d9e377c6f2843f0da60064238840f07560f243268665093102261d5840e80eb01d41b782df08960b842a285a680eb1b74003802f06de104403a86d30e760fac34f40078112005c089836f0822025c39d869f0cd21a7431f848b08960f4c22483e902b600bc17a802d00aa014c028849508e20e24207858b0692001c5f740978112122c00b811306de03f4016805500a2165c00c847107de1b441de840e8113005c089836f01fa00b400d800d0da602242cb843f088237cc6f24089802e044c369815b06de0304016801b001a1b7403a8313088e0fa407f85ef0c56025c044838908f9025e2b5856f1bbe1b62044c36f002e044c36e8075088e0fa4359815b005e0bd420880c1005a164c34e86950c7e31d436f85af0b560e2c11488e5015e0d2203ac36f082200b400b80d900aa014c6d281651bca0fbc1f884ef0a1e163c34a8c750b561b7a023c5bb0b5500be16f8017005e044c07386d30a8a011c366839f0db61c2c2d34047802e00bc08980e70da6151405b815b005a0cdc16f835900ea00c454f402f805a0cdc1b78047005e2b1416f80970112006c006819f01360c3c18883d90e81026e16f846f00eb169c1b88a94805f011c016833705be0dbc0778075152a02cc1b88199005d01d61b7802d066e0b7c00d800d06222a5405981990a1600ba023c02d066e0dbc00b80fd01b200c41b5809b008e3694562849d00ea0cdc57f874506ba0fbc39b407580de1434641404787b20b7c00d800d01de131416885a70dd6011c2868310808f02b419b8053008e13345698aff15b62b2c1ae807481df0cdc562409b81360dbc01680ef06d5026e04d801b06da0d5a03ac1a9043207ac03a831b0b9603e40ea436b85be0cdc170801b00de16f4006836b061d16f6170801b001a0c3c04b80890b7a320c237819f158916f600d800d061e0b841bc447382b602d4472435199e218641a84189827602a40c44443866631321f5c66909310e66334863086df1a9c01640fd81fa2ba21b5c36b0b4d05966d286d081fb00b419b8c3281330fbc368402d80aa30ac01687510c6d00b600b8637013200b2059c097011200340cf8083093e19da04cc0990b7e045435980fd059a131424e811500aa014c0238beb18b2300c62f8219016633440b28d0e81fb16fc02a805317d631646018c43043202cc0f785c48133015407e809905be1d2a07ec05501fa062e625833d18b103f600d800d0a1a142c188409980aa0c7c168802f9a3a1312016c02d00aa2ed2016c05500a20dbc017802d02b62dea016c637002e047c057802d00aa) (ReplayFast.packedGroup 6 0x392e2c18db7887a166235dc0dd07a112e625c832309e109a61d684170d760f2a07fc26904da058c07f4be7873e0be42988db709810aee15d8d5117cd39266a88d529c8f144c5b38d9106b614c26a8c2a71aa11a2e1c081670d151d0e3a1858e9c430f042054661895a19743308e21098538562898e1505b208f45f3474b8e9613ea722c0451bc5390e26d8c2a9c8319bc32684c904ba0f3a71fc1b903c938f603582330145026622f809899ff0e8c67f43b381820ecc1fa4c95885232526bfcd7f0b2138d608a81131589388669081c103ee083a6a8c23d05a935060de81fe9a47160c71a46398102348a2e2c5091a81124e14f85c48263118c09843778a1638821bac45f1aa10406026810083b30ddc2d2837480b7136c249863903b1000e02d800303ad38ee1258247014538e625c83269c6f0c7457cc05915f138d621f85989c6719bc264430f80860c3a118c2311b192c0e581853696d72d04572811516d538c610a8213048e07fa717c06700da0dea716cccb06e538ae082840b190e1022714c105050d389e25a8303099d00060558000985330a426b46d5886610e436a44e789ce158a712c1991a491e6615587989c4716242784e21896e072c26841bf837e07fa70fc2e500a938762818c5e9c3702343664a0f82ae054c0648d789347268c50742f3877e0bca70ccbd5161207b45f94c318426085412481fe938f0a6c4e34b5996b22af46188a969c2f220c17b88809c230a6c4e247078b0e1c1a045c16d011606926f1c06d1c2126a614d89a898b7156462d41318262378a6dfc44b1b7d385615382ba82e305c40854e1388d23522708c2e70051271e219842d138d3826126821492c70a3c37b4235849a083c16c823503fd1b2e4b1829f0d9537a61da8448990f0e4c1944c5f8ace37b24d1c9f10552268a5e1c463178514ee0fc853a97870f140988acd177b317c22c4acd88c637a422a83570262321a097c12f08a9263e2c48e0b0ac5261e4c3898e912f227445882a911791836704860d112d2b1e5668ac717862ef23edc4330fb5383e49c829b138d383606985628117023404582bc9c1709547054ad7877a37a2566cacd15ad382e12b80288a7b14ac29e4e09855a0abc44f49b597f6311c14b8b90931f26d4157898e987b0e7424c4c29861e12d42684a31987a30a421a8a30984f30bc613833715c92b0e5618920959b07c40f58acc9c0f0e741a44e0595d22ffc0f78be29c0711b4637802901d20f826e8cdd11c030a6414f887c9bff0a6c4584dd19ba221fa6fecda7117928e651c89429bf337e44e74bd985521ed256bcbd917862b5a6fdc25905d1369e14c88b093c7010c0794925924a0a7c14c8910924b278c49249a78102369a4c5c9a7055e262a4c3c2ad0556261a6fcc29b1289258e4b189269bef11a43524df5819603342b14df382de12226f8c16d0579348e2378d229bd3118c2294de58192054a4e0c29b1381378e1e284549bbf0a6c4f74dd3921e0a6449148af853622ba6e8c29b113d1a9e1ce893089c31a9c27042d3851e0b4a6e0c4690b4d36ae2898c98945b28b42178daa9b5b10b421c87ca945b28b421187d69b5710543f14da983ee0d2c2804d9585ca0caa6c8c4ad09f5361607d8b6a9b0316242764d7d8a2636046534d7b8a2614ca6b7c28d0b351d1e3378746994b144c6524cdf8aee337c2d54d6588e20e2a6b1c46d07c135862c38563012f12e404b4be985ea2fa269ec2ff07c9337e66f83f498fb1a9c5f5435186a2130a345c21b0172186a1a8c65d0d15085e10b83508c53163c63e8da088fb36b43424085810a18a423e4d33887a350a5f0c46f17611b162368be0892f15dc28986c5092d34be504829f12c9348625684fc9a3b1c3c288896c9a1f0a7c5034cff9b821d1a679c4af0afa144426fc1d309bd190633a86410691335e1cf836299a308ec002418b8482062a666c0d30219330e2898be699730d2c17a83729943109c69e8c92993f166c2068583088931e601f815498cf144c4724c5f87220d5a62ec2f71925316e1de8bce98af12cc269426b84a609aa62ac3a11893144c2984c438026009c1874c418ace12cc6b74c3d885e30a261acc3512b6109c4a14c35886610b449c4c298fd6109c3eb4c258722122260ec43508361e22608c44907bd300e2898046829f021c04881a5029d1f6e21c84210fb530060a88155017606925f8c5671b512fae28984e095372a6c6534be987560f7a5f3cd8119c12f861da843d07bd2f7e28b8530979f13c42768395872a0c9a5e5c5090d6d2ece2848c80934315b42b989a0976314143524bab873a12525c5cc7d0b1d2df622f83b707be35341738dda96f3161c2b14b77808a01041f24b718a0614da5b6c5071a652d9e6c28dc896bf0bec6e58b559b5619d25a5c0df07952d2617e8d4a963f03743cb4abf957e19d2583c4750b552c0e67f853e8e1719a432d86510aee0eb423a870a95ff02740ce4afb853e2082561cac3124d2bde287853a95e712bc28e84fa95db0eac1e54ad9807a020a561c51d123d2afe32883d08d37352c34d4ab1838e358a54fc1c7100d2a1e17e8c90871f0bb41c78356906b20d4151829b0dc520d6370829d0dfd206e41a881a85c301b401480ed05c129f621984390fcd28fe1d18498947b0a6c4d9490b8532242a51dc9070532246a51cc29b1399)))) (q (q (ReplayFast.packedGroup 6 0xc5c339895e87570eac49083cb0b7d297e2b388618a1617f622e85a6879711a473343ab8586178c23484a084d3393416d414183162232094c129127e15a4232804712de0e7c2cf892e8253011c4b781290942119c1cf892e82531e444b9841110c224bc23384a502fa09a44a5843f12e215b42c786970bfa19340948a5b104904a606e83cb07a20eac17a850d08aa0df4094806f028109a62338a5f104a1434352826912e1297e23384a514b706646754861808e0e7c4b7426992e6037413444dd89ba357c260469b884a3612023cceb0b7e011c1c5464b85fa2a1c1cbc84b098108c602c888c808f141c29b839712e211c4287845d0462104402389728463141c38687110462129a1cbcd230a0e11c44a5869b088224fc1cb853712e6143c430864b0bde324c4af82f5150521862bb8d668cb315dc1d683f30cb621821cbc94b0d36110449f83ad082211c44b3857b063a32b432b86590c9a197c1cb8b710bde257a1cbc9670a0e143c26e839712bd137625584dc872f2dc41cb8b028d37341c4b3894b063a353c446879108462be2243c42d0d3507260e48a5f0a3a298a0e4c5130a2e296a055ca6114ce1444532403383d606a40558033039104be243812e8e8f144c3a38dc888fb11f42984dad884236b2118c2310a7d378623583de9bbf0f7457f4dcd808639d25bcc4b316f1069605f81a48c1f39cc688440580860f7464780f285d71104206410989560c1a00dc3b51a860f7c0218311004a0bac1728405081605e4084801b0a4107ce30781f28c4b189412f4263883a098a690c3fd02e1337e1cb852697330a6c4564b958536229a5c9cddf12e91da61fe8e52826704cc0ba84528c6b1da431a88c295ff010c44a8312927b344419347d1811a2bfa31ac2f70c691da617d863483471da40d180dd01c21e3a0d1c7d101b624f2048c5131a41021e0438091034523f606688fc9577141c36040838076020a55ccd1106552ade55b8ab9157607b45cc4ab983e207ac55c4ab7972a2adc0f78b9287db15dc5838cdf0a461ac408983ec97ef0e842984bf58cde187c6e684c297af2fd45eb81ed16192e266f08bee8e3b141c38e430785fa130200bc307002d0a5e6098bf7052e2e2274cc54307953a5e02c8ae89d2b143410a4e9388ca129a748c5070a7d3a3e012801501d9362e06e80df103d218e43180dd01be209a431c86301b625025b5c06d0722362a43cc87901b625d2592c19f017e0b52090cb69167e0454571411796d6045c5928121154d045e08e8117152d3a3614d87a4850b15642b082849d170ed45554c1188da3042744c54f0b4d38360bd8488934f14344d345d18702059c2e849a381e22d623bdc77b13460ab415787a29a1b02dc68644e994622d02273c35708c21152272c4e509d2158a271c4e309cd35de23283e497b303447064bcd82f2042a2e9cddd0ba635da03cc07902ad28c651887cd885a10e421987cc945f10c421b8a2e87ff0ffc1fb856293471dec5ec87be8ef71dec3d04987930e268a4c6c98d055e26aa58fc71f0fb12a162c58408825f118c09740ef81de1e8c14f878092ff037c49648a98b4615942b484a50895217e14f88889047222c14d88a884932a34124833d14d509261248a890f372a1401f86928493141c2d185670ad20924542830d0f360de410982e70626004c0ff479b8b46159c2b4830d008a0de417383128f332f345f181ed15d11da63b4885f01be208a3bdc7990f351c7e38f8b1f10551d5e3bd875690170aac156897e8ef71dec0c38181100d1dee45b817f10151d5e3bd877703061d5a743c33706622bd2742c3b516f13a0e049808700ce01ac12782109d030e8424c4e7f875a105c1e54e7d8a1239f233fc06700d219fa73ec46b060a38ba640c50d190139ee2ad855f09d539e608a8b389cef073c10646e58dca0a8c38c41d58ab6075273ac3dd062539ce013802504b139c628484ce9cdf141c3524b8b971637226dec37d06f20bd41a58dbc9a93142c6a446b38a160c2c3594e6d842602f40414e6b85fa3722544ca6b1cd62a32432c337067a21923bfc77f0f3a03843ad486590ca2a22735c337151139a614f87bc9ccf06642514865950a011434941d78432075a349c5670ad21a4a3e5c86501be20a2118c2310a6d1d963c4876501c21f2a2bec5890511137e2be84de9ccb2f8c5b782651825398e11e86609a2b15a468a4bdd87f632125e3c29b0f1517966a585e48d53004c3544bc18a1608523d5c78b05361eaa555c46b060a0f7a118c39704611a6e17b869a8daf013c36b8aca809f013c0f781ed178d013e5e081f117b90126024804b009e2aaa0c6c49103191b062b486c09cbb15b45b34b859b9610b45c54b0f9b4a119421d860980860f7a27ec51309f9181e72e8b85161d0726304860b0c0e18740e44e618a12135a72fc46d07c9397609d8b0e846f08dc0ff4b1188821662587cb11026e2c3a5c2c139170935fe6bf853484fb079c0f1827d0371396e01083109cb306d46934e5788ca345a096c0c502592d365a883371699395611285d09bf700446fd4e5382f2043a6fdc025062108ce01380251bf506de0db823303c13006600838382d605420b8c0cf02e109b61c68383092903fe283820e801709b407f804b0015146628c84770b553946063810c9c9f08ec0f3417782ee043a726c23d0a69) (ReplayFast.packedGroup 6 0xef40974c79876e117c32b80c908b115863048028881f33a402342818ac20a042074489891205d422c4c7796d204645714c7189de13b41c98e38925f083c49782108c1318241f04c6f869616f201cc4750071316e4b28c3185362792240c481071507760ee8e22985b0a84151891c97870efc5e14c1b80f60c4260ac0d91cbd14fe1478c368a0b141429f4c0188ca37523c8c43b0f212c7620882309637118c6aa4b0f810211bc0a9436183820d82581c51316050d8617a8d8686bf2c3c1f0435d82d6043a0cec08f013e06721adc35f06c20d741ad8b1886c330641b08b1a86bf2c74616835f18352fc61f28de911c92f66119831096fb2df42de4bcb82e230024a5ce731279064604e8190800f001c4a543c5800e0f1206bc00701ad0fce00383f2879b001c1e64b6b800e2daa47ec00711f9025e00380969787001c6b04b9b800e39124c7c007131d2e5e0038d3896e3001c71d4b61800e378a5aac0071c052d260038e0a85c3001c1704b31800e363258fc0071a55028e00380a28053001c0144b0f800e31ba0c8c007013e0642183c547060d150e17e83b30a82150c5aa84c08e9b10c43a64b078a1a02041094b038b6e398c2994af98536011a3a6cb490e992b9e17f8de0959f07746c04abf818e042a557cbd902152a1e22e8bf094df2af4573849115c5299e20c8c9094cb117c6a34a5b972e2b140f68b9a945b142c68a499781023a521ccc50b1bed0b261cc82c892e70f744f1497183e22b3a4b7c04318f1259e04d8443960a110c62c495f8abe156c2b084f119a239ea04dc09b1d0e2bf23a4c509060a11ac3a445158a2a0e6c29848e588da0f9a268c8e50a6106be25b81af09a1255e3e9820c91cf1444473494b8ac60f161e283c30051035e2ae80d680e700c409c8072927f193474c492f807a073a490c29d053620a2486c3dd01e107ee0d6821f03f5240e73c8adc91ef266418e899691cb0d6c27d455798e231dc47241a78aae069a025c04b009a2d82446cc3b1c862f8a0e4c8630eda03843c940ab839202aa43cc2fd157e0c1a433c55b0abe13b2412c4ab1b891716555855d0b891f5e3eb8435085e24e23ebc78b084e1e1a3e5c3a10a69003e0078e5a83c7078c6c9822d04191c7e38f8b1f10ce036c4a24557990e155a37dc7cb0df61e023e5c0db01ba240a3c8c3b51ab11da63b487cb01ba036c4a147698fae1dbc070879481af035c04b474f90f21fea388cb311c6a2d72386cc0d17fa14bc60a470b84e6102a37dc6fb1072037c3ae46fb81c2036c3d3468984de0ae232dc55b0aaa15846a046498c920a6c15188428caf04cc22c4415882a1c2a32ac577160d18f62b48e848af7008c2bd456b8aba15aa000c161000117962358d3c81ff093407f44b98b0e12e2029c0531c7917862838e088b7b117c69b45b3876a2c3a11ac507046916be2838c3080b7089c02d457b80222f0a2b5c3c318b513166d68a2c87eb0b9417783e487e7010465143cd81d603a404b43cb8472079a1d9c2fd085217921d5c6fb0b290d1e21e801b03750cbe23a8dea84d3141c68a41419a820832094c5b30bb103960d8823681a716043398cc70e6608ec1b74039875a15c42148593192a1a5c34a869f0c9a19543348e7f19220fd41d984950072056c08980e5016e17846824047808e034c4b74047808e255c1d187911bde2232069c71d19d503460ef8cde808f011c06988f70bc605044b88791008e04a41458ca91b5e127422080d11345034e0a0897101a6348c4a540d387d203444468047104a05044b8812908e21e4426280fb127e11045574047808e25bc446814112e2296c23484a70822110421f8791127e252c068805901a60d1c19788f704d22484120853484d30a2c134432f81f62dfa069c973028225c421f894b0aee22343c8805901a204a423880d30cb61ac42d782a719de248419788f701f62aca069c04712de05044b8839f125e25cc21f894b0aee110449f83ad0f221044094847107e60fd419880fb11ee034c2d782a7065e2484155890c865f0a2c69f40d3828225c421f894b088224fc1d6841114b61aac32683cd01b235a2068c12902f2042c06880d3028225c40948179075624fc4a58565065e15042b5857b0ac6259c259895f05f60e5c2f7432f8b7e04a40bc83cb0b7a043c0a08971025205e41d5893f129631043c8810b12ce1064012832f1c6e22322dec469025212746908cfd018e05421e5c94b028225c40948179075624fc1d680f70aca11c44af83cb08221da41fa85850cae158c17d866f0e9d0f2e0948179021e05046e789708757110408580c701a602ca0a0c14112e508c62348c9c828304a4238870d0e22171c153890d055624842de819905b205042418e3a82831204094c88d14be257c094804712de25cc1d58411046225c4653869d0b6e14d411e863f028224843c88689125e119c2868c7b0ad218f40cc83ca8d13104417c8059069118f64128791025215a449f80f101ba29ba0a0c04712de08c44b88129075610440a043cb8102283c10a4231875610fc4a58441127e10443c88129079608c41a3c6870c9a317449786890c7a0d241a382f505f60c744af8bcb12cd0f2e023896f075610fc4a58441127e10443c8812912e60f2c31d864d18ba24bc531c46714c3143435243cb8a62143c28b8967111a01641a4834705f6)) (q (ReplayFast.packedGroup 6 0x1e0e4818b628ef7112c5188c368e430fec1c785bc833f31940cf8bfa8e232edc19b8bb48e0f1c4408f811916550cfe3838bc300510cee390877b067e0cec582477b95ea0d0462647778eee0e741d188c68eef235c3aac39f11811c8e5d78af502322dd2390cc4f18d20cf458447039c6a2aca380cab304ca2b4a19ac335184d1bae37587e9073e1f0a377c04506211bae1ce83a30f8d0ce63ed83388c3b2ee45848119170117066718d7505b109161228721159207bc5e2424597b625c45df421980860c4a0cfc4f918d902c6046809d033d000e0588219048a18742e0860b00051b9e1c9860088fb30cc574833d1841108e289847c86730ce421a841b0fc50ce63f5842314890cd619c8ae3066a2b8219cc3390ea91b7e574869b98660cdc6154671873a28a232fc5110ff918460508cd2827f04fc1b445d1972e2d2429045b9861603ac532455b887210843ee45578cde19ec6e48cb91b210b9e1db81d105ce1162115cd71012e263a0d8c997160e08ac6a04131932e36e41f789a7036204c45cd45358a8e0f3a183c3071c8109b61d08bf71d020fac29a826d043a057465a454d80d6019c10944f5895a2d9c2ad8da08927142c360441d8536269220bc50b18bd0ac620b8937083a24e2152c5131b65097625684c117d215320fac25d1b4107461db8bbd0131062e17a80d911c904a60778439081e04a40c5829f053223aa0c5c12911da0a6c4bd4129831604a43d1418b892604a43bb416b80b22a5a094c12902d6062c2ab829f0f2d062e094816b0f7e1dec35c416b8252124c3dd4129854a0ac42ab81290ce215cc2c7869d0b6e197c6d3824119e6062c299850f053e15cc2c78da704821a5463a869d0c22319c259816b0b0e01641cf81f5126a07441f784f505ea0c5c391416b8b1a0a444a8844702d50ac615284931a310a962dc869b026a15cc2c7869518ea1a742db870310fe1c0449386b90a2635f45f582af056214c412185d105491a6e2dc8493124516e624986710a1604a42b9858f0d2e187c51e869b0ae6037c2dc88ff05ea070426b469b93fa262c35c42b380b22b92094c4930ce204a434d82b3053e062c1cf86f111dd0ace34d82b3025216341488493053e25dc15680590dd62b744a681770dcd1a6e09484930dbe155c6d342b3825219c434d8e0103161bc414f83a3073e24aa094c4931a5604d42b9858f0d2a31d434e85b70dde1e0c3808703124e145435c8d7d05620acc157824302511e0e14d84930ce234ac2b9858f0d3a16dc4db85130a620e7c4d286f1860a0fba377c6ef0de2218c45e469b892634aa338c69b0f061f7c2b9858f0d2e19bc33847838d36124c3bbc777053e0a8464947778b1a0a4474b8cc68d3722cc34d8493053e23d234dc7770ae6163c34b867b0d351dde2b9858f092622cc34b866f053e0c7c47746df853e223a338c7770f6e1cf43c144938dbe19c424946eb88762b92338ca870342163414886eb053e19c45d246eb8b1a0a446638a9f1235039e37580e69237068440b891b0f0606046f34a9f85463a5c3af46df9c3a124a2ddc3ef16c2269a249c4930b761b4c14f85ba892716ec24985bb0ae609a414f858f0d2e19bc33d8b848b7722cc2b9858f0d2e19bc36f8da10b760a8c54f48b3916624225c5c0591c0d22ce2b9858f0d2e19bc33d84ad1b4237240e082f5103e15cc25688b30bae0c7c48a48b3863e22ca431c5131afa1ae45f5868b8d1614c20e4c1c910c61f5250ac3a314291b7e36f891c96831f4458f469b8c5212b45c5855b83820bd440f4383821e35b4728838282d71a6c0878e5102d62d022a1c4b319390a062ad8280815b10a42a14073815a01ca0c6c0b703192b3e25d8ace8af700942bd44b5896a2e8a2f2c3b90bc9052e0a583db01e133b610a8ced042500ce10c8032868f160c1a34d0d82ba34320c6c15d03192e162568dc91b420c7c5c282f5038224a440fcb071b5218e2338c2a10ce2207a649c817104e155c41548f592ca23d44b08557123931e66108c2b066230ca477c931122a23bc2ab89348f471e8c3efc2a105321d723d1c75f053a1e8a277c43908421f7a1bec07f00860df207acc7906ae027c07a8c92846f08dc2774d5999c22c0c34e4d5585f60be43e043d78ac60ba41eb830e9a8f10b421c87d89a7b0bec17c89b89a73070431449cb92820a6c4e54d37833211a46f28e248f771eec14f87929a57346451eca3d1245346614c8dd6921324244d68d0585362472675c5130ca9155e289855698cf011c48f8c6712d93256087817702d60b5a616c8870852220a20bc429082e251a529c51314a52bee5b1811d15b9213e6168afb109d2b664a984291275242e485891e935f0a6c14f89ae945f141c56c80fe92bf15544af49fb945e32524e2c9fb05522712600c2fd13f511fe23f8c009853142c6144cdf95b2083a614c997042a01ec61440bb81760842637c47118dd33462868d18930b0a6c4c24cc790fe0a8c403465788ba195a656c2f71439203644482a310192d561818b5497470c047384871854621c241ec3c11745164e2c986970c9a187c41e825e99530a6c4514b999732223a651c08d1a51077e0ef852693532e8c0764919935224625d1c58b1c552b6656c821096832b945a0811f1745327625a81a692130a6414f8908992b1f9c21487ce992702641c88c78825f) (q (ReplayFast.packedGroup 6 0xc4a243c5d5090e1e861d982ba890f16fc670869d090e1434581864919c216fc243850d0c061a7239ec29b10851c1663f83510ae610dc3d046f788ea0faa2eec0250bb9121e37b8705090d1bde37b87058e0a0a8c382829d0df6070439e876798fe12b4023473d8ae623aa382c6fb03821c144c6882c8e0b204c2b986fb0382262a041c08319d90f3e17e83ce8df703fc2ea46f58c8e1e02379c78d05461d9a36ec7c505ee1f3a173c45f05cd074622f81d08d17009441e466187722b9a2eec021178510c61268a2e865f15dc1974425826a1bea1d5c19b0bf10c7e18f85dc84870a7440041c5854622ca07fc1c5037e03fc1218c31049737fc0e3829b049627742568351086e1ed2121c0ff038a37fc1d581c5048603fc0e3829b04961ed42568caf06a203646d2842513a90eae218824301fe0714708829b139e0bf458e83aa886303fc0e283b385460d8e14d8846848703fc0e281bf186103fe0e282c3037e338434b866f01fe090c1b1843107661a2c122cce10d3a16dc34b866f048a315466e81c709922fd417a80d914c90ece1d9843199c21a5c337829b114a1cf44ec436399ea0d8c670869d0b6e0a6c4a443b39382338434f86690d3a18fc34b86330cde0d0a1b1c29b1379090e07f843119c21a5c33781c5037e066414d82430766071c1b186f2876722ac70a88ac8487278470a89de81ff10c413480ff086207141218ce10d2e19bc2b682450de61982122cce10d2e15b4183829b07661b744e440ff886209a421881c5048603fc12681bf0b1a27ec5ca87d3048910c621881c5037e0c7c670869f0cd21a7431f86970c6619bc151829b0c620d0c41b466185360eca218cce10d2e19bc0e282c3037e10c418f86610d171a2c379c29b038e36844df468b99c21a5463a869d0b6e15b446388c50dea1bcc6a98cc318fa144c345466199c21a742db86970cf615b415186610e0a391c40747058cde071c4c446618ada204436e8874860f19bc183448785360a8c41b4431838a141c24386611cae15b474688d70862037c14d8593038e2282330c487038a141c72b86050e9a191e1518646890f07140df831f85360a8c41f41c5838a06fc4b28935063e25743cb84371402165218fc487038a06fc4b28935008e1e5c3a68945063e15c44a8843b0461121e0e282bb857620aa18fc2f916cd0aee14e8912838b0aec670869d0b6e121c0e28047063e24ac47a8930863f338434b866f063d071615d8ce10d2e19bc4d482bb038a066424387eb1261121e15d8661008d090e1268cd9054e35942e341c599c21a5463a86970cf619bc2b68487008e368433089ed11021c1440c892b1262071414e8c7d0122330c28c82428cc3338434e85070c07093457b8660848711e41218216848b112c122448799c21a742db86970cde121c02384ad1b921bdc33d864909a3144c26844878a0e395c37b84870c051bde40c829d12010aee0df8ce10d3a16dc15d892d0dee280c5088953008e315449d4a11837e06640238e1512772aec4b046f7837e24b4670869d0c7e24ec37b895315b222243c6896385ee2e2a37bca03037e338434b864d03321bdc4b087eb9c2a011a37bc199037e24b449d8889049a34d437b830d085a09dc13a878d05ee016455b87eb07a10aee0df82bb125925264eb8c5513bd0aee15d8ce10d3a16dc0df8953140625244b08c55008d2526670869518ea163412680ff12e20a9c16085c7196211c458d8948857706fc501896312c20aec0234963833216344b14a03837e17721a1c8250685280634b89ed8cde26a618f8046931f145c6d9498d8ae6262e2c8869706c70be4719434388662eac1ce82f9063e11d41b182dd0685262617c84c8860f0bf4183497d85f624a24bdc433175525c614782d48ef70a3c3bd423983ce08e416a4939808e071c47049039b360edc4c741bf882e06fa436c2991229020e01d80828fcb108421c87e4837f06fc2ea45d18a2e21da185c30b060617420dfc417037d092e4f68046837f21b4285824b048e135c69481bf042503d607a8a6490db240c516886c92370ed46a186091d1e26a2481cc2910db142c10784d706ee21b247ec6b316a923d6289874491df142c70942bb8b1a144c14782ba91cb142c26b48d7853626e23c0c781053a1d62416c2a3053620b2460c801117b0a7443e48b385362012447c5670a16356a07ace8f01e921661ce8858811b302c606833715b9020e3ed8083011a07fa436ce31194607fa321c643199e07ea380c70115dd218e0da8d1a8767228c45283b31141035e2af80d690af0e7c50a43158a1e0c52429c3a3073e215a405cb2915591ff635482e90979102601488fd018e10223f5c11315511ef6110821f17c90aa6154880b131906060c087bd030e21b23f4cb4d15451ef63de818110a508de3e982368fc72bbc61f833d188907a605081e88edf0be439147078ff21fec28987fe8307060c3b747038e0e1c0c55147df95de2ea408f8b448e77362429b47398e720abc15689a48e7325f4155898887e301c41f846bd8d7a1ce439d42a993ba280c154899c811f023404785288d7b290c35e8a408fb739b410747c78f8e28d417b82fb14351f1e17c82fb14211f0e57d8c0e830306040bf8a0083071fac0c187bc8f7f144452947bb95d22e9408c8b6e80b731ac5f78c6300b631623d1cd110815) (ReplayFast.packedGroup 6 0x241c4ee89d713760be40e38e33053e1a1c4d586d10e3a276a368c2a513b118de20b86368d83241c36080e50c6d1b0614f89aa84730b7c11c45339a3a14ca35fc3b708be11641b682e68d1f05145a0468181ce205a2c7c20902a50ea66d08ce4842f0a8c09f41ab8ada163c34a8c750a321a5c33d866f1b4220340488beb1afa354c1d481ab052a11e410b44d1853604fa250c7e70fba1f143f686f70fdd0b662ca86970cde06be4908da0827f1a043c9813f0f2a128416c413f835e160c6db813e835f1a043c981af073e1e14250ccd1027d06be3cb8789027e1a043c9868f0f1a12840d7878b09a21e3a347c0470d021e4c3cb87890aee04fc28984ad1b5631bc3a544d1983a20da09fc13f0f1a1e1c268878505fa1a043c9830d073e313209fc4d10f0a1a043c9868f0f2e03bc35f813f0f1d1afe268868f0a722022347c79509a21a0416c879289a313443c3868f0f1a1afc531878a8d7f1a043c987970a0a33fa268c79509a21e34347c6630f011a0634087810f2a3874268878c8d03159434085031bda1e02340c78d0f0213443ca867388c639ba0d7ca5f035e1e4c5418d07088a17f61ec8d48835f1e243c581af0f0a30741ce87970ce614162898046835f12d428487330d7e06bc11d44a18882348c2508d070f1d12863c4857708ca20b423884a089a303bc02384ad09a21e4c3cb8681049a070428280fe89a31e5c02384ad0ada33846ac8b670d2e1a74286867b0b6e13443c2413f8aca263c343868f0cde18cc33488250f1a142c2fe850b0f16105c36087590f0e1f5c09f42d98da21a742db82d88da333843cb42d98f0a011c152879682ef0d740bb82d88cc31b4402345dd83460c743b2457b96262c540f68a948ac3119421d84a68a57024c04a852a896f159c5bc44978cc21582214c46f0a1a12da1c7c41f08ea125a1a1c0dd01b623c201cc8cb0ace00e44308958807300e4487413f85ee0e7409f8c3c80730d0c4a084291196230c0df848b0b2a1a5c33d8713039607341e280470ace163414c829d0c9215ec48989770072253446a847115ae0d2c1c78af312d217746df8e7291ab0d0c4a084290b2a1a7c33488c3175624c2465c9610686250421685950d2e19bc6e58046886f0aac48743438c920d0c51689608687232c4ac88c312621e4c21b85950d2e1a7434f866f0c6618fc334834312ed23465b380469197232c21c87929197223c6e989770ada258446180ff1a72011a461c64912ee338434b867b0cde15b4023866309ea2582406c51315350dae1b588e29013142c069c6b70e66034c02288e88b97261c5ce436b8a2e144c47040cf819e0daa158c2b10b951df6225846d17e1033607880ed019a0f7a2b5c0c712e512de0408dbc8613006461d40e5849a03945b64301988612da072c99701ca36e20d7c5090b0a159435b84b306120c042b18007035e15aa3bcc5810b0e111a356c8091106036c3bc469996662a8c0f68b348cc7159c5d94415882a279a29ac4c70ca214d220ac29b12d5098e40688db11aa2344131866318ea1a62131c8db11aa234420a82630d3333ac46c426391ba234446a86ad0d32098a20ac8db11aa234423a841511860fac20f877c882b2354468841511961ac62868d14882b237c20a88d90d6233ac5f088da8d1b2fb460281ef160119ce23a868d0ca9104e20c84130f1513a622584e886df11b41a3423b896616045e7836f014208ec19386729243070407f43678a920d9a0a7c0a10c01021e0a78086922707340e580288eeb0a342c282928e231c4456247738eea0a6c3b941eb915e22420ebc563036a03545cd4033835200cc0f581d69217011401f8cec848b365c122411b82360474562489798a230fc2d48c5287db104c23a83ad07d91b364a583268a53159c485408f80e2023c36685288c1b183444b48c5918a24f2467c0a11a01211e0ab884702a922e60d2809d017d1fae3f588b89133226407d88ce817f02fc127490b8a1231ea475cb2f158204545ad48d7860a3982463cd9508f923161c984a4916b12dc2858cec91672c9416b44b78a1612dc0e584d4817702ec66f48ad88c22982423c16903491dee2c5877a908b10ec745483d85de114a41bc4750e7f12546ae873e905b145c64c430186020c245a448118a2e295a3f5c2fb11691f4e74783f48ef7095c7144285820e05bc1428d448ecf11b4075896f1cbd1be621786f88e0b248448882a310891ad61ce8ca08b97256c2e589428ce328643388a4c8c5306f43ed45df80d201ac0338d990425155e28985568a83062c094407d88de01f435a40a98152340a243c9af12150fce2898d530aae1aaa105ccbf05ad062e243818b08de082c2b4859e87172fd40e38cda84970c9c1c9838a848b1b641f9420b8b1a1dec243818b07160664237808102a614342288c82831703fc0e0848704161044122824b0462177c2a085910d2e2fd40c58e328bbf31fc2b685730e0a2672125c2450416271c10584110462121a122c0ff0382177c3b3420b81fe070438e820b0b2a1a5c3378da10c520a6c4df824b13b209144f446d9804e1b62105c62901fe121c0e085950d2e2fd406c8e25041634542c6848701fe0664234828f141e0814439462981fe07042ef8629008d064633c8a0e80a333e4028815082eb05d40c847cf994e1a5463a856d1aa635446be431380fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc0768c89020e0fd40b68cb7091d060e28383430afe334416a820701fe060a16acd9b04aa06540c7834304ae00a416a82b701460c8436f43438afe097412a82571b3600a4668827105a21b6407f86d703d509fe12a858b076a15a468a892f0162350212ec50b1b36095c12a8e27005108ee02080eb043106ee2c583b5087a1c2c0dd42198df61c12083c10704fe09cc45941838ce230ca0c0c0ff049a19c45e98b0517de2d4461981ed05a21dcc08f8bb680131344004411b8302060a00ec90d003a1a2c2c58011020a388434983c104ae162c25b8e58803b00941a182191bf637340088569020a162c710846b12360d34012801d004610241e0825709ca0a240bd823b04ba08bc08d425d820a162c12b85691c420f04235891b09ca0a241a6825d02371b5c08d877284770b34149823b0341097616582bc8237187408d825c869b0f0412b84e50ef50d0e2b3810504ae162c078890d060a150c1eb433b85261b7a173c04705361caa171ce69027d0b6633185d484c733dc16d425f990203c212ecab302462d7212dc2f70df108860268e54843f1dfc1a1882f01be204a10bc1c705fa097c31086230cba14d20f4c59d0b3216040f441fd827e07ee14d80cc83d301546ca833a835b08a46bc41ab84c6237a0cfc32b065a009c0f4416181ba04fa09cc41f065d04c63e98326811b261c046412b9b5a13bc09584111b3635341ba82f505ce03243f2856d16ce156c3c08303122504ae2778dad08220edc1ba8aab05ea1f9472e855a81df1b5c072c7030ee5030e0a180f0814f074c4c8407388361a3a030cda1008d017632581450339007e61b83e904c201a4035806700da2e445fd8b2300ba2e0413d827717e6311c4da81ad02c2007c5a980c3027207f4030819f0bee182c29584d901f1007e61b83e900ba2e04139806b17f609ec13b87bd00d226d400e801f04c201cc6458d7908da0ed429083df0996349a039cbf317aa386430a8d7280bb01ac5fd80691722007461b82611bba03142f386130bea01cc5a9805d04ea311c4da8d0b044235cc09a85ed17a901760348b911bba179c2e4861302be03140368c6500ce2c8c0358bfb00ba2fcc10f8b0903f6029c095834d19a901ce1308069172237742f385c900da31940338b2300e631a2066c0ef0dea033431b87b50f5e04c40d587b101ca1e92098c1310f5a033431b87b508520b62098c0cd0c6e04c43da86f505b21eba098c663042d026e17a809a819b03bc00480cd0822110421f87a70f520eb409f87af16be0f9c3d640cd84621bd2042c3050e92171402080cc801304c434a8c750d3a16dc34b867b04b61ec404287a90f661ed42b686c70d8610843d78beb1aa60a9428a880d1afa11ec1d3821b0bb2176c30c864504ba0d3c00482e319e213f212ec6c702621a742db825b0f621ebc28a87b50d2a31d43d9856d1aa602143d484211afa086c5f5847b0d8620341d385d90c32144c34b867b09f613fc2588cf084b71c740774085810a1e943da81310d3a16dc12d87b1054a1eba12dc25b0f5a387410bc2170eb904c63da8ce10f6502163d7825b0f5a1ecc3da81310c6e2a1c3d8825d0f4e0fa436386c3085a203460186b91afa0e9c1cd81670436021212ec25b0f5a1ecc3da88450c6e04c43d7425b8dea1ecc3da813f19c21a5c33786950ada12343d283070f4e11b43d783a90356096c31b843b04b912363d987b519c21a5c33d866f0ada13d43d743e791de191a16cc7a5035704c43d9813f03561ec42898c550d0e1a143378c750caa105c3d487ad095a130418382f50d8a1e9a0d5c1310ce61eca098c3e70cf619bc2b681311b42070437a84f501fe03ba098c1ab0dea387409841ab827e0a6c3d641318ea2338434e86950b6e31d43648cc318aa2fac11e847103561f1409886f283571d443648ce10d3a16dc34a8c75198615b428985ad058a2fac298848d03562c0c28682d88d931d4409f856d0fda12b42eb877283571edc36481aa8ea304fc3a8829b0f611d4609f8ce10d3a16dc62a829b05461d7433187a487cf15b43a840cd819a0f9a3b1c2a30ec51e062e281be8def090466146ad8d5a037406f88008d6b217417c82fb1aaa215406d89288d1f0e8c41b44d5945a142c6bc89e309a909ae2b9826a8c9705a4347428585ee1ad20b6c16d0509077625d81dc825b057c096462b807225d225ac43512c50efe1df87a283df15a4481400383de000a11dc5851621034e11d84b50a16389c069457f851606ea209c301053618da1f9c3cb17c50c0651d83010e3a2562180c04712ba144c1808953095a0fcc5f3892a87e7257418086f712a50c061808a3b0a72256c296862a86030c044ad88f312ba144c6d1863686030fcc4a9850b082622b444380d312aa0fcc4a98413115a0c0470788f303a6079420b813f01e2362c59a441387e6124c4a943f391e628ec0c5895b0f02251c209895d0afe0fcc49584ad0a262f9a1f9c50d08d6257431b82af07e5104e4a38413115a24aa209ce0f095a104c32547819476062c4ad84bf115a24ac1cf82f91c961df61868c4c8ecb04545bf462b8c6e18ac4ae8ce10d3a16dc4ac866312560a9402347598e0609dc3ef47138efa0682368cb51067a2d1a1b5c8e306d6239a360c059154518de3608637120d1b0636889d70d82276c4ec89dd0def10a431846d1914a) (ReplayFast.packedGroup 6 0x392c007828f08da15a43a0846d002e0ed401981550102007c1fa86de802f09a40208e4b001e00a414881290572261c56e8c0f002e1fe43fd87ff0f3e0d0402140178572261c6078add0f86048c65e801680530ed402085cd1c3e0ed4019876701d201046cd80290b9a01a40c78b0f00a901a61da80330ece03a40208d9b005217340e883530d7e02045b8801a80ab0ddc35440438af2108a020c3dd1c9601da019c46d008200cc0a380e901d601a400783b50ad2010c02a8587012e18f412c81b3037a06c4109850b17b211f203fc1291249015602a8077808611f202ac03301d60f7403b805519960b944d3831080ef00cc1ee800f06b201a42a1837711f9010e007828e80672aec0418da500ee17942368027008634cc00783590ad202bc0c7814500fe091c01980fd03c21e643bb40af8e061bac0194083876a397c03b83030db101de02183b51cbe358c2368d33001e01a42b486b100ee020c18880af1226132c06a828f07fe1b7a057c50b1782083c0a282c105a5023640588ea8107003c02186b100ee0ed42368d3300f62ddc03fc20d058225c203bc3b51cbe11b46998da5001e15a43a083110d522ddc67181808087003c1ac8043001e04a42368d331b4a261c51680770a1a02046b488471c3619f46dc4077801e0ae42368d3305220ed472f8da5026a0c4400f8b77108e2c5c4ab8ac70f0600ac56e404388da34cc09482911b4a0ed472f835905ca010c0ab8e1b02d20afc0464043828a2d64171404199a235241a3403d9496074c4cd403b96d22b8c08e8c2e80670a3c619401b99f6085200bc2b90b95004e5b882da801f15a41da858b001e010c00980170db2218a00bc0130382010c00b800f0b160ed4290801b006601140208b77007a0f8c72f85a5007611f44b3840105120b2c662403b882212a440d8351109d00ce1da85690086162c2f5801280370ed400785691ae2004c021803308d61bbc1da858b0086003c2b485210036259a019c5690b16004c1da81b5008600765bb81ce8027004c532803b003a004c6d28017001e0ed42b4803319a203fc2718b6d0ce201dc13d8c3280ef2d445828b7f18d604543834033803a00ec26c8043002e004c6d28569097200cc235859e806703fc188803f0bc219c40c08bef17a6301c0198b208077005c0098da5076a00ec2d2850d0a0e0f841498b4318662ba4375811516de016e20086de8077004c6d280171a2e11ac23681a10df6046c1498ba4803f306c72f401d99a2004c021800f0b160ed42b485210ffa397c1f289670b4a344400f40138026259c1ee8054802715a41da858b001e010c009850d0b4a34446ed872107bd006e68881b909ca12f2009c01300b600ec00e807700fe003c2908043097a0c941da85690a9a00a407480c90b16006c1da846b1bc20dcc1fd84e680ff00ec007852100b615a425d8b83034d01de01d858b076a15a45c1840a80b7003c01d858b0ad22e0c1df401d8a9a003c2c583b507ba102c54282e5190e0ed42b4852104560f3400e403b9a2a04142c583b50ad2006c02d80ec8037006c0414013802600ea02dc46b06f900ee01d8cec8087010c285854d00b6041418584d680b7003c29085430bfa2394021c00f0a42132c5168a65001e1484645854307b6352200fc4bd10c6006e0098628802f10f42c58598801f005c0078966802f005c00f83b5001e1c842e64017801e095c12a80170035007e00780f4802f11ac2868e2f002e099c01480ed05da18e200dc00f04ae09542af846b0a1a38bc00b802906aa0bca007c01b04ae09540218b61001e019c014830b05fe0b9400f805b0afe09541f486d9046a03fc36f867104e609c41378b0518c6311462c8bb716fe2fbc0578065070a0464080405b8086095412b800f00ce00a417281bb0086095412b800f00ce00a4172833a803f006c2b0400f88fe162c02d83b50086095412b800f00520b9420582730669003e00f825504ae016c03b800e803f01fc02d801b04ae142c185801f1d0615fc33f86d50dc901fe12b807f1b360c2a03fc2550b5e010c0e74077876a11ac28684971cfa365c676405b8ad20f64021843d00360f740ab825500b6169c12a8d9c80b733b428682188087006c12a80170086011401f890b020e169421e81570431006e02d82550036005c083843d0b66157c3598507121601dc2d780410e26093413f4077807601dc03d87130162196c218405b84aa006c00b805b007e02ea02dc2550036005c0688019020e10f42d980150b1609841da83e90ad201fc2d28b7702da0f74099812f0e42078c0b786d702821ddc050835700b505be0c081a482db095400d8017017501fe12a801b002e242c05d4017876a143403f8017008233b2068c2550036041c39081d51cf60344140413384aa006c05d8045020e10f410c40bb803616cc12a8107087a0ed405d823b07c902ee2d2846d034202c432d80bb05a211f2083c3b50c121694236890b07c63234041401b84ae09542c58cd11b3600a4083843b0f22119418582e500360cd2083c107026606842858cd11c3605b41b7829282db041c099850700e205b46f88527182630ec61c85a90d9505b6099850b04aa196c0838d9b00e205bc58f8b311ced04ce0838d150341041e668825504ba041c68a80b10cb6073c3ed41079b360d0c12a825700520ed42d2818305c2)) (q (ReplayFast.packedGroup 6 0x10e421687cd0462073a034c06908721dca034c085001601fc07e858d02ba01a43318529051e1dcc07886ad09d101a65cc81c10b2a1a5c30f81a5035615b43b98069117d06ae4ca8a13122e1f220d2c1c10b2a1a5c30f829b0d3a16dc32686330ee6069444e8917119906962b682a5131e228c0c2c39f05ee317408482dd0e85057603f81290b1a18ac2ca869518ea0a3c43d88930ae6011c7248cc282130bdc66b40e381be24fc2c940858b1a0a3c04280e301fa223c0848c32810b038c00580fd0b1a1424182846b0e92021464683d5051e14a422484b71c5a31e209ec06b0b4d042603f81d10546214c42c886a81c728b407e400b81fa06fc33180fd037e235c07e81bf01c610b403f850909ae0bd400585950d2e193434f866902120f44324815d054604f451f830082bb165434e85b70c621d1428983b31055042629481be81c703f40df80e30a521f32071c07f0b1a038c3a9862a81c703f403f81bf0a12135c17a800b01c61cdc4a240e3837e20341d185291c1d002e02386831342164434a86270d3a18fc34b864d037e10b41518875106621dc40782530a5221a437c8c9107920f441d180ab07620ebc0718349038607b4005407f8b1a01fa07ec129034a0614084818b02ba077c5248c730d3e19a434b864d0b1a287407e897a82bb06140c5858d03be0a3c53e8ca70d3e19a40ae801704d206ac22482b3094105762c6830d08961b6a07ec471143a1fbc12d8a37002e11245be40a387d63a04051815d01f906160d2818503be11a40cc81e101b234940d88cd9054e2a742e341e1834a061467086970c3e077c084818b0536260449088fe83bf01ac64041858212062c618411380d6141c6f6410983162224083c58d051e02f674b813e817318fc25a40b5856a18b40b440ab8ada164434a8c750a321a7c33486270d3a16dc34b861f074610cc47f87451afe325c24c851b0b5211d413580c10226041a052c0b501f9028e05c8185093101ae0358a6b10ca2a32035ca6b15122a34035833d0f3501ae03585a10429024e08a877280d701ac2b28569098a111c547406d93e227bc28989ea80d7024c03685550146153c055828305a2029403585a30aa215942b484f10802100c2518a31151d02ae04982cb14d2024c16782cb015629cc2b28a7f02460022055c093059e02941fe88a8814b028c036809300d6153c2aa8287059615f2051c06d0126159454082d104f629d45388009023229aa036ca810aca0a3a035c06b049201b2049c56505262a02036c565003202ac548406b8ad209242b3801915221af4035820114ee028c036854100821a5c337867b0212024c02381c706d5024e25581f70b46168428e85110a023724515834b05ea024a036c06d0a3a144452c40a380322a442b380a3017a293a051c20114ee07dc2b4801915221af411e85a30b42150402086970cde19ec49c8dc91cd634b417a80a50696024e101837a80d709242b4801915221af4035823d0ace29ec04980a3008e293c52e856d19c21a5c18382a3143e21bc583836107dd028e2b380a3017b1efc52840a38ad21af42b2854100821a5c34e866f0b6e39ac05280bd014614cc31540bd89ee150402086970cde130c0e08dc905ea19ec40f40a59446330c51040a390e20a8c32f40938ace024c28e851114b225dc2a080410d2e19bc5588b98812715bc53d8567008e01b42a084ab00821a5c18382a3014a028c0498353144a145c51340a38a82011c1308a7b045a29e42eb86428127028c04980bd14d9029602382a3025e02562e888748127088c05180a514d61a44546886514ed01b64088a5480d701ac0368093012a29ec5458525152213e417340d381a61cca0e8c0e90601073e3b1813e8377343c01c40ad8826242436780ad028f051c14f841c83672d440c4c765160900c6018815b031106c610280fe834f26f414d892c834b062c18f40c981922dc20c1c58d0a7d060609f881901ba24a203fc71d00fd05de70e816f8e3a17520b6caa5153216a4550416981720e04082415587460c020a3c86d12010106020800f19c2351c2ca401f803e0882099c01f04d904ae00f86a2823b007c686400b803e002a08dc01f0b61041e00f8472820b007c2ec4101803e335207ec01f0c3503d65ac800881db1124007844a81d7162471181df09d503a61d186a681a30bf40e382170a92152c263884b079d03266cb85de81770ef425b40af941230044fe409785f225f2041c44103d101a606f859280071c746d885390472000c2cd85830032231c446400380062ba46d885390472166c2c1871d192a2dbc03481150f762d0c1678e6511361e641008d1f052e260a034c7f50fe61fc4289830880072ba46d8853904722f8c2cd8583058638145ff889b11a6000c07d817716dd01965698afd09b62c32031c4af0a221d2a019c2cd034100a61b88d9902ae03244b9401f803e00cc6708028808304ac2ca403380c600cc34b8069008100ce2b380330e5a140c03286fe8067159c14d831b006501966f6806480d319ec698806880c7018c1c48063008d019615186e280c700a400f806500c619dc670407781be383a034caf90e510106393829b0e1100a60208730803f007c01440339bda00ca02fc1d300ab1ab43b9401f803e20d2020c29b0e3500ce14e86e080531c5c14d872e803f159402f8dec802f) (q (ReplayFast.packedGroup 6 0x31544e440918b1a0022042c0510f99018638e8061001e38740b7806180a2003c69585d50cc604a4020869d0b6e018418080470d9631540a340618cc604a4020869d0b6e0a6c14f8637134a1b2c62a8ce880a3297c007c051001e0c7a028c00f00a2011c14d89de80a3044c028806101fa001c670869d0b6e003c048829b13c2021431b409199c21a742db800f0b1a18ac180808598aa02d2030c00f18b501460078d2f0072044c028800f03761bdc67740518ada044c09480410d2a31d434e85b704c2003c01c8a050e6a281c6618c491aa62fac11f816702d218b415a8299001e341201cc00f00a22e5402881c50cc6018401c848b1c3a1f345cc803900a2165434e869f0b6e19a414d86ed114222c45fb87cb1d020fac23b84790a360a7c05240618cc604d40288039010a10cc020869d0d3e16dc334829b0dda228470e8b99053e028c099405180a2018446086f100c2230470e8b991126338434e85b70072220462a8cdc80c3003c4444051801e222445e8039091616343748c2d11262004653869d0d3e16dc3348051037e22040308b9907420fac5ef847108ea072c0e68823110a0f1425981ed159a39cc1918dbe80c322f4089880080a322f433188008073374401c830110fa001c12140399ba20a6c0e280070c6d003e00783b70071003e25f80fd00c2003c02086970cde01444d481c71ba1018602086970cde132417a80391b42003c0308bf5182a178a007c00f01fe014402086970cde07044c44051812e062c02086970cde003c07f81c11b42014201cc541015a024401c874d019900e601c8097801e051a048c0ad012e010434a8c750d2e19ec007810b015e15b40ba8185053227e46a982950121061614c89f682eb010434b82fd060e2342057c10b141a042c00780410d2e19bc25f8dc9053202ba085caf900821a5c337800f035d025e02086970cde025c0e08da10072103a056c0390d9d025e00786fb005a003c01c84bf0159014657c89be8073010434b800f01fe07047198097053634f2007c0390a82010434b810b001e05d414d89d1002e01444e482fb1c6505d60ba800f108200e2007c0390546150402086970cf612b43378da10382372417a881f1b96042c0c28839001e20ea0c2c29b0071042e01c854100821a5c33d866f02ea061408584ad1b92368417a81c1103e0d8a085c0390a82010434b838b0a82010434b864d0bde00e406c810a830b150402086970c9a17bc01c866f030a03640fa810b85362724028810b14c906160ba854100821a5c32685ef0ae2118401c867b0cde14345fa829b00a213d42ab8843157618120bac2a30071054e286837906260dca085c2f51c6501460e388aa80731504020869d0a1a011c02886030a82011c28680391ab2010402386970cde372417a8061038219ec256881f057501462a080410d2e19bc03081c10cf6011c2568dc905ea207c2ea404584c21ce44e24013808a32ea003c8ef002607a40cc81df01060c34003401388d2004c08581df03320a3c0a98cd904c60144253818501fe1b5c077800900ea23246ef876e82a7004c10481b4821711a443980c9841204f2009c4691b3e066469b815302ea032400b810b0026020c14787bb0011004e0cc8d371c4a367c1db848100262dc466c8279056e080c0a040c983be066418680c9000e07a2064c1df08d206640c880ff061a367c0a9817500121f1c3918c2100a2336424080c8816b069c020869518ea1a742db8261042a279439285130ada312466184e10b5a11e4162821b0169085614e829b10420a6c03e823d1986259203ec0810a1a006c10a807d045216ea010c50d08ce04f2003c007094a119c2d28dc70432110423e896701e208ac01082f1099e1ad410e402192ce10fc195839500410876078822b10ba259c0d2822104e61c0c02a86d9027e071c5e842198b2e11f2010c007094a169435b84671b8e110429b80f104561c7c3b586b50392144c6294007887e11f44b385970726084c21f821d08fa11044b38cc1112a1c0c09f80150042009c1788bdd1ad60c5c2cb849b08e2104429c8773019a08cc00387e3043209c4638850f046a1f6447786d90fde071c17d8bd0846b0aac48c86590d9d001e34480068467259c660802505de195a10eccfd004a0872116c32712cd08ae3688aa2843b33044b340a387d62fdc3e5838d043a028a035c06b17b1088e035825e844301ac30741d780d6075a0c8c06b0321086603588c4842701ac366420f80d6360a103c06b09e5080e0358244840301ac55c414180d605020fbc06b1bd907b6035833e83c701ac557402d80d600b2003c06b000d078603584e483ab01ac13e41cf80d608ca0e1c06b1c7d06f60358ce6837301ac6fa41b580d63702017c06b005d06c603581b8800b01ac00241ab80d606f20d2c06b1a2106160358678830701ac174415d80d606d2083c06b0ac502f6212883901be2052055c27103a901fe55f810b07760f92034c06b0bf5002e042800b00fe03f42c6812900d20a3c0ae80ab017a3a5c0c1844b020e133423e410780d60a8c2c6828f1b82041c3ad84d903b636d2083c06b054637043b687710b2a15b434b86330c9a14a43e781850ec102f60838068815701a42c6828f017a1634042807f00d2002c14781c101fa3a5c3ea87d90f3a02ac0e788ef1c1d057609480850822) (ReplayFast.packedGroup 6 0x5c4b38c85072616f2006c0090a72005c1098966801700240f4800b0b2e14e400680630052026c035cc5906662c12014c00903d2002c2cb85390051018e57a8c4d066e00a4625404f83621702014c017190a088466085bc80170024236859b1d12002c0c782d705b605cc2c7400b801214e4105800908da00342cd855907ca020c005400d801211b4352850b03be00240f4846d07a602442cb815d001a027400b8539005101261d1875480531aa4035807b041a05040a78236801b00240f480910b2e0f4c29c81c3002e365404e846d07060f740148049012e05dc2668019009e1dcc5cc800d022a018a04bc009005201240f480910b2e0f4c29c81c3013a11b400b83830106057402780651762025a04ec009012207a41ee846d05a201d2032c0651731025e00481e90d5237ec04885970a720f4c0e781ae80cb1dcc6ca800d012e0e8c44c4029801207a4048859707a614e40e1801708da0e0c1ee82cb059a00a407286d7099a004a024c00903d202442cb83d30a72070c00b8d9508da0e0c1ee808300ca00de02481c3002e2bf404e81ab15a62a8c5598701160a2bbc00e80c111ee0dfc0b1822515960e94080803703520c6408d4065802e3654236838302ee00640328701160a26641d1899e813b012457e8ad315462acc3808b0515de2b5406088f706fe058c11283a5020a04042da831d01f102460048085802e36c403fcd950dbd01d6104815680df1184352406d86ce370a030c93f0cc9014e6d8800880873654604833d181900e656e8bc903e22ff2006c00d16f5006e0a181a0801305a4021800880170edc22f80170286065404c845900362daa004c0390e3a002c09480170012112419c8b0100b205d201cccd10015006e04e8caa8017006c0058166801f0bdc648400b80160a6c03f80608017062c01c852d02d2001c14d800b0c6e024400780b900da148a007c03905360244005805300de01d406880850852003a037c169000e18dc01c8663010a02d4037816f0a2e15d464c8bf708e21a1c23183bd0cf6114c1a58dbb001d01be21382f707a202ec32982510c49014e01c8169000e0a6c0488637001607040298663010a02d4037816f18ae109c64780b280df145c2ba8c9917ee11c43438463077a18cc229834b06ca19ac03782f5116902d631b83a1010901e60cb807881670f1c00489e30896037c5a740af802e322409840ad861a32141728152814b029456f8337182d0296198833d15c1028e22e848308a9005e725801702cd025e6ef81b2812b17cc092407f81be0022033c09510dd010e00381668047355436e40118e3a008c00881c90e3e019c10f802100e60abc3b5804305360e7c0c04073817a0332033c011004614e408540518a16034a011c4690332129406c8231033211a40a88d2101b2066400fc70303f9004638e846500221294041800901b2007c03980ff1b4a11940c9805100fe019c011839f0241019e06c80510aa635da028c01f00a1008e01180ae8023036400f80730106369400480110336064c2fc80b30ab215740f181168047036c056401181b21194041801f00e60044749802300a20f92011c44f07a6181c22681d906b602b2008c0d9003e01cc0418009002203d41d581168023007c06c80671b4a11945e6802300220d7c24e80c905b501ce0418da508ca06640a8817101e9007e00f80830332059a00fc465094a036404180091b4a0b0c2458073179a05c4729802519821c4408f8afd0012047c13d80d9160a2ad43ac8ad3016e0dfc09b8159003e1a82039c0d901061c0c004406396a22cdc2978b5680a701d40e3801a80a330cc5748341066e30dc615843b1b2a014437386de80a32ba40288c850d3501460288ba500820bac1ee8009023e2d0a028c49f00820f4c2294041888e1de42cd4039834e061200dc01b034e18aa00dc01b00d202ba00dc01b036a01d200dc041015e014405281a702ce05a414e82990c56001c180801b02de00e404b8545000e0c041d0803900a61cfc2388ad70696001c18083a100c6003a029c301016a0ac441b4039802e01cc05a401b8c5602bc003830107420294259801b012e0edc00b85b9016a30440c88303055e07bc051401b807212cc31580af000e0c041d084630a1603f41e380e30c661934099812f020e30d417b810906d20f441a5806f01b2121430b85cf16e203540ca801b0422096407680530d1904ce18082850169038e01c86870cca18ec1e3830101c630d425a8132832304e400440418cc6064402041b5873e014417c8747001d041e1de8587020d06be12c84bd020d05760ae801c834f1c740b44191853a0292005c00b147101d600580748317002c457406d801601b20c2c00b172505d600581ea82df002c20a4169801624920b3c00b0e0904a600586708217002c3b440ff80161d3a07ec00b0e31038e00587148173002c4e940b58016253a057c00b126502b6005885a814b002c48840a3801623ea04bc00b1285024600589f0810b002c4e1406180162732028c00b12f1010600588288073002c448400f8cc2002e0058493001d002e005805100721e8431880610072010434e85b70c9223d42df403980a201840078039010a1634020869d0b6e1a5c33181bf0382104c04880970c56011c05180b9126a03a462440a39bf2315449440978536038c4e58df91372)))) (q (q (ReplayFast.packedGroup 6 0x247204ec001124d026e00089b0812f00045054095800222ea048c00110a1023600088ec810b000445b4077800227fa03ac441001101be000889e80db00044d64067800226ca030c001053621fa02bc0011ba100660648156801b003400c8c44804300041f84019827e00640108b04803304fc1558def10f90036000803b001a09dc15c400d80a20064000848b01160032028c13f0002006403382a7091604e421a80f101b2018448c89371a76199423180510c9a2bb402b406180021b3c00c8067054e10d407880d908c601441de845508e212540308dea80cf006409f843500ce098409f80f1026a036400c805100de01d40368077160901b60008475092a1994326806c80ef008415581871a762e1c33385d301290086000802080eb00045d3818700422baa037c05101e2098409a80d9003205f424c86650cce19342f98125171e057c062812d00de17dc19785e9020501be0008261018a04b42fb85e91bb201b664d86ce80a30064245801b176e00040c38def10fd006e000801a80330c0403680191106014444482fb0e8e011a028c019001204fc441805107322002036c003027e01440368b0500b200b45cc406d885e209c400817700b2208417d83490c76193453380051039014609a80dd00a1019e000828d0075019600082b880b70bec5a88ddf1899015e22a84590722383201dc1fd00ca00ec64286de8077002402b8ba100b6048401d814b00ce110424e80c308ad019e000806500ae2e8402d81210076052c22281a107aa050c22c4065801236bc00b8c9e80b7002403280171b5e016c617842f086a383a02dc05b00cb015c5d0835d00c7355c004405795c6048c08f8c77185e2cfc2b580c718f233f42008171157e027c04c8895064d0136004846d0b020edc0ae403780021b2a019c0011bf9008602c887e802300042ea400b80020a32003cc85107a0c9a002cd230011000e36780018e3a0004151801100061cf40004003800e077c38e803300120044001828b0002261401b8021002200040028253009a383c0058217082e291a026c417004200dc002804d00b20bdc1ce830d15e1013601b8011000a28cc00282f9073a1df201bc71d000200444e0402180221c745cc401180020a6c0668021006e001400880571c1d008601b800519520002008c021006e001402687c1073e0044002800700a303c45a8404d8042004401b8005000e03c43608b51073e22fa01bc001006e037c019403780020a6c1518033006e013402880070c6e015e1d18dee80a30014027c0f10d81013628581f7100900de004804d000e077c000803303d2104401b8b4b009e001418680490c6a3132027c00903be001c327865d03d20004208806d10ae37ba026c009000207a42088033006e2d2c327865d0546000c145804d04a6200c0368830806f000414d854b006e0136004800105460a6c0f48411038a370c41f40378012151c0f48411000e077c31b83a31bde228443c88a6806b365459d833d167d00ce0fd80008007000c0044031809a0d6c0188057067a2e7c60c8b651846307c1c3815b044e12440954031957a2b7c5498aa714de00d40ad80a880530ca463c4001801200140148031061a07a40008a5f088900c600480330516001401880f1000207a42228011027e013c442803710f603ec5938171021e3334051404f801204fc02c81e9000a00c40788001088a004455140338012001401880f1000207a42228011027e00cc59d816b006f00a40028e1680670024002803101e200040f48445002204fc54b8db100b2222c6ca8885063a2cf2018c009027e000400281e9088a00a40cc8469006221cc69f86a51b8e05ec0198c79080a01d2019c00507263304684889516b100c60048001000a07a4222846905160e0c0cc813f00521c0c44a830f0496259a014c009000200140f4802108890006014850d001200a40f4843f0002141c0e840298e3a00240f4843f0602000403780e880272a5c19b8b3c8003002429c8009003207a4000840107f200a444480310026222a018c009008e07a400c8029111205dc5cc800106b20ff41fc8511095e1d2c1a5845a805300041ac80470012001400c888305f607a400083fd07f204fc2088dc90cea115432884630d76200200ccdef027d004e4af84b6800304fc6f7813f00022edc5dd8b04800300640098143029200240098195026a160c29c859b16fe2c845c7887b02ca0b446228c0704ca00045f781b717f100660d9813e802704fc6f7800501e201545a8400d811a04fa005c0770601001600481e900c60a2c00b801300a200346688dfb021a0f642cb83d302ba1a9438e83dd01060b0c00c8005001603bc1048028801700240f480630e3a004c2cb800d07b2002c0418c89015e2b42014c7030ee61bac52d857b0d3200c45bf4019801207a4031828b002e004c028800d19a237ec08683d90b2e0f4c0ae83dd0016020c12380b1009e03ba009c009002e07a40068d9500c6165c14583d907ba0f4c00580830e3a33440e18d49002637ec08680190dae03940328033006d006600481e900c60a2c00b800d1b2a33441ec8d491bf604342cb80130e3a00641e981c30d4a0f74005808305960b4410480370e22039402c86990af62f5c014813b0cbe019a031c009010a0032014c7f70fc21fcc18e8c60801b00240f48219001a) (q (ReplayFast.packedGroup 6 0xfc04c85bd02e232144b383dd003d00fe0088045002e122c22f83b7007a259c1ee802b007e11440a8403f808a005c245845f076e00f44b383dd005611640b8801e807b0e4c5ee84888057005c245802f00e237cc0458029816e11b4003801700e20cb409480e3076e02642de8029019e050c0a2828914ca049409e853d0abe075c1b686d70fd21dcc3bb8188804f119403a84a6804b061c1648d3a80470a7c01540098a3a33bc004401b95fe2a8a004c0090a3a0252004c51d0166006c0178009000610bc02c803d0a3e13645848d6b161616a457780270046009410081a5009600141948071160a004c562811d01e217fc09a818c807b147428b8097007a016457e800902ee000c28e84db01a6016417d8047038e38cc0f9403d8a3a02ca004c51d0166005c064831d09b201640048afd0a0e1cea004c4d9002e032418e800900b2145c03b847515fa353c585403b85f6000a015c29b00cd004e3ac801280530754009402784ea004a012c2770025008e13780128037038c017400b8026098400540078026006c05b80710252001c011801708da021c0058207023e149c0268df3159e07fc106814900ba01ec08780d7005203aa011c01b016e077c00d80b70226001c186801301de006c005808b00e204a406d802312ce0fdc20080510512149c433402381de111400dc00701de0024076849d093e006c64280ad1992115c68f8003006e004c06d8c8501fa0024229855d07862f3c1ca8275004618d444b4023912e008c015802700b205b200dc0070012259c00d801301b603bc00489670262001c07e80ab041e1fa40de803f061a0bd40c181dd093e040c42e850d02a60d2c11b820d017e14dc18a876a8037077c18640078026002c01d80710252001c2598177007a005c23680eb0a4e18041938acf09a600941dc801b07e900f600980ef007611140058071025212cc0bb80db01d6149c1fb805109d900ee4778007896605dc07780db016e041407e80ed093a127c00380ea8073198c03e403581be000a018c06100dd00be00580128057008c17d82f712fd009e17d8cac8027018c074801300a61b7c20080268053321422b402786560cb4012809f02210076150820708c62072009c053005e004c020801d004e05dc09a80e904d2081c186863515be00a40a5814d080e00ac58c402996ca2b7c0498b3a804f004c0178041003a05dc0138be300521b64114850704d21bbc018853b18f100c60bb86ef026a0814074803b18f2332c6b581f9065201c46bc8b59006100a60098041003a05dc3cc802783ce079405080270d5200a200ec03b006a2f8c1e582df1c9e076c01e8b9900720074086404183be00ba01ec03b074604343864035806a00f402483a3014e285a01ecb991442074c4c94035873a0e7c01e8b98805f014c074802f002e00d474783dd065631e201ac013016e2d640fe402f80a6004c01780350346087c02d81d317c60f2c16f81db007100d601780f102d61bd2017c0f1016e01540808b2c802703a407a8075008200d407a8013065a18440218adc802703a403a802f0026087c0d1803501ea01942ee8c0b00be0fca032c0e900ea00bc07889a30f0632cc095401381d201d401780f1006a2ce407a8611065a004a01ac0e900ea00bc07880f500b62a5c01a80e900ea00bc02d80f10027004c01d405b8e3e087c15680e700020584001402f80b600bc074807501ea010403f402f807603a403a80f5014a01041968d6b033e028404f8dc7005e381202dc065022a304a024c049007500761ce801c808b039409080e8803b011408589948037135400e401596a2030409884430076002c02d80c1088a00545a883f7080201440358bd318ae2e2400d406b835a35e40658c4080a309c40f0401b96a21dcc01980510006006c08d82fb10bd006e5a880f1026a00ec005826100b6030422283e915e22dcc08c8bad00360a6c2e98b8c802b00ec09080e500762d440358d6b002a0cac1fb83290142075404f84010242002c079855f01f20a22079c03b002a0cac00b83290142075409081b91af22f4c5c48056802b332c01280150b7a03ca035c06b189a0f7444a806b189a0f741878aff0cc6243202dc0c116a201d402d81318446101202dcb51018201d407888ef01822d4403a80f100b631346f783ef0045016e06080750006016c060807500662d445ca8050818300ec09080e481070bec17b80c080030004340404580020112004c083001104be0008146825b000416c412b8002344a094c0011c3504960008846810f000404341238002121a02ec00100b90486000877481170004045411f800222e208dc0010fd5045e00088ce817f000405f408f8002023a08ac0010c19043e0008bca821b0004154410b80021ce2073c00101cd04260008908820f0004695410580020672081c0010fa10406000875681ff2c4400440fd801200046b74071800201c207dc001158503e600082bc805f000401740f59b5e0022077cd07001103b621f800881d3103400440e58b320022071c5850011036e2c0800881ab000442640d380022812066c001136d03260008918818f00044f940c580022122061c0011229030600089f4817b000440b40bb8002201a05cc001049d02de00081a0816b00043af40b380021ee2058c001123d02be00089228153000443f40a38002) (ReplayFast.packedGroup 5 0x10bc37e800f1a9619d42f8863b0d56194409383450b560f2407b831708e2022400e4013802e00242558d8f0d5619bc01d84c08023044c4154007802204fc02c801701b604fc07e8007001a2b14016817f105603c40098aa305560052008c007001a0c0409f818700b22b12007c4ab00120c7426e400d800a005c051800d013a000c02382fb1b9219bc343800f1af602ba007c0170146011c00182fb1b9219d4328801101de02c407d800e8023005c0018411022602f435d813e801f005c05180a900060bec2838dc90cea1944336862f095a137c04680e301ca04fc20886bb027a118c05e400d847a3a44000400b85f601643208dc8800b05dc000c1fd002e000401a80108003002c00680370002001418080170035003600689768003005c001800b00020c040078019015e027428283ec8033002c007803700020c040c3800b0556243c1c78046801f254406482ab12090006007800b0002003621b80ae8003005c008800d000602a406e80590002077c477830d0079003600b800f00160044155800d073e00540ef8900802b005c039400f802e004406c8977013a1c7c234803300b209040078007003200a2007c09d12ee00cc120895112da0c7456d8117065a2bf2005c00b001e004401780151732016400f80d90025007e4bb8007011e25a40048b0c802b005c008800f06020054001805501ba10ac00082410746009200dc3a30019005600b8011001e0c0406c8015128a0274019842b048200941d0893508de02040928038802b005c0068155001f005c002801101b2006c007894d126e032406e881d110a11a403c80148037005c00880d912ee027438f846900f200cc00ac05904822b6c577822f0171003e00b8003008e15dc00880d9001e354c2d688f90e1e001c009400f88321aac357864d0b6e01a40078881126232940614011802e0044083802101520054027801700b2007c00d803c802b005c18083a3002900860838023007e01640158021023e2b1201fc0110b85008600b80050042041a011c299002e00440c38301000a041c43e80218d8200ac0108895022e007c186822c80230044011403d802e000c57a81df0105007e00b86c111de03c2008c29f003e0a6c008812f002e0e7c00a4011802204b404d842900d900ae120802980b22b6a013c0170005007e14f801e8043005c11186c0803f0a6c0664017803e00bc071801708be0edc01080270c6e0394014896707ba00ac01e87030f5500f66908179184a1162015c0e301ca259c1ee8027002e02640b88703178d00a61db845f002e321401e85bc804300bc071801701fe039404580210051007e022802b002e))) (q (ReplayFast.packedGroup 2 0x31c006811301a9003600b800301c20344042400980120422005c2a302260312004c0070546005c0018113084e024405a800b0175001e02b8005000e1b4c00640078002005c0038009128a25b417d84ab027e10bc1cb8017128a1aec0084009800e048c00980090aea00bc09f805901c60034163802705f6) (q (ReplayFast.packedGroup 1 0x1a40048001000e00b400182a30189000e00b81090006001c07380d100610026084800700020024006839d001500360068006801304240038009001b) (ReplayFast.packedGroup 0 0x28007053e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19504 : (runProg 6 (evenMask 217) (s19504,get4 s19504 0) p19504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h68 h76 h84 h86 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s19504 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4905 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1103 86),Z5636,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2224,(R Z7713 u104 104),Z2224,Z2224⟩,Z3470⟩,⟨⟨(R u86 Z293 86),(R (R Z5077 u84 84) u90 90),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1381,(R (R (R Z6562 u28 28) u52 52) u116 116),Z1381,Z1381⟩,(R u109 Z2429 109),Z3808⟩,⟨⟨Z518,(R (R Z5329 u90 90) u93 93),Z518,Z518⟩,⟨Z1744,(R (R Z6874 u68 68) u104 104),Z1744,Z1744⟩,(R (R Z2744 u54 54) u61 61),(R Z4261 u90 90)⟩,⟨⟨Z771,(R Z5425 u93 93),Z771,Z771⟩,⟨(R u7 Z1986 7),(R (R Z7288 u52 52) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3046 121),(R (R (R Z4785 u76 76) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4946 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z5744,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2250 36),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3568⟩,⟨⟨(R u71 Z332 71),(R (R Z5104 u84 84) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6745 u68 68),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2501 u104 104) u128 128),Z3866⟩,⟨⟨Z561,(R (R Z5348 u90 90) u117 117),Z561,Z561⟩,⟨Z1802,(R (R (R Z7029 u52 52) u104 104) u116 116),Z1802,Z1802⟩,(R (R Z2872 u117 117) u127 127),Z4342⟩,⟨⟨(R Z807 u76 76),(R (R Z5505 u117 117) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z2044,(R (R Z7448 u28 28) u104 104),Z2044,Z2044⟩,(R u126 Z3204 126),(R (R Z4812 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4975 u93 93) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,(R (R Z5785 u117 117) u127 127),Z1200,Z1200⟩,⟨Z2280,(R Z7777 u104 104),Z2280,Z2280⟩,Z3658⟩,⟨⟨(R u1 Z389 1),(R Z5141 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6788 u68 68) u104 104),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z3990 u76 76)⟩,⟨⟨(R Z674 u46 46),(R Z5379 u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u36 Z1836 36),(R Z7133 u28 28),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u57 Z2939 57),Z4562⟩,⟨⟨Z864,(R Z5539 u93 93),Z864,Z864⟩,⟨(R u121 Z2125 121),(R (R Z7499 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R Z5868 u127 127),Z1341,Z1341⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7832 u52 52) u116 116),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3757⟩,⟨⟨Z459,(R (R Z5183 u84 84) u117 117),Z459,Z459⟩,⟨(R u1 Z1675 1),(R (R Z6841 u28 28) u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2637 u52 52),(R Z4059 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5405 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1937,(R (R Z7225 u52 52) u116 116),Z1937,Z1937⟩,(R u121 Z2963 121),(R Z4740 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5574 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2185,(R Z7594 u28 28),Z2185,Z2185⟩,Z3415,(R Z4873 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4911 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z1118 86),(R Z5642 u127 127),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2238,(R Z7733 u28 28),Z2238,Z2238⟩,Z3500⟩,⟨⟨(R u71 Z319 71),(R (R Z5082 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,(R (R Z6646 u52 52) u116 116),Z1393,Z1393⟩,(R Z2452 u127 127),Z3828⟩,⟨⟨(R Z540 u76 76),(R (R Z5334 u90 90) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1757,(R (R (R Z6879 u52 52) u68 68) u116 116),Z1757,Z1757⟩,(R u126 Z2815 126),(R Z4291 u90 90)⟩,⟨⟨Z779,Z5432,Z779,Z779⟩,⟨(R u7 Z1995 7),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3059 121),(R (R Z4790 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4950 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),Z5750,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,(R Z7751 u28 28),Z2254,Z2254⟩,Z3598⟩,⟨⟨(R u7 Z336 7),(R (R Z5110 u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1554,(R Z6756 u68 68),Z1554,Z1554⟩,Z2507,Z3881⟩,⟨⟨Z599,(R Z5363 u90 90),Z599,Z599⟩,⟨(R Z1814 u100 100),(R Z7048 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2876 u127 127),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5512 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2050,(R (R Z7459 u52 52) u116 116),Z2050,Z2050⟩,Z3231,(R (R Z4817 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1212 86),(R Z5842 u127 127),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7799,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3677⟩,⟨⟨(R u65 Z418 65),(R Z5146 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6802 u68 68),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z3997 u76 76)⟩,⟨⟨Z689,(R Z5384 u90 90),Z689,Z689⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z7153 u104 104),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u57 Z2946 57),Z4666⟩,⟨⟨(R Z885 u22 22),(R (R Z5547 u93 93) u117 117),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7522 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3373,(R (R Z4858 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),(R (R Z5990 u28 28) u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),(R (R (R Z7844 u52 52) u104 104) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3762⟩,⟨⟨Z473,(R (R Z5191 u84 84) u127 127),Z473,Z473⟩,⟨(R u65 Z1694 65),(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2659,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u71 Z733 71),(R Z5409 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7252 u28 28) u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4746 u76 76)⟩,⟨⟨Z969,(R (R Z5581 u93 93) u117 117),Z969,Z969⟩,⟨Z2189,(R Z7613 u104 104),Z2189,Z2189⟩,Z3425,(R Z4886 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4918 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5715,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2242,(R Z7738 u28 28),Z2242,Z2242⟩,Z3512⟩,⟨⟨(R u71 Z324 71),(R (R Z5086 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6710 u52 52) u116 116),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2463,Z3833⟩,⟨⟨Z545,(R (R Z5338 u90 90) u93 93),Z545,Z545⟩,⟨(R Z1761 u100 100),(R Z6936 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2826,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z788,Z5457,Z788,Z788⟩,⟨(R u71 Z2018 71),(R (R Z7393 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4960,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z5772,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2258,(R (R Z7760 u28 28) u104 104),Z2258,Z2258⟩,Z3618⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1571,(R Z6761 u68 68),Z1571,Z1571⟩,(R u57 Z2525 57),Z3885⟩,⟨⟨(R u109 Z632 109),(R Z5370 u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u36 Z1819 36),(R (R Z7080 u52 52) u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5517 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2093 57),(R Z7469 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3319,(R (R Z4823 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,Z5854,Z1235,Z1235⟩,⟨(R u109 Z2336 109),(R (R Z7815 u52 52) u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3713⟩,⟨⟨(R u65 Z427 65),(R Z5159 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1649,(R Z6815 u68 68),Z1649,Z1649⟩,(R Z2608 u116 116),(R Z4014 u76 76)⟩,⟨⟨(R Z701 u94 94),(R (R Z5389 u90 90) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1897 u45 45),(R (R (R Z7165 u52 52) u104 104) u116 116),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u121 Z2951 121),(R Z4710 u117 117)⟩,⟨⟨Z917,(R (R Z5555 u93 93) u117 117),Z917,Z917⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7544 u52 52) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3382,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5048,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1369,(R (R Z6226 u52 52) u116 116),Z1369,Z1369⟩,Z2401,Z3778⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5317 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R (R Z6858 u68 68) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2663 u116 116),(R Z4139 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z5413 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1969,Z7265,Z1969,Z1969⟩,(R u57 Z3021 57),(R (R Z4750 u76 76) u127 127)⟩,⟨⟨Z982,(R (R Z5586 u93 93) u127 127),Z982,Z982⟩,⟨Z2209,Z7627,Z2209,Z2209⟩,Z3433,(R (R Z4894 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4941 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z5736,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,(R Z7742 u28 28),Z2246,Z2246⟩,Z3524⟩,⟨⟨(R u71 Z328 71),(R Z5095 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z6739 u68 68),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R Z2480 u46 46) u64 64),Z3860⟩,⟨⟨Z551,(R Z5343 u90 90),Z551,Z551⟩,⟨(R u36 Z1767 36),(R Z6993 u28 28),(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z2833,(R Z4308 u90 90)⟩,⟨⟨Z800,Z5489,Z800,Z800⟩,⟨(R u36 Z2035 36),Z7412,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R (R Z3118 u116 116) u128 128),(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4969 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),(R Z5779 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2262 36),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3649⟩,⟨⟨(R u7 Z344 7),(R Z5121 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6780 u68 68),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z2547 121),(R Z3974 u76 76)⟩,⟨⟨Z657,(R Z5375 u90 90),Z657,Z657⟩,⟨(R u36 Z1827 36),(R Z7128 u28 28),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R Z2926 u116 116) u128 128),Z4531⟩,⟨⟨(R u65 Z851 65),(R Z5532 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2117 121),(R (R Z7484 u52 52) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5009,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5861 u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R (R Z7825 u52 52) u104 104) u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3721⟩,⟨⟨Z440,(R (R Z5179 u84 84) u117 117),Z440,Z440⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6835 u68 68),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2613,(R Z4030 u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5400 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1924,(R Z7192 u28 28),Z1924,Z1924⟩,(R u121 Z2956 121),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨Z942,(R (R Z5568 u93 93) u117 117),Z942,Z942⟩,⟨Z2173,(R Z7578 u28 28),Z2173,Z2173⟩,Z3388,(R (R Z4867 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5054,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1374,(R (R Z6442 u52 52) u116 116),Z1374,Z1374⟩,Z2411,Z3789⟩,⟨⟨Z499,(R Z5324 u90 90),Z499,Z499⟩,⟨(R u36 Z1724 36),(R Z6865 u68 68),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2735,(R Z4154 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z5417 u90 90) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1974 u104 104),Z7274,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z3031 57),(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R Z1044 u22 22),Z5605,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2219,(R (R (R Z7680 u52 52) u104 104) u116 116),Z2219,Z2219⟩,Z3446,(R (R Z4899 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4906 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1105 86),(R Z5637 u127 127),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2233,(R (R Z7716 u52 52) u116 116),Z2233,Z2233⟩,Z3471⟩,⟨⟨Z295,(R (R Z5078 u84 84) u90 90),Z295,Z295⟩,⟨Z1389,Z6602,Z1389,Z1389⟩,(R u109 Z2431 109),Z3823⟩,⟨⟨Z519,(R (R Z5330 u90 90) u93 93),Z519,Z519⟩,⟨Z1746,(R (R Z6875 u68 68) u104 104),Z1746,Z1746⟩,(R u126 Z2809 126),(R Z4263 u90 90)⟩,⟨⟨Z774,(R Z5426 u93 93),Z774,Z774⟩,⟨(R u7 Z1987 7),(R (R Z7290 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3047 121),(R (R Z4786 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4947 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z5746 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2251 36),(R Z7747 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3569⟩,⟨⟨(R u71 Z333 71),(R (R Z5105 u84 84) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z6746 u52 52) u68 68) u116 116),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R Z2503 u128 128),Z3868⟩,⟨⟨Z564,(R Z5349 u90 90),Z564,Z564⟩,⟨Z1805,(R (R Z7032 u52 52) u116 116),Z1805,Z1805⟩,(R (R Z2873 u117 117) u127 127),Z4350⟩,⟨⟨Z808,(R Z5508 u127 127),Z808,Z808⟩,⟨(R u36 Z2047 36),(R Z7449 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 Z3205 126),(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4976 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,(R Z5787 u127 127),Z1201,Z1201⟩,⟨(R Z2289 u100 100),(R (R Z7780 u52 52) u116 116),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3663⟩,⟨⟨(R u1 Z392 1),(R Z5142 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z6790 u68 68),Z1606,Z1606⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z3993 u76 76) u93 93)⟩,⟨⟨Z679,(R Z5380 u90 90),Z679,Z679⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u57 Z2940 57),Z4594⟩,⟨⟨Z866,(R Z5540 u93 93),Z866,Z866⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7512 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3355,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5018,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1355,(R Z5869 u117 117),Z1355,Z1355⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R (R Z7835 u52 52) u104 104) u116 116),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3758⟩,⟨⟨Z460,(R Z5184 u84 84),Z460,Z460⟩,⟨(R u1 Z1678 1),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2652,(R Z4067 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z5406 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7248 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u121 Z2964 121) u125 125),(R Z4741 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z5575 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2186,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2186,Z2186⟩,Z3417,(R Z4874 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4914 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1121 86),(R Z5647 u117 117),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2239,(R Z7734 u28 28),Z2239,Z2239⟩,Z3501⟩,⟨⟨(R u71 Z320 71),(R (R Z5083 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1427,(R (R Z6666 u52 52) u116 116),Z1427,Z1427⟩,Z2454,Z3829⟩,⟨⟨(R Z541 u76 76),(R (R Z5335 u90 90) u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1758,(R (R (R Z6881 u52 52) u68 68) u116 116),Z1758,Z1758⟩,(R u126 (R u86 Z2816 86) 126),(R Z4294 u90 90)⟩,⟨⟨Z780,Z5433,Z780,Z780⟩,⟨(R u7 Z1996 7),Z7370,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3060 121),(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4951 u90 90) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),(R Z5751 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2255,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2255,Z2255⟩,Z3603⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,(R Z6757 u68 68),Z1557,Z1557⟩,(R u57 Z2509 57),Z3882⟩,⟨⟨Z620,(R Z5366 u90 90),Z620,Z620⟩,⟨(R Z1815 u100 100),(R (R Z7051 u52 52) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5514 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2083,Z7461,Z2083,Z2083⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4819 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4981,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1222 86),Z5844,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z7801 u52 52) u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3707⟩,⟨⟨(R u65 Z421 65),(R Z5151 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1637,(R (R (R Z6804 u52 52) u68 68) u116 116),Z1637,Z1637⟩,Z2596,(R Z3998 u76 76)⟩,⟨⟨Z691,(R (R Z5386 u90 90) u117 117),Z691,Z691⟩,⟨Z1871,Z7154,Z1871,Z1871⟩,(R u57 Z2947 57),Z4682⟩,⟨⟨(R u86 Z897 86),(R Z5548 u93 93),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7524 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3375,(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5039,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z6022 u52 52) u68 68) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),(R (R (R Z7848 u52 52) u104 104) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3763⟩,⟨⟨Z484,(R (R Z5313 u90 90) u93 93),Z484,Z484⟩,⟨(R u65 Z1695 65),(R (R Z6851 u68 68) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2660 u116 116),(R Z4130 u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5410 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1955,(R Z7253 u28 28),Z1955,Z1955⟩,Z3018,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z971,(R (R Z5582 u93 93) u117 117),Z971,Z971⟩,⟨Z2196,(R (R Z7616 u52 52) u116 116),Z2196,Z2196⟩,Z3427,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4937 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5716 u127 127),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2243,(R (R (R Z7739 u28 28) u52 52) u116 116),Z2243,Z2243⟩,Z3519⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z6721 u28 28) u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2472,Z3854⟩,⟨⟨Z547,(R (R (R Z5339 u90 90) u93 93) u127 127),Z547,Z547⟩,⟨(R Z1762 u100 100),(R (R Z6957 u52 52) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2827,(R Z4304 u90 90)⟩,⟨⟨Z794,Z5461,Z794,Z794⟩,⟨(R u71 Z2021 71),Z7398,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4796 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4962 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z5776,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2259 36),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3620⟩,⟨⟨(R u7 Z341 7),(R Z5116 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1572,(R (R (R Z6762 u52 52) u68 68) u116 116),Z1572,Z1572⟩,(R u121 Z2535 121),(R Z3895 u76 76)⟩,⟨⟨(R Z646 u93 93),(R Z5371 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u36 Z1822 36),(R (R Z7093 u52 52) u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4434⟩,⟨⟨(R u65 Z845 65),(R Z5518 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2099 57),Z7470,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3323,(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5856 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z7817 u52 52) u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3715⟩,⟨⟨(R u65 Z428 65),(R Z5160 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1653 u94 94),(R (R (R Z6816 u52 52) u68 68) u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2610 u116 116),(R Z4022 u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z5397 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u109 Z1899 109),(R (R Z7168 u52 52) u116 116),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u121 Z2952 121),(R Z4711 u117 117)⟩,⟨⟨Z926,(R Z5557 u93 93),Z926,Z926⟩,⟨Z2164,(R (R (R Z7559 u52 52) u104 104) u116 116),Z2164,Z2164⟩,Z3384,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨Z269,(R Z5050 u127 127),Z269,Z269⟩,⟨Z1370,(R Z6310 u28 28),Z1370,Z1370⟩,Z2406,Z3780⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5320 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1706,(R Z6860 u68 68),Z1706,Z1706⟩,(R Z2664 u116 116),(R Z4145 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1971 u104 104),(R Z7267 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z3022 57),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5601,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2210,(R (R Z7628 u52 52) u116 116),Z2210,Z2210⟩,Z3434,(R Z4895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4942 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z5741,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2247 36),(R (R Z7743 u28 28) u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3545⟩,⟨⟨(R u71 Z329 71),(R Z5097 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z6741 u68 68),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2481,Z3861⟩,⟨⟨Z553,(R Z5345 u90 90),Z553,Z553⟩,⟨(R u36 Z1771 36),(R Z6995 u28 28),(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2834,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z804,Z5491,Z804,Z804⟩,⟨(R u36 Z2036 36),(R (R Z7421 u52 52) u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R Z3119 u116 116) u128 128),(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4970 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),Z5780,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2269,(R (R (R Z7768 u28 28) u52 52) u116 116),Z2269,Z2269⟩,Z3653⟩,⟨⟨(R u71 Z362 71),(R (R Z5123 u84 84) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6782 u68 68),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 Z2548 121),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z663,(R Z5376 u90 90),Z663,Z663⟩,⟨(R u36 Z1829 36),(R Z7129 u28 28),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R Z2928 u104 104) u128 128),Z4534⟩,⟨⟨(R u65 Z853 65),(R Z5535 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),(R (R Z7486 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341,(R Z4835 u76 76)⟩⟩,⟨⟨⟨Z162,Z5010,Z162,Z162⟩,⟨(R u30 Z1293 30),(R Z5864 u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7827,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3722⟩,⟨⟨Z452,(R Z5180 u84 84),Z452,Z452⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z6837 u52 52) u68 68) u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2632,(R Z4038 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5401 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1925,(R Z7197 u104 104),Z1925,Z1925⟩,(R u121 Z2957 121),(R Z4736 u76 76)⟩,⟨⟨Z943,(R Z5569 u93 93),Z943,Z943⟩,⟨Z2175,Z7584,Z2175,Z2175⟩,Z3390,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R (R Z5073 u84 84) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1375,(R (R Z6486 u52 52) u116 116),Z1375,Z1375⟩,Z2420,Z3803⟩,⟨⟨Z503,(R Z5325 u90 90),Z503,Z503⟩,⟨(R u36 Z1726 36),(R Z6866 u68 68),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2740 u54 54) u61 61),(R Z4162 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5418 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1975,(R (R Z7276 u52 52) u116 116),Z1975,Z1975⟩,(R u57 Z3032 57),(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R Z1046 u22 22),(R Z5607 u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2220,(R (R Z7683 u52 52) u116 116),Z2220,Z2220⟩,Z3447,(R Z4901 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4907 u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1114 86),(R Z5639 u117 117),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2236,(R Z7723 u104 104),Z2236,Z2236⟩,Z3472⟩,⟨⟨(R u7 Z317 7),(R (R Z5079 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1390,(R (R Z6622 u52 52) u116 116),Z1390,Z1390⟩,(R u109 Z2438 109),Z3826⟩,⟨⟨Z535,(R (R Z5331 u90 90) u93 93),Z535,Z535⟩,⟨Z1755,(R (R (R (R Z6876 u52 52) u68 68) u104 104) u116 116),Z1755,Z1755⟩,(R u126 Z2812 126),(R Z4269 u90 90)⟩,⟨⟨Z776,(R Z5428 u93 93),Z776,Z776⟩,⟨(R u7 Z1990 7),(R Z7297 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121),(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4948 u90 90) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z5747 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,(R (R Z7749 u28 28) u104 104),Z2252,Z2252⟩,Z3570⟩,⟨⟨Z334,(R (R Z5108 u84 84) u93 93),Z334,Z334⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z6747 u68 68),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,(R (R Z2504 u104 104) u128 128),Z3875⟩,⟨⟨(R Z569 u28 28),(R Z5350 u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1808,(R Z7043 u28 28),Z1808,Z1808⟩,(R Z2874 u117 117),(R Z4397 u93 93)⟩,⟨⟨(R Z809 u76 76),(R Z5510 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z2048 36),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u126 Z3207 126),(R (R Z4815 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4977 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1203 u22 22),Z5800,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R Z7789 u52 52) u104 104) u116 116),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3670⟩,⟨⟨(R u1 Z398 1),(R (R Z5144 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1608 30),(R (R (R Z6791 u52 52) u68 68) u116 116),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z680,(R (R Z5381 u90 90) u127 127),Z680,Z680⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R Z7143 u52 52) u116 116),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R u57 Z2941 57),Z4602⟩,⟨⟨Z868,(R (R Z5541 u93 93) u127 127),Z868,Z868⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7518,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3357,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5019,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,(R (R Z5871 u117 117) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2386 126),(R (R Z7838 u52 52) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3759⟩,⟨⟨Z461,(R (R Z5187 u84 84) u117 117),Z461,Z461⟩,⟨(R u65 Z1689 65),(R (R Z6844 u28 28) u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2655,Z4116⟩,⟨⟨(R u7 Z723 7),(R (R Z5407 u90 90) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7249 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4742 u76 76)⟩,⟨⟨(R Z967 u84 84),(R (R Z5576 u93 93) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2187,Z7601,Z2187,Z2187⟩,Z3422,(R (R Z4875 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4915 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5649 u117 117) u127 127),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2240,(R (R Z7736 u28 28) u104 104),Z2240,Z2240⟩,Z3505⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z6682 u52 52) u104 104) u116 116),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2459,Z3830⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1759 u100 100),(R (R (R Z6883 u52 52) u68 68) u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 (R u86 Z2818 86) 126),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨Z782,Z5436,Z782,Z782⟩,⟨(R u7 Z1997 7),(R Z7372 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4952 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z5759,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2256 36),(R (R Z7754 u28 28) u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3611⟩,⟨⟨(R u7 Z338 7),(R (R Z5112 u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1560,(R (R Z6759 u68 68) u104 104),Z1560,Z1560⟩,(R u57 Z2512 57),Z3883⟩,⟨⟨(R Z621 u45 45),(R Z5367 u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1816 u100 100),(R Z7072 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2878,(R Z4411 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5515 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2086 57),(R Z7463 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4820 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1223 86),Z5850,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u109 Z2332 109),(R (R (R Z7810 u52 52) u104 104) u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3708⟩,⟨⟨(R u65 Z422 65),(R (R Z5156 u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1638,(R (R Z6808 u28 28) u68 68),Z1638,Z1638⟩,Z2605,(R Z4006 u76 76)⟩,⟨⟨Z696,(R Z5387 u90 90),Z696,Z696⟩,⟨Z1874,(R (R Z7156 u52 52) u116 116),Z1874,Z1874⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4683⟩,⟨⟨(R u86 Z909 86),(R Z5549 u93 93),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R Z2160 u58 58),(R (R (R Z7529 u28 28) u52 52) u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3376,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5040,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1365 u28 28),(R (R Z6094 u52 52) u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),(R (R Z7851 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3775⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5314 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R Z6853 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2661 u116 116),(R (R Z4133 u84 84) u93 93)⟩,⟨⟨(R u71 Z739 71),(R (R Z5411 u90 90) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1956,(R Z7254 u28 28),Z1956,Z1956⟩,(R u57 Z3019 57),(R Z4748 u76 76)⟩,⟨⟨Z973,(R (R (R Z5583 u93 93) u117 117) u127 127),Z973,Z973⟩,⟨Z2198,(R Z7623 u104 104),Z2198,Z2198⟩,Z3428,(R Z4891 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4938 u90 90) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5732,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u36 Z2244 36),(R Z7740 u28 28),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3521⟩,⟨⟨(R u71 Z326 71),(R (R Z5088 u84 84) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1449 30),(R (R (R Z6729 u52 52) u68 68) u116 116),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R (R Z2475 u46 46) u64 64),Z3858⟩,⟨⟨Z548,(R Z5341 u90 90),Z548,Z548⟩,⟨(R Z1764 u100 100),(R (R Z6969 u52 52) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2828,(R Z4305 u90 90)⟩,⟨⟨Z798,(R Z5463 u127 127),Z798,Z798⟩,⟨(R u71 Z2022 71),Z7400,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4966 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z5777,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2260 36),(R Z7763 u28 28),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3644⟩,⟨⟨(R u7 Z342 7),(R Z5117 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1574,(R (R (R Z6777 u52 52) u68 68) u116 116),Z1574,Z1574⟩,(R u121 Z2541 121),(R Z3903 u84 84)⟩,⟨⟨Z652,(R (R Z5372 u90 90) u127 127),Z652,Z652⟩,⟨(R u36 Z1823 36),(R (R Z7105 u52 52) u116 116),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4445⟩,⟨⟨(R u65 Z847 65),(R Z5519 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2112 121),(R (R Z7472 u52 52) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5857 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7823 u104 104),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3716⟩,⟨⟨(R u65 Z430 65),(R Z5172 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z6827 u52 52) u68 68) u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2611,(R Z4024 u76 76)⟩,⟨⟨(R Z703 u94 94),(R Z5398 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u109 Z1902 109),(R (R Z7170 u52 52) u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u121 Z2953 121),Z4722⟩,⟨⟨Z938,(R (R Z5558 u93 93) u127 127),Z938,Z938⟩,⟨Z2166,(R (R Z7562 u52 52) u116 116),Z2166,Z2166⟩,Z3385,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5051 u117 117),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1372,(R (R Z6342 u52 52) u116 116),Z1372,Z1372⟩,Z2407,Z3782⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5321 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1712,(R (R (R Z6861 u52 52) u68 68) u116 116),Z1712,Z1712⟩,Z2665,(R Z4147 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5415 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1972 u104 104),(R (R Z7270 u52 52) u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z3029 57),(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5602,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2212,(R (R Z7632 u52 52) u116 116),Z2212,Z2212⟩,Z3443,(R (R Z4897 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4943 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z5742 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,(R Z7744 u28 28),Z2248,Z2248⟩,Z3547⟩,⟨⟨(R u71 Z330 71),(R (R Z5101 u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z6743 u68 68) u104 104),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2487,Z3862⟩,⟨⟨Z555,(R Z5346 u90 90),Z555,Z555⟩,⟨(R u36 Z1773 36),(R (R Z6996 u28 28) u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2836,Z4330⟩,⟨⟨(R Z805 u76 76),(R Z5493 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z2041 36),(R Z7444 u28 28),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R Z3120 u128 128),(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4972 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z5782 u127 127),Z1182,Z1182⟩,⟨Z2271,Z7769,Z2271,Z2271⟩,Z3654⟩,⟨⟨(R u71 Z363 71),(R (R Z5126 u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z6783 u28 28) u68 68),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R Z2556 u117 117),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u30 Z664 30),(R Z5377 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1831 36),(R Z7130 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4539 u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5536 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7491 u28 28),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3351,(R Z4836 u76 76)⟩⟩,⟨⟨⟨Z194,Z5015,Z194,Z194⟩,⟨(R u30 Z1305 30),(R (R Z5865 u117 117) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z7828 u52 52) u116 116),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3754⟩,⟨⟨Z453,(R Z5181 u84 84),Z453,Z453⟩,⟨(R u1 Z1672 1),(R (R Z6839 u28 28) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2634 u52 52),(R Z4042 u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R Z5402 u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1928,(R (R Z7200 u52 52) u116 116),Z1928,Z1928⟩,(R u121 Z2961 121),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨Z958,(R (R Z5571 u93 93) u127 127),Z958,Z958⟩,⟨Z2177,(R (R Z7586 u52 52) u116 116),Z2177,Z2177⟩,Z3412,(R Z4870 u76 76)⟩⟩,⟨⟨⟨Z291,(R (R (R Z5074 u84 84) u90 90) u93 93),Z291,Z291⟩,⟨Z1376,(R Z6542 u28 28),Z1376,Z1376⟩,(R Z2423 u45 45),Z3805⟩,⟨⟨Z514,(R (R Z5326 u90 90) u127 127),Z514,Z514⟩,⟨Z1729,(R (R (R Z6867 u52 52) u68 68) u116 116),Z1729,Z1729⟩,(R (R Z2741 u54 54) u61 61),(R Z4254 u90 90)⟩,⟨⟨Z758,(R Z5420 u93 93),Z758,Z758⟩,⟨(R Z1976 u104 104),(R Z7284 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3033 57),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z1049,(R Z5616 u127 127),Z1049,Z1049⟩,⟨Z2222,(R Z7688 u28 28),Z2222,Z2222⟩,Z3452,(R (R Z4902 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4908 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z1115 86),Z5640,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2237,(R (R (R Z7725 u52 52) u104 104) u116 116),Z2237,Z2237⟩,Z3489⟩,⟨⟨(R u71 Z318 71),(R (R Z5081 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1391,(R Z6634 u104 104),Z1391,Z1391⟩,(R u109 Z2440 109),Z3827⟩,⟨⟨Z538,(R (R Z5333 u90 90) u93 93),Z538,Z538⟩,⟨Z1756,(R Z6878 u68 68),Z1756,Z1756⟩,(R u126 (R u86 Z2813 86) 126),(R Z4271 u90 90)⟩,⟨⟨Z777,(R Z5429 u93 93),Z777,Z777⟩,⟨(R u7 Z1993 7),(R Z7302 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3058 121),(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4949 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2253 36),(R Z7750 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3572⟩,⟨⟨(R u7 Z335 7),(R (R Z5109 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R (R Z6754 u28 28) u68 68),Z1553,Z1553⟩,(R (R Z2506 u104 104) u128 128),Z3880⟩,⟨⟨(R Z571 u28 28),(R (R Z5351 u90 90) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1813 u100 100),Z7045,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2875 u117 117) u127 127),(R Z4399 u93 93)⟩,⟨⟨(R Z810 u76 76),(R Z5511 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z2049 36),(R Z7456 u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z4978 u93 93) u127 127),Z88,Z88⟩,⟨(R u86 Z1210 86),Z5840,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z7792 u52 52) u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3672⟩,⟨⟨(R u65 Z415 65),(R Z5145 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1609 30),(R (R Z6796 u28 28) u68 68),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z683,(R Z5383 u90 90),Z683,Z683⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R Z7150 u52 52) u116 116),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,(R u57 Z2945 57),Z4654⟩,⟨⟨Z879,(R Z5544 u93 93),Z879,Z879⟩,⟨Z2136,(R (R Z7520 u52 52) u116 116),Z2136,Z2136⟩,Z3372,(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5020 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1361,(R Z5872 u127 127),Z1361,Z1361⟩,⟨(R u126 Z2388 126),(R Z7843 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3760⟩,⟨⟨Z462,(R (R (R Z5189 u84 84) u117 117) u127 127),Z462,Z462⟩,⟨(R u65 Z1692 65),(R (R Z6845 u28 28) u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2657,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z5408 u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7250 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4745 u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5579 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2188,Z7605,Z2188,Z2188⟩,Z3424,(R Z4883 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4917 u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5652 u127 127),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2241,(R Z7737 u28 28),Z2241,Z2241⟩,Z3509⟩,⟨⟨(R u71 Z322 71),(R (R Z5085 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6694 u52 52) u116 116),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2461,Z3831⟩,⟨⟨(R Z544 u76 76),(R (R Z5337 u90 90) u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1760 u100 100),(R Z6922 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2825,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z787,Z5441,Z787,Z787⟩,⟨(R u71 Z2016 71),(R (R (R Z7390 u52 52) u104 104) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4956,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z5768,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2257 36),(R (R Z7759 u28 28) u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3613⟩,⟨⟨(R u7 Z339 7),(R (R Z5113 u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1566,(R Z6760 u68 68),Z1566,Z1566⟩,(R u57 Z2518 57),Z3884⟩,⟨⟨(R u109 Z629 109),(R (R Z5369 u90 90) u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1817,(R Z7077 u104 104),Z1817,Z1817⟩,Z2888,(R Z4415 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5516 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2091 57),(R (R Z7466 u52 52) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1233 u84 84),(R Z5853 u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u109 Z2334 109),(R (R Z7813 u52 52) u116 116),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3712⟩,⟨⟨(R u65 Z424 65),(R Z5158 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1640,(R Z6814 u68 68),Z1640,Z1640⟩,(R Z2607 u116 116),(R Z4010 u76 76)⟩,⟨⟨(R Z699 u94 94),(R Z5388 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1893 u45 45),(R Z7163 u104 104),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z2949 121),Z4698⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5550 u93 93) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7532,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3378,(R Z4862 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5047 u117 117),Z247,Z247⟩,⟨Z1368,(R Z6150 u104 104),Z1368,Z1368⟩,(R u126 Z2394 126),Z3776⟩,⟨⟨(R Z488 u76 76),(R Z5316 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1700 65),(R (R (R Z6854 u52 52) u68 68) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2662 u116 116),(R Z4137 u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z5412 u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1957,(R (R (R Z7255 u28 28) u52 52) u116 116),Z1957,Z1957⟩,(R u57 Z3020 57),(R Z4749 u76 76)⟩,⟨⟨Z976,(R Z5584 u93 93),Z976,Z976⟩,⟨Z2207,(R (R (R Z7625 u52 52) u104 104) u116 116),Z2207,Z2207⟩,Z3430,(R (R Z4893 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4939 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z5733,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,(R Z7741 u28 28),Z2245,Z2245⟩,Z3522⟩,⟨⟨(R u71 Z327 71),(R Z5089 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1461,(R (R Z6738 u28 28) u68 68),Z1461,Z1461⟩,(R (R Z2477 u46 46) u64 64),Z3859⟩,⟨⟨Z550,(R Z5342 u90 90),Z550,Z550⟩,⟨Z1765,(R Z6992 u28 28),Z1765,Z1765⟩,Z2830,(R Z4307 u90 90)⟩,⟨⟨Z799,Z5474,Z799,Z799⟩,⟨(R u71 Z2023 71),(R (R Z7409 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3107,(R (R (R Z4798 u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4968 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),(R Z5778 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,(R (R (R Z7764 u28 28) u52 52) u116 116),Z2261,Z2261⟩,Z3645⟩,⟨⟨(R u7 Z343 7),(R Z5120 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1584,(R Z6779 u68 68),Z1584,Z1584⟩,(R u121 Z2542 121),Z3915⟩,⟨⟨Z653,(R Z5373 u90 90),Z653,Z653⟩,⟨(R u36 Z1825 36),(R (R Z7126 u52 52) u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),Z4518⟩,⟨⟨(R u65 Z849 65),(R (R Z5520 u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R (R Z7481 u52 52) u104 104) u116 116),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3335,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5005,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u121 Z1277 121),(R (R Z5859 u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7824 u104 104),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3718⟩,⟨⟨Z436,(R Z5175 u84 84),Z436,Z436⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6829 u28 28) u68 68),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2612 u116 116),(R Z4026 u76 76)⟩,⟨⟨(R Z704 u94 94),(R (R Z5399 u90 90) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1920 u117 117),(R (R Z7172 u52 52) u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2955 121),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z940,(R Z5566 u93 93),Z940,Z940⟩,⟨Z2171,(R (R Z7566 u52 52) u116 116),Z2171,Z2171⟩,Z3386,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u86 Z285 86),(R (R Z5053 u117 117) u127 127),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1373,(R (R Z6394 u52 52) u116 116),Z1373,Z1373⟩,Z2409,Z3784⟩,⟨⟨Z493,(R (R Z5323 u90 90) u117 117),Z493,Z493⟩,⟨(R u36 Z1723 36),(R (R Z6864 u68 68) u104 104),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2732,(R Z4150 u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z5416 u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1973 u104 104),(R Z7273 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z3030 57),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z1023,(R Z5604 u117 117),Z1023,Z1023⟩,⟨Z2217,(R (R (R Z7650 u28 28) u52 52) u116 116),Z2217,Z2217⟩,Z3445,(R (R Z4898 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4945 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z5743 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2249,(R Z7745 u28 28),Z2249,Z2249⟩,Z3564⟩,⟨⟨(R u71 Z331 71),(R (R Z5102 u84 84) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6744 u68 68),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2493,Z3863⟩,⟨⟨Z557,(R Z5347 u90 90),Z557,Z557⟩,⟨Z1791,(R (R Z7020 u52 52) u116 116),Z1791,Z1791⟩,Z2843,Z4334⟩,⟨⟨(R Z806 u76 76),Z5500,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z2042 36),(R Z7445 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z3123 u116 116) u128 128),(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4973 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1189,(R Z5783 u117 117),Z1189,Z1189⟩,⟨Z2274,(R (R Z7774 u52 52) u116 116),Z2274,Z2274⟩,Z3656⟩,⟨⟨(R u71 Z368 71),(R Z5138 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1604 u127 127),(R Z6786 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2560,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u30 Z666 30),(R (R Z5378 u90 90) u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u36 Z1833 36),(R (R Z7132 u28 28) u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),Z4542⟩,⟨⟨(R u65 Z856 65),(R (R Z5538 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2123 121),Z7497,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352,(R (R Z4837 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5016,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5866,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z7830 u52 52) u116 116),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3756⟩,⟨⟨Z456,(R (R Z5182 u84 84) u127 127),Z456,Z456⟩,⟨(R u1 Z1674 1),(R (R Z6840 u28 28) u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2635 u52 52),(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5404 u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1931,Z7224,Z1931,Z1931⟩,(R u121 Z2962 121),(R Z4738 u76 76)⟩,⟨⟨Z961,(R (R Z5573 u93 93) u117 117),Z961,Z961⟩,⟨Z2183,(R Z7590 u28 28),Z2183,Z2183⟩,Z3413,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u86 Z292 86),(R (R Z5075 u84 84) u90 90),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1379,(R Z6554 u28 28),Z1379,Z1379⟩,(R u109 Z2428 109),Z3806⟩,⟨⟨Z515,(R (R Z5327 u90 90) u93 93),Z515,Z515⟩,⟨Z1743,(R (R (R Z6872 u52 52) u68 68) u116 116),Z1743,Z1743⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z770,(R Z5424 u93 93),Z770,Z770⟩,⟨(R u7 Z1984 7),(R (R (R Z7285 u52 52) u104 104) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57),(R (R Z4784 u76 76) u90 90)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5635,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2223,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2223,Z2223⟩,Z3469,(R (R Z4903 u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19504 ok19504)
