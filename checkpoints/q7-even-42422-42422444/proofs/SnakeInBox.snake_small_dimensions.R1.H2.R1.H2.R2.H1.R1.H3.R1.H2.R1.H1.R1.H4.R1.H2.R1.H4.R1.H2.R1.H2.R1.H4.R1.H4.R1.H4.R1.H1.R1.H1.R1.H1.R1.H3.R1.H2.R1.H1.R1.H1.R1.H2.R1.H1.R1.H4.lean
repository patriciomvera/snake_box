import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348502523956) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 9150503889449974857772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535388921869) (lf 1130507969201946632) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 8781397851398063046664) (lf 2056419) (lf 2056419))) (node (node (lf 9731907717) (lf 125351439925259) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693907596) (lf 123151745499188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9002984002601856041108) (lf 1130534358286712852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293453) (lf 104465953177632) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 1117009263874179096) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1026932871938015290) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315920) (lf 1130511269615927332) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 130854232637544) (lf 3293511) (lf 3293511))) (node (node (lf 86871888846986) (lf 8855301932278463594524) (lf 86871888846986) (lf 86871888846986)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801067) (lf 134705074077790) (lf 61030076801067) (lf 61030076801067)) (lf 3408255))) (node (node (node (lf 1138821) (lf 125351036928011) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 1035922479409578028) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 134699569905676) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 828743704692031500) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 94561892663320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1080990361923141684) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568621060294) (lf 134700241584150) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3277079) (lf 101166076461092) (lf 3277079) (lf 3277079))) (node (node (lf 46731190542357) (lf 136347495776280) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341803) (lf 1035951066443415610) (lf 4228341803) (lf 4228341803)) (node (lf 7181459491) (lf 134702523793446) (lf 7181459491) (lf 7181459491)) (lf 3178841)) (node (node (lf 120956816359564) (lf 8486511165991677591580) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907840311491) (lf 1026937270387376212) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211047) (lf 138001863278660) (lf 7584211047) (lf 7584211047)) (lf 116557561364504))) (node (node (node (lf 872488965) (lf 1026926274868150279) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 112155286782004) (lf 7046832137) (lf 7046832137)) (node (lf 62127843434573) (lf 134699570298892) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056413) (lf 101164465651724) (lf 2056413) (lf 2056413))) (node (node (lf 81605370723245044590002182) (lf 7113965592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7583703057) (lf 7822284278442500816950) (lf 7583703057) (lf 7583703057)) (node (lf 1843417) (lf 1130525562596212762) (lf 1843417) (lf 1843417)) (node (lf 3260711) (lf 91266445082662) (lf 3260711) (lf 3260711))) (node (node (lf 84022336846697872777953286) (lf 954848888547082268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 918839884214009920) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 1130511270018580522) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424613)) (node (node (lf 14966579351) (lf 1008900880973856812) (lf 14966579351) (lf 14966579351)) (node (lf 1630403) (lf 9150612004428334268512) (lf 1630403) (lf 1630403)) (node (lf 1080995317645164718) (lf 138003205521488) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 85769020735499))) (node (node (node (lf 13221601413) (lf 1117009265149542484) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1080969471201902644) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1130500273425743892) (lf 14295916691) (lf 14295916691)) (node (lf 3285391) (lf 855785094202769428) (lf 3285391) (lf 3285391))) (node (node (lf 1187857) (lf 136347495383064) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 8855446061760190873654) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 16844980256) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 891817192172601406) (lf 3522871) (lf 3522871))) (node (node (lf 18143619751945) (lf 864776894657544220) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144030826654) (lf 9150593972437638709312) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365720846534) (lf 1130522265537675312) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023)) (node (node (lf 3422904355) (lf 954857684640153644) (lf 3422904355) (lf 3422904355)) (node (lf 50032947060803) (lf 1103463281693196296) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 8191020976244990836744) (lf 974947) (lf 974947)) (lf 105557411659783)))) (node (node (node (node (lf 548869) (lf 100064886734902) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 9150539918246993887276) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 1130514566271811592) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 891813890416492552) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 85765396856856) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 131948912263220) (lf 3288719403) (lf 3288719403)) (node (lf 14967054535) (lf 1103472078725873686) (lf 14967054535) (lf 14967054535)) (node (lf 3244303) (lf 122058139484192) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 1026943867054456856) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1008922871206674490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709958095064) (lf 134701180911652) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260747) (lf 1071965570348154950) (lf 3260747) (lf 3260747))) (node (node (lf 18143888236565) (lf 8486421093999130017820) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1035940071595622476) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 138004682702958) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9328607239))) (node (node (node (lf 1138823) (lf 9060565050) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 9150666019036560490540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 1103473177566429196) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 7453151215494289850380) (lf 2023655) (lf 2023655))) (node (node (lf 112710479093893) (lf 1008900880973791256) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 1117024657037197364) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568620961942) (lf 1130493676758532122) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3195163) (lf 765703203097755686) (lf 3195163) (lf 3195163))) (node (node (lf 83417800140907063963435012) (lf 774704901707366428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576050203) (lf 1035953265466703930) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1130512369261789222) (lf 15504007363) (lf 15504007363)) (lf 3391835)) (node (node (lf 4228128799) (lf 1026906484061798428) (lf 4228128799) (lf 4228128799)) (node (lf 15369674949) (lf 8855473099850629562452) (lf 15369674949) (lf 15369674949)) (node (lf 61030076833871) (lf 1130514570432561222) (lf 61030076833871) (lf 61030076833871)) (lf 126452897726488))) (node (node (node (lf 1409392645) (lf 1080969471201902603) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 125351036928052) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192721) (lf 134699570495500) (lf 62128917192721) (lf 62128917192721)) (node (lf 137455329968348) (lf 828744804740546580) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1433745) (lf 864791188308672536) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 8486367065097252634678) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711885013) (lf 137999715434528) (lf 16711885013) (lf 16711885013)) (node (lf 3195179) (lf 101166479114282) (lf 3195179) (lf 3195179))) (node (node (lf 10256632915856606773254) (lf 1035913683047710748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 8486457142587358347328) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 1130522265135022122) (lf 1892455) (lf 1892455)) (lf 3359079)) (node (node (lf 35736342732825) (lf 1080958476085526572) (lf 35736342732825) (lf 35736342732825)) (node (lf 1892551) (lf 9150666047623862812768) (lf 1892551) (lf 1892551)) (node (lf 62129856913457) (lf 16845176912) (lf 62129856913457) (lf 62129856913457)) (lf 94567328596012))) (node (node (node (lf 1105927) (lf 126453166162010) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1026932871938015284) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 1103489670777962516) (lf 48933972369429) (lf 48933972369429)) (node (lf 3514795) (lf 891794097059708948) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 1080969471201902616) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 1080963973644107830) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034719) (lf 16442523680) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309887) (lf 104465953521726) (lf 3309887) (lf 3309887))) (node (node (lf 32437539397651) (lf 1008892084880883740) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592289) (lf 1035933474525855808) (lf 4362592289) (lf 4362592289)) (node (lf 1108016365720617126) (lf 1130534360165761072) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375481)) (node (node (lf 15235063971) (lf 1035922479140782124) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 1130488177992351752) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 675614717875765256) (lf 811059) (lf 811059)) (lf 116557561364532)))) (node (node (node (node (lf 155659) (lf 116557292929082) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1080958476085837868) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 1130525561388253192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007269) (lf 1071931485487693832) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 85767946993688) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 123152416636980) (lf 3154468903) (lf 3154468903)) (node (lf 16577667223) (lf 1130500273559961622) (lf 16577667223) (lf 16577667223)) (node (lf 3178773) (lf 6494001601647080685604) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 1117015860944044056) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1117009263874179130) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 1103503965503078436) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 130849266532432) (lf 3211601) (lf 3211601))) (node (node (lf 18143888187405) (lf 8486457122796149047324) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 138001460625470) (lf 16175177901) (lf 16175177901)) (lf 3489857547))) (node (node (node (lf 1204363) (lf 131948912001035) (lf 1204363) (lf 1204363)) (node (lf 2617548809) (lf 954863182198259764) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 134702523580428) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264484952) (lf 666609717644263436) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7526974222789667537028) (lf 3892740120) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 100061598400566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287332377) (lf 134702523695130) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178785) (lf 882806693175001126) (lf 3178785) (lf 3178785))) (node (node (lf 85771907383428) (lf 774704903854850076) (lf 85771907383428) (lf 85771907383428)) (node (lf 483357) (lf 126450951569466) (lf 483357) (lf 483357)) (node (lf 57731139018789) (lf 1130525563401519142) (lf 57731139018789) (lf 57731139018789)) (lf 3277151)) (node (node (lf 6375596059) (lf 1080949679992946716) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 1035951066443415642) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927727) (lf 138001997692998) (lf 7449927727) (lf 7449927727)) (lf 85771235524636))) (node (node (node (lf 4630683653) (lf 1008918476045942860) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 136347495383092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 1130488178797658132) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 210014640521278) (lf 999880487445200916) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1695883) (lf 112155286781976) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 9150503894947532996662) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 16443179040) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326251) (lf 101166881570864) (lf 3326251) (lf 3326251))) (node (node (lf 12282224791) (lf 7527091322972686172188) (lf 12282224791) (lf 12282224791)) (node (lf 4228341791) (lf 1026926274868363328) (lf 4228341791) (lf 4228341791)) (node (lf 56631493189671) (lf 1130534359763107882) (lf 56631493189671) (lf 56631493189671)) (lf 3391851)) (node (node (lf 53330676293657) (lf 7822239236948668891180) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564253833) (lf 1080989262411546724) (lf 14564253833) (lf 14564253833)) (node (lf 1657386792662138928) (lf 1130534362850115672) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1008900883591462956))) (node (node (node (lf 581639) (lf 136348502523994) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1117004865827602484) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 134700107169812) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211529) (lf 82470351667222) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 1008918473160097816) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 1008911876090232890) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101321423) (lf 1130494776941264932) (lf 15101321423) (lf 15101321423)) (node (lf 3195205) (lf 108864000032838) (lf 3195205) (lf 3195205))) (node (node (lf 50031738707987) (lf 1080949679992553500) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624272048) (lf 8265096220299510841420) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047274597) (lf 134703463465030) (lf 7047274597) (lf 7047274597)) (lf 3473785)) (node (node (lf 12013887651) (lf 7822284272944942678060) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1130493675550572552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 6125057697579801018376) (lf 2056437) (lf 2056437)) (lf 123154631229492)))) (node (node (node (node (lf 548883) (lf 123151745236999) (lf 548883) (lf 548883)) (node (lf 6912663591) (lf 9150593961442522431532) (lf 6912663591) (lf 6912663591)) (node (lf 8707854107422429315212) (lf 1103463281961631756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 24740152582149) (lf 85769020735512) (lf 24740152582149) (lf 24740152582149)) (node (lf 7449468967) (lf 125351439925300) (lf 7449468967) (lf 7449468967)) (node (lf 16577716423) (lf 1130512368188047382) (lf 16577716423) (lf 16577716423)) (node (lf 3326229) (lf 828759099465662500) (lf 3326229) (lf 3326229))) (node (node (lf 29138736029715) (lf 126450951569432) (lf 29138736029715) (lf 29138736029715)) (node (lf 136352328261814) (lf 7114276922) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806307) (lf 1130534359360454692) (lf 6778806307) (lf 6778806307)) (lf 3375445)) (node (node (lf 86321998758028) (lf 1035913683048022044) (lf 86321998758028) (lf 86321998758028)) (node (lf 11953868503918561476612) (lf 8486511196778003169364) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1957999) (lf 138001460822078) (lf 1957999) (lf 1957999)) (lf 9060171800))) (node (node (node (lf 1597587) (lf 954868679756480523) (lf 1597587) (lf 1597587)) (node (lf 7046750217) (lf 1035927976698888244) (lf 7046750217) (lf 7046750217)) (node (lf 14966972615) (lf 1130511268005314572) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437720) (lf 828759097855049740) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 647185) (lf 6040223768) (lf 647185) (lf 647185)) (node (lf 62126769446959) (lf 100062672142390) (lf 62126769446959) (lf 62126769446959)) (node (lf 1549304248956297240) (lf 1130512368456482842) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3326241) (lf 972878685722574886) (lf 3326241) (lf 3326241))) (node (node (lf 954848892909928580) (lf 819740897712701468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 434221) (lf 136347495776314) (lf 434221) (lf 434221)) (node (lf 1603338648727093284) (lf 1130500274902138922) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3490145)) (node (node (lf 10671579287) (lf 864785690750517292) (lf 10671579287) (lf 10671579287)) (node (lf 1468216364241534982) (lf 1080990361923141722) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 131957436235982) (lf 1130525565817438282) (lf 131957436235982) (lf 131957436235982)) (lf 954848892238331932))) (node (node (node (lf 11074084997) (lf 1026937272601968724) (lf 11074084997) (lf 11074084997)) (node (lf 95669055742090) (lf 1008911876090232884) (lf 95669055742090) (lf 95669055742090)) (node (lf 5704933443) (lf 1130493676355878932) (lf 5704933443) (lf 5704933443)) (node (lf 3219847) (lf 8191102047635353419796) (lf 3219847) (lf 3219847))) (node (node (lf 1433759) (lf 125351036928024) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 100062672404534) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101305045) (lf 138001863180320) (lf 15101305045) (lf 15101305045)) (node (lf 3473717) (lf 972874282441506864) (lf 3473717) (lf 3473717))) (node (node (lf 48929945346069) (lf 8412535038512355262492) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691372703) (lf 8412724209487914467392) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526567) (lf 1130512369932877872) (lf 131407143526567) (lf 131407143526567)) (lf 3342703)) (node (node (lf 87046201075363972919787536) (lf 819749697295401004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13289160840) (lf 9150666050922397696102) (lf 13289160840) (lf 13289160840)) (node (lf 132507124990128) (lf 134706147213416) (lf 132507124990128) (lf 132507124990128)) (lf 1116987274916986924))) (node (node (node (lf 1630343) (lf 123152416636939) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1035944469373550644) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 1103503964429336596) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 101165136936982) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 1026937269984591896) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1080969471201902650) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018385) (lf 138001058660388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 12348883024) (lf 3162439) (lf 3162439))) (node (node (lf 85232590957989897410068490) (lf 8265006121918684200988) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1008918473160212556) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 16443179088) (lf 66528037642341) (lf 66528037642341)) (lf 3219847)) (node (node (lf 6778298403) (lf 9150449846254446313516) (lf 6778298403) (lf 6778298403)) (node (lf 112163810721930) (lf 1103478674856214536) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056439) (lf 8781388844198808289288) (lf 2056439) (lf 2056439)) (lf 9060565044))))) (node (node (node (node (node (lf 90117) (lf 136347495333899) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 8265096202707324796972) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1103489669972656136) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 828759097586614280) (lf 2056403) (lf 2056403))) (node (node (lf 79174032212100) (lf 1117019160485757030) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 125351037190196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 1130488178931875862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326221) (lf 108863999754272) (lf 3326221) (lf 3326221))) (node (node (lf 1812111379) (lf 125351037190168) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 1035940071326974010) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457315872) (lf 1103490771363348516) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 1071964470836527172) (lf 3342663) (lf 3342663))) (node (node (lf 85772310036618) (lf 9150449837458353291292) (lf 85772310036618) (lf 85772310036618)) (node (lf 13624713411) (lf 1026932872340865100) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 138003608961118) (lf 61030076604459) (lf 61030076604459)) (lf 3441023))) (node (node (node (lf 1204357) (lf 126450682773511) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 8855473077860397006892) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 137998104789004) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 7010429357724455305228) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136398098442) (lf 918828887084204056) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 1117019159478976564) (lf 16040468655) (lf 16040468655)) (node (lf 999917878626533526) (lf 137998776467478) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3293463) (lf 909817291662245924) (lf 3293463) (lf 3293463))) (node (node (lf 46732801155093) (lf 1117024657037197336) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341787) (lf 123152416636986) (lf 4228341787) (lf 4228341787)) (node (lf 15504023779) (lf 138001058676774) (lf 15504023779) (lf 15504023779)) (lf 3211609)) (node (node (lf 1302559) (lf 1008892085552283676) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 8855464092651374805076) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856897071) (lf 1130525565414785092) (lf 62129856897071) (lf 62129856897071)) (lf 123151744958471))) (node (node (node (lf 1409359877) (lf 1026926274868150283) (lf 1409359877) (lf 1409359877)) (node (lf 1333122667527847972) (lf 116553870164020) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 62128917192781) (lf 137998105182220) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007277) (lf 101164465848332) (lf 2007277) (lf 2007277))) (node (node (lf 1187979) (lf 131948911951896) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 864791190053584950) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711950553) (lf 137999044902938) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 1071947978161913894) (lf 3309863) (lf 3309863))) (node (node (lf 10256524826167014998022) (lf 85767947190300) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244535) (lf 8855355995265201438784) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099004218327990436) (lf 1130512369530224682) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381)) (node (node (lf 14966841503) (lf 1026915279751774252) (lf 14966841503) (lf 14966841503)) (node (lf 15503777987) (lf 8855473106447699329120) (lf 15503777987) (lf 15503777987)) (node (lf 131407076245678) (lf 134705073340496) (lf 131407076245678) (lf 131407076245678)) (lf 85771235967004))) (node (node (node (lf 11074183301) (lf 123154362794074) (lf 11074183301) (lf 11074183301)) (node (lf 3288703019) (lf 1116998268757737524) (lf 3288703019) (lf 3288703019)) (node (lf 1728707) (lf 134702523645972) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 972878684514615316) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 1026926274868150296) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8855464076158700388406) (lf 12282388627) (lf 12282388627)) (node (lf 14832738461) (lf 134704670638112) (lf 14832738461) (lf 14832738461)) (node (lf 3178813) (lf 909831590682116158) (lf 3178813) (lf 3178813))) (node (node (lf 48930482233365) (lf 918820090991296540) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015575691422) (lf 8486529200181396406336) (lf 105015575691422) (lf 105015575691422)) (node (lf 1108016365720846502) (lf 1130525564072607792) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091)) (node (node (lf 11208532131) (lf 94564040261676) (lf 11208532131) (lf 11208532131)) (node (lf 58829040083011) (lf 1130484879457419272) (lf 58829040083011) (lf 58829040083011)) (node (lf 974931) (lf 666607518621007880) (lf 974931) (lf 974931)) (lf 105557411659787)))) (node (node (node (node (lf 155655) (lf 864791188308672523) (lf 155655) (lf 155655)) (node (lf 125355399856260) (lf 1026915279752085548) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 134699301863432) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 972878683709308936) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 819740897712504856) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 136347495645236) (lf 3288719399) (lf 3288719399)) (node (lf 16577716441) (lf 1130493676490096662) (lf 16577716441) (lf 16577716441)) (node (lf 3260687) (lf 12348882976) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 1035951066443415576) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1035944469373550650) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101313244) (lf 137999715794980) (lf 15101313244) (lf 15101313244)) (node (lf 3342667) (lf 972888577166475338) (lf 3342667) (lf 3342667))) (node (node (lf 18143888236557) (lf 918820093004709916) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 8855473095452583051340) (lf 15235342531) (lf 15235342531)) (node (lf 1630361895557480490) (lf 1130511271360757822) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771235328024))) (node (node (node (lf 1204359) (lf 7114014731) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 100059450884148) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 1130494775330652172) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 666609716033650700) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552835717) (lf 1026915279751708696) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 864791188308705334) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568218308758) (lf 1130494776270176282) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244315) (lf 828759099599880230) (lf 3244315) (lf 3244315))) (node (node (lf 83418980732527781374738436) (lf 7084324429206577840156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532539) (lf 125351439925306) (lf 532539) (lf 532539)) (node (lf 15504007331) (lf 1130514568285077542) (lf 15504007331) (lf 15504007331)) (lf 3440987)) (node (node (lf 6375612447) (lf 8855464061865049227292) (lf 6375612447) (lf 6375612447)) (node (lf 14295801989) (lf 9150621005030519259220) (lf 14295801989) (lf 14295801989)) (node (lf 61030076833839) (lf 138001997496390) (lf 61030076833839) (lf 61030076833839)) (lf 9060565016))) (node (node (node (lf 2483134469) (lf 1116998269764829248) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 126450682773556) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502292496) (lf 1103512759985618956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7449862207) (lf 8191029990041315360788) (lf 7449862207) (lf 7449862207))) (node (node (lf 1695889) (lf 954863182198259736) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 864791191127326774) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 137999849668640) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 909820590197129258) (lf 3244331) (lf 3244331))) (node (node (lf 100615985488019) (lf 85769020932124) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 954868681233039424) (lf 4362592311) (lf 4362592311)) (node (lf 61029942616135) (lf 1130525563669954602) (lf 61029942616135) (lf 61029942616135)) (lf 3408231)) (node (node (lf 53328528777241) (lf 1116987273641361452) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 1035953265735155812) (lf 15503777987) (lf 15503777987)) (node (lf 62129856716849) (lf 138004682096720) (lf 62129856716849) (lf 62129856716849)) (lf 864785690750451723))) (node (node (node (lf 73735) (lf 7114276871) (lf 73735) (lf 73735)) (node (lf 3288703013) (lf 1035940071326974004) (lf 3288703013) (lf 3288703013)) (node (lf 46734814781461) (lf 1130511268542185492) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 909808493958610964) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 1116998268757737496) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 918839882200645690) (lf 1499191) (lf 1499191)) (node (lf 6510338127) (lf 16845176864) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 909834889216999492) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 1026906483658801180) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 8855473088855513284672) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 134702926594110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249)) (node (node (lf 11476983971) (lf 94565114003500) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 134699301470216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 101164196823048) (lf 679987) (lf 679987)) (lf 9060433972)))) (node (node (node (node (lf 286731) (lf 9060433978) (lf 286731) (lf 286731)) (node (lf 3691307043) (lf 1116987273641672748) (lf 3691307043) (lf 3691307043)) (node (lf 990904631520952460) (lf 134699302060040) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 5534689831825006821388) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 1008892084880637976) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1080987063388209204) (lf 4228243499) (lf 4228243499)) (node (lf 14967005383) (lf 134702523662358) (lf 14967005383) (lf 14967005383)) (node (lf 3195157) (lf 828753601907441700) (lf 3195157) (lf 3195157))) (node (node (lf 14161240211) (lf 1035953265466703896) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 123151745499194) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 1130525563267301412) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 999917871512141912) (lf 3244369) (lf 3244369))) (node (node (lf 2214830101) (lf 954848890023739420) (lf 2214830101) (lf 2214830101)) (node (lf 55531042086981) (lf 1035944469373599828) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 1130522266477199422) (lf 15906676941) (lf 15906676941)) (lf 9328558104))) (node (node (node (lf 1335435) (lf 136348502523962) (lf 1335435) (lf 1335435)) (node (lf 7046750245) (lf 100061598367796) (lf 7046750245) (lf 7046750245)) (node (lf 13893198023) (lf 138001058463756) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 8781316788803793485836) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7527046280383705464964) (lf 105557411659800) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1008906378532044854) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 138001058578458) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211553) (lf 891813892429758502) (lf 3211553) (lf 3211553))) (node (node (lf 954848892909928580) (lf 8264916049926136627228) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532533) (lf 1080990361923141690) (lf 532533) (lf 532533)) (node (lf 1603338648727339076) (lf 134701315325990) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3318163)) (node (node (lf 4228112407) (lf 9150666010240467468316) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 123152416637018) (lf 125908377182341) (lf 125908377182341)) (node (lf 110620845065368920025317422) (lf 1130534361642156102) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85771235573788))) (node (node (node (lf 4630814725) (lf 112157300195339) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 918839882200645684) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078755344) (lf 134700106776596) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3162371) (lf 81370840039444) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 116553870163992) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 954863183674900534) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275482) (lf 16845832224) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 101166881767472) (lf 3244337) (lf 3244337))) (node (node (lf 819742003734659206) (lf 7822239228152575868956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309039) (lf 1035933474257322048) (lf 4228309039) (lf 4228309039)) (node (lf 61029808136231) (lf 134702523875376) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 87045020344130017658339344) (lf 8264961094718503436332) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14564237449) (lf 9150666049822886068324) (lf 14564237449) (lf 14564237449)) (node (lf 1657386792259289136) (lf 134705073422430) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1035922481624170540))) (node (node (node (lf 1122439) (lf 1026943869403299936) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 116554273030196) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 137998642053140) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 1026932871938015256) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 1026926274868150330) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321375) (lf 1130496975964553252) (lf 15101321375) (lf 15101321375)) (node (lf 3227973) (lf 1071965575314260038) (lf 3227973) (lf 3227973))) (node (node (lf 85231410240267290920763402) (lf 1116978477548388380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567416) (lf 8486457149184428113996) (lf 12953567416) (lf 12953567416)) (node (lf 66528037642343) (lf 138001998348358) (lf 66528037642343) (lf 66528037642343)) (lf 3506553)) (node (node (lf 15235113123) (lf 864785692495446060) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 1103473177297993736) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 6493992579054663139336) (lf 2007267) (lf 2007267)) (lf 125351036878859)))) (node (node (node (node (lf 548899) (lf 123154362794042) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 8486529189186280128556) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097415308) (lf 1130484879725854732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147447) (lf 6124985642184786214924) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 1080949679992307736) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1080989262411497524) (lf 7449600047) (lf 7449600047)) (node (lf 14966907031) (lf 1130514567211335702) (lf 14966907031) (lf 14966907031)) (node (lf 3162391) (lf 792723701350400036) (lf 3162391) (lf 3162391))) (node (node (lf 46730922074131) (lf 1080990361923141656) (lf 46730922074131) (lf 46730922074131)) (node (lf 16644513974) (lf 131948912263226) (lf 16644513974) (lf 16644513974)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (lf 3391829)) (node (node (lf 120956816408724) (lf 85769021243420) (lf 120956816408724) (lf 120956816408724)) (node (lf 11953940561512599404548) (lf 1008922871877861460) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129856929895) (lf 1130534361105285182) (lf 62129856929895) (lf 62129856929895)) (lf 105557411430407))) (node (node (node (lf 1597603) (lf 105559156588555) (lf 1597603) (lf 1597603)) (node (lf 3288637449) (lf 100062672109620) (lf 3288637449) (lf 3288637449)) (node (lf 16040714439) (lf 1130512367516958732) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437688) (lf 855785093665898508) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 385035) (lf 123151745187864) (lf 385035) (lf 385035)) (node (lf 4362477613) (lf 1080963973643714614) (lf 4362477613) (lf 4362477613)) (node (lf 15101272277) (lf 1130514567479771162) (lf 15101272277) (lf 15101272277)) (node (lf 3227941) (lf 999900283486847014) (lf 3227941) (lf 3227941))) (node (node (lf 116558702747780) (lf 85765799706652) (lf 116558702747780) (lf 116558702747780)) (node (lf 434205) (lf 1117024657037197370) (lf 434205) (lf 434205)) (node (lf 130307497681061) (lf 134702523826218) (lf 130307497681061) (lf 130307497681061)) (lf 3514795)) (node (node (lf 12819095707) (lf 918828887084269612) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 131948912394330) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957436235950) (lf 138002266128458) (lf 131957436235950) (lf 131957436235950)) (lf 85771235835932))) (node (node (node (lf 13221568645) (lf 116555346771975) (lf 13221568645) (lf 13221568645)) (node (lf 94569476931722) (lf 1026926274868150324) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933395) (lf 1130494775867523092) (lf 5704933395) (lf 5704933395)) (node (lf 3227907) (lf 747678908983590932) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 126450682773528) (lf 1695903) (lf 1695903)) (node (lf 1080969475564863632) (lf 1080963973643976758) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101305037) (lf 138001997414432) (lf 15101305037) (lf 15101305037)) (node (lf 3506485) (lf 972874283515314224) (lf 3506485) (lf 3506485))) (node (node (lf 18143619768329) (lf 8486322014807327686684) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935550638) (lf 8486511185782886891584) (lf 105565935550638) (lf 105565935550638)) (node (lf 127008828350631) (lf 1130514568956166192) (lf 127008828350631) (lf 127008828350631)) (lf 3375473)) (node (node (lf 1335331) (lf 8855256905078282829868) (lf 1335331) (lf 1335331)) (node (lf 14497136776) (lf 1117024657037197418) (lf 14497136776) (lf 14497136776)) (node (lf 132507124990128) (lf 138004682096744) (lf 132507124990128) (lf 132507124990128)) (lf 100064618266676))) (node (node (node (lf 1122313) (lf 1080987064931844192) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 116555346772020) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 1130525562193559572) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 828753601236353050) (lf 3195149) (lf 3195149))) (node (node (lf 11879456905) (lf 1035944469373550616) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 1116998268757737530) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018337) (lf 1103486373316771876) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 118759604682840) (lf 3211591) (lf 3211591))) (node (node (lf 87421711769747) (lf 8412580074508629049372) (lf 87421711769747) (lf 87421711769747)) (node (lf 4765294659) (lf 1035940071327088716) (lf 4765294659) (lf 4765294659)) (node (lf 7584161893) (lf 16845832272) (lf 7584161893) (lf 7584161893)) (lf 3416479)) (node (node (lf 3557138469) (lf 7822338316140471222316) (lf 3557138469) (lf 3557138469)) (node (lf 113263322349706) (lf 1130500272620437512) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023651) (lf 6494001586253917896712) (lf 2023651) (lf 2023651)) (lf 9329000500))))) (node (node (node (node (node (lf 155653) (lf 100059450884103) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 8486457131592242069548) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 1130511267736879112) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 792708308187611144) (lf 2056371) (lf 2056371))) (node (node (lf 1138699) (lf 136348770959466) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 126450683035700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834291348) (lf 134700240994326) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 111063023042592) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 7114276888) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 112157300195386) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401054597152) (lf 1130512369127571492) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195211) (lf 108858631127110) (lf 3195211) (lf 3195211))) (node (node (lf 86871821664394) (lf 8265060165114212745244) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161584323) (lf 8855464088253328293964) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 16443179112) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506559))) (node (node (node (lf 1335429) (lf 126450682773515) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 1080958476085968940) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 1103472078054785036) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 7231790286609372577804) (lf 2040055) (lf 2040055))) (node (node (lf 95118293082253) (lf 954857684640038936) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 131948912394292) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568621060246) (lf 1130534358420930582) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3326231) (lf 1071946878650482724) (lf 3326231) (lf 3326231))) (node (node (lf 46731190509573) (lf 774704901304713244) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959775259) (lf 1080987063388209210) (lf 3959775259) (lf 3959775259)) (node (lf 15369789635) (lf 1130507971215212582) (lf 15369789635) (lf 15369789635)) (lf 3227993)) (node (node (lf 2214846491) (lf 9150593952646429409308) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 9150611997831264501844) (lf 14295867589) (lf 14295867589)) (node (lf 7584211023) (lf 134703328591940) (lf 7584211023) (lf 7584211023)) (lf 123154362794008))) (node (node (node (lf 2483101701) (lf 1035933476472012864) (lf 2483101701) (lf 2483101701)) (node (lf 1333122666856742920) (lf 6040272948) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 53331750395921) (lf 1103503963892465676) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007261) (lf 7969876222341210996748) (lf 2007261) (lf 2007261))) (node (node (lf 1187975) (lf 136347495333912) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 8265006136212335362102) (lf 106114751783085) (lf 106114751783085)) (node (lf 2040025) (lf 1130534358689366042) (lf 2040025) (lf 2040025)) (node (lf 3457321) (lf 1071947978162110502) (lf 3457321) (lf 3457321))) (node (node (lf 10256632912558071889926) (lf 1008892084880834588) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356244527) (lf 954868680159297600) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074083391570215076) (lf 1130514568553513002) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533)) (node (node (lf 999903581552459926) (lf 1035922479140732972) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1695943) (lf 9150621011627589025888) (lf 1695943) (lf 1695943)) (node (lf 1974385) (lf 138003608223824) (lf 1974385) (lf 1974385)) (lf 94567328546860))) (node (node (node (lf 13221666949) (lf 123154631229530) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 954875276826345524) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 138001058529300) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 101165002719252) (lf 3350935) (lf 3350935))) (node (node (lf 2214731789) (lf 1035933474257109016) (lf 2214731789) (lf 2214731789)) (node (lf 3557187621) (lf 1035927976967716918) (lf 3557187621) (lf 3557187621)) (node (lf 1826911) (lf 134705073340448) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 104465953325118) (lf 3244351) (lf 3244351))) (node (node (lf 48930482233353) (lf 954848888547131420) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 1026926275271098432) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 134701986414640) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859)) (node (node (lf 11476967587) (lf 1008900880973905964) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 1103464381204840456) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 828744803935240200) (lf 974899) (lf 974899)) (lf 112155286732807)))) (node (node (node (node (lf 286727) (lf 1008906381149601846) (lf 286727) (lf 286727)) (node (lf 1026915284114751620) (lf 1035922479141044268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 137997836746760) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056518695862450) (lf 101164197412872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 614411) (lf 85765799510040) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1026943867054456884) (lf 4228259887) (lf 4228259887)) (node (lf 14967054487) (lf 1130494776001740822) (lf 14967054487) (lf 14967054487)) (node (lf 3293455) (lf 1071964470836232224) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 123152416636952) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 116555346772026) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101313240) (lf 1103500666968145956) (lf 15101313240) (lf 15101313240)) (node (lf 3391821) (lf 118754235842640) (lf 3391821) (lf 3391821))) (node (node (lf 2214830107) (lf 954848888949997596) (lf 2214830107) (lf 2214830107)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 1130512370872401982) (lf 16175177957) (lf 16175177957)) (lf 3489857543))) (node (node (node (lf 1335431) (lf 9329000506) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 864791188308672564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 1130496974353940492) (lf 6375989319) (lf 6375989319)) (node (lf 2023607) (lf 7969660049559096819724) (lf 2023607) (lf 2023607))) (node (node (lf 112711552966797) (lf 1116987273641295896) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 918834384642457654) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 1130496975293464602) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 792724800862027814) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670547) (lf 7527046286976412385308) (lf 117108525670547) (lf 117108525670547)) (node (lf 483381) (lf 1080989262411497530) (lf 483381) (lf 483381)) (node (lf 1035953273856082082) (lf 137999850012710) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473755)) (node (node (lf 2080595991) (lf 1035913683316555804) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 1080980466318524500) (lf 15369543813) (lf 15369543813)) (node (lf 7449960527) (lf 1130525565549002822) (lf 7449960527) (lf 7449960527)) (lf 136348502523928))) (node (node (node (lf 4630618117) (lf 112159514902604) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 7114014772) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716465226540220432) (lf 1130534357749841932) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 210014640652382) (lf 675621314945531924) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1302667) (lf 1008906378532012056) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 9150449851752004452406) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909905995) (lf 138000118136864) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260715) (lf 972870984980430890) (lf 3260715) (lf 3260715))) (node (node (lf 10671546515) (lf 1080949679992504348) (lf 10671546515) (lf 10671546515)) (node (lf 4228341815) (lf 8855392024062220468288) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616103) (lf 134701583761450) (lf 61029942616103) (lf 61029942616103)) (lf 3424615)) (node (node (lf 53330676293661) (lf 819749694074175532) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564253893) (lf 8855473108646722584676) (lf 14564253893) (lf 14564253893)) (node (lf 62129454063665) (lf 1103503968992739416) (lf 62129454063665) (lf 62129454063665)) (lf 94564040146951))) (node (node (node (lf 188423) (lf 7114276875) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 112157300195380) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 1130512368053829652) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 101165136347158) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 954875276826345496) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 954868679756480570) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510338079) (lf 138004682096672) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 107764488208452) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1035913683047759900) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362477601) (lf 1080969471202246720) (lf 4362477601) (lf 4362477601)) (node (lf 62129454243941) (lf 138001461477438) (lf 62129454243941) (lf 62129454243941)) (lf 3424633)) (node (node (lf 12013854883) (lf 1080958476085575724) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 137997836353544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666396739890462770) (lf 999873890375434248) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 6040223755)))) (node (node (node (node (lf 548875) (lf 6040272907) (lf 548875) (lf 548875)) (node (lf 3691372583) (lf 8412724198492798189612) (lf 3691372583) (lf 3691372583)) (node (lf 1062962225558880396) (lf 137997836943368) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 1026906483658555416) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1117015860944044084) (lf 7449468971) (lf 7449468971)) (node (lf 14967005335) (lf 138001058545686) (lf 14967005335) (lf 14967005335)) (node (lf 3227925) (lf 747687705076613156) (lf 3227925) (lf 3227925))) (node (node (lf 7748434236364146507923) (lf 1080989262411497496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 125351037190202) (lf 12886417590) (lf 12886417590)) (node (lf 7181475939) (lf 134701181108260) (lf 7181475939) (lf 7181475939)) (node (lf 3260753) (lf 1071975465952804952) (lf 3260753) (lf 3260753))) (node (node (lf 1946329101) (lf 8855392004271011168284) (lf 1946329101) (lf 1946329101)) (node (lf 46734412128261) (lf 1080980466318393428) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676909) (lf 1130525565012131902) (lf 15906676909) (lf 15906676909)) (lf 100064618266648))) (node (node (node (lf 1597579) (lf 136347495383051) (lf 1597579) (lf 1597579)) (node (lf 3288653833) (lf 1008906378532012084) (lf 3288653833) (lf 3288653833)) (node (lf 14966972619) (lf 1130507969470382092) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161176) (lf 1071933684510359564) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7527046286980976582794) (lf 112155286732824) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477615) (lf 1026920777309962294) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769369) (lf 1130507970409906202) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244321) (lf 909828290939273254) (lf 3244321) (lf 3244321))) (node (node (lf 116558702747794) (lf 8412490002516081475612) (lf 116558702747794) (lf 116558702747794)) (node (lf 532525) (lf 1117019159478976570) (lf 532525) (lf 532525)) (node (lf 1603338648727339044) (lf 137999850209318) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408225)) (node (node (lf 6375596055) (lf 819749693805723692) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 1080987063388209242) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058063) (lf 138002265931850) (lf 132507192058063) (lf 132507192058063)) (lf 864776894657298439))) (node (node (node (lf 9463472261) (lf 1008922873824018516) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 954868679756480564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 137998641659924) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 828752501322055700) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 6040272920) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880044) (lf 1008906378532306998) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1558297154224209946) (lf 138001460477984) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 1071957878195994672) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768341) (lf 819740900128636956) (lf 18143619768341) (lf 18143619768341)) (node (lf 96111964126363120197550110) (lf 105560230543424) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 108203214782563847118798918) (lf 138001058758704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457387)) (node (node (lf 87046200935750735069642768) (lf 8412535047308448284716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14497136836) (lf 1080990361923174502) (lf 14497136836) (lf 14497136836)) (node (lf 132507192107185) (lf 138003608305758) (lf 132507192107185) (lf 132507192107185)) (lf 94565113888779))) (node (node (node (lf 1237127) (lf 1035951068658057312) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1008922871206674484) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 1103500665894404116) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260681) (lf 891813891356016662) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 1117004865827602456) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 1035933474257109050) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269275294) (lf 1130500274499485732) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260741) (lf 111063023091786) (lf 3260741) (lf 3260741))) (node (node (lf 85232590831888008332066826) (lf 7822284264148849655836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953567408) (lf 954875278302806092) (lf 12953567408) (lf 12953567408)) (node (lf 7584161895) (lf 134703731900490) (lf 7584161895) (lf 7584161895)) (lf 3539321)) (node (node (lf 1351717) (lf 8412580083304722071596) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1130494775062216712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 828752500516749320) (lf 2007251) (lf 2007251)) (lf 126452897726516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229498) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8855464070661142249516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1130485979237498892) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 6272559594774731063308) (lf 974951) (lf 974951))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1117018059967332404) (lf 11879702699) (lf 11879702699)) (node (lf 16577716375) (lf 137998776270870) (lf 16577716375) (lf 16577716375)) (node (lf 3211543) (lf 855785095276511268) (lf 3211543) (lf 3211543))) (node (node (lf 46731190509587) (lf 1117019159478976536) (lf 46731190509587) (lf 46731190509587)) (node (lf 136352328261814) (lf 136347495645242) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913024067) (lf 1103478676869480486) (lf 6913024067) (lf 6913024067)) (lf 3424597)) (node (node (lf 120956816408716) (lf 1080949679992815644) (lf 120956816408716) (lf 120956816408716)) (node (lf 14295802051) (lf 8855446078252865290324) (lf 14295802051) (lf 14295802051)) (node (lf 7584211051) (lf 1130512371275055172) (lf 7584211051) (lf 7584211051)) (lf 105562176487448))) (node (node (node (lf 7158066364012550996100) (lf 1008911878707740736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832165) (lf 1080963973643681844) (lf 7046832165) (lf 7046832165)) (node (lf 16040845519) (lf 1103492968776024076) (lf 16040845519) (lf 16040845519)) (node (lf 136905573990584) (lf 882806691430170636) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 647199) (lf 125351036878872) (lf 647199) (lf 647199)) (node (lf 7583703085) (lf 1116992771199549494) (lf 7583703085) (lf 7583703085)) (node (lf 1777877) (lf 137999044706330) (lf 1777877) (lf 1777877)) (node (lf 3211559) (lf 101166210678822) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 864776894657495068) (lf 1237015) (lf 1237015)) (node (lf 368669) (lf 7822338327135587500096) (lf 368669) (lf 368669)) (node (lf 130307497435301) (lf 138001058709546) (lf 130307497435301) (lf 130307497435301)) (lf 3375461)) (node (node (lf 14966579355) (lf 954857684640104492) (lf 14966579355) (lf 14966579355)) (node (lf 1468229558850871302) (lf 1026943867457142880) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1080995317645164718) (lf 1130534361910591562) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008892084880637959))) (node (node (node (lf 10000375941) (lf 116555346771979) (lf 10000375941) (lf 10000375941)) (node (lf 95668988559498) (lf 1035933474257109044) (lf 95668988559498) (lf 95668988559498)) (node (lf 1745107) (lf 1130496974890811412) (lf 1745107) (lf 1745107)) (node (lf 3252619) (lf 828755799856988180) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 7114014744) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 8412724203990356328502) (lf 3691421747) (lf 3691421747)) (node (lf 15101304989) (lf 138002265882656) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 8781623053369664536624) (lf 3522869) (lf 3522869))) (node (node (lf 48930482233367) (lf 819740901202378780) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565935550622) (lf 1008911876761583680) (lf 105565935550622) (lf 105565935550622)) (node (lf 135805726941351) (lf 138000521101360) (lf 135805726941351) (lf 135805726941351)) (lf 3408241)) (node (node (lf 2885984291) (lf 864785690750566444) (lf 2885984291) (lf 2885984291)) (node (lf 14497120392) (lf 1103458883646619656) (lf 14497120392) (lf 14497120392)) (node (lf 16175186096) (lf 5460866824533992112136) (lf 16175186096) (lf 16175186096)) (lf 9060171828))) (node (node (node (lf 1677860873) (lf 1117015861950873696) (lf 1677860873) (lf 1677860873)) (node (lf 792728653582860428) (lf 1080980466318344244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 134700107366420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244301) (lf 101165405372442) (lf 3244301) (lf 3244301))) (node (node (lf 96766755176584) (lf 116555346771992) (lf 96766755176584) (lf 96766755176584)) (node (lf 101717107859607) (lf 954875276826345530) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332689952801) (lf 1130507971080994852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 1071975470918910040) (lf 3227975) (lf 3227975))) (node (node (lf 711654513434574986) (lf 8486367050803601473564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 112157300310092) (lf 5033730115) (lf 5033730115)) (node (lf 8121032805) (lf 134704671424600) (lf 8121032805) (lf 8121032805)) (lf 3359103)) (node (node (lf 6778363941) (lf 8486421102795223040044) (lf 6778363941) (lf 6778363941)) (node (lf 1679437) (lf 134702523547656) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 828753600028393480) (lf 2023635) (lf 2023635)) (lf 131948911951879))))) (node (node (node (node (node (lf 286725) (lf 100059450884107) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 954857686116761644) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 1130512367248523272) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 855785093397463048) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 774704900767711256) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 7114276916) (lf 1433647) (lf 1433647)) (node (lf 14564352151) (lf 137998775877654) (lf 14564352151) (lf 14564352151)) (node (lf 3211535) (lf 118759604551712) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 136347495645208) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1117004865827602490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709958095064) (lf 1130514568150859812) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244363) (lf 1071965570347958342) (lf 3244363) (lf 3244363))) (node (node (lf 1286173) (lf 8412634117704157593628) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 9150611993433217990732) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 16845832296) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539327))) (node (node (node (lf 1597573) (lf 7114014727) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 1116987273641803820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1130493675819008012) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 7305577262904345001996) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552868493) (lf 94564040146968) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 136347495776308) (lf 12819226795) (lf 12819226795)) (node (lf 1108004269683425430) (lf 137999044313114) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3162395) (lf 828755801064947750) (lf 3162395) (lf 3162395))) (node (node (lf 46732801187861) (lf 6715389547731715719196) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115755) (lf 1117015860944044090) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 1130511269750145062) (lf 15369789603) (lf 15369789603)) (lf 3342681)) (node (node (lf 2214846487) (lf 8486529180390187106332) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 1035944469642133588) (lf 15369609413) (lf 15369609413)) (node (lf 7449960551) (lf 1130534361507938372) (lf 7449960551) (lf 7449960551)) (lf 125351036649483))) (node (node (node (lf 4630585349) (lf 105560230330379) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 123151745237044) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 1130525561656688652) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941725) (lf 1071933684510949388) (lf 1941725) (lf 1941725))) (node (node (lf 1302673) (lf 100059450884120) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 8412580088802280210486) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 134701180551200) (lf 15101272277) (lf 15101272277)) (node (lf 3162411) (lf 828759099868315690) (lf 3162411) (lf 3162411))) (node (node (lf 10256632915856673923078) (lf 1026906483658752028) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362592315) (lf 8412670166292385923136) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820014244) (lf 138000118448170) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539301)) (node (node (lf 18144022470681) (lf 94565113954348) (lf 18144022470681) (lf 18144022470681)) (node (lf 15503843527) (lf 1080987063388291168) (lf 15503843527) (lf 15503843527)) (node (lf 62129856913489) (lf 16442523728) (lf 62129856913489) (lf 62129856913489)) (lf 94561892663303))) (node (node (node (lf 13221798021) (lf 126452897726554) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 1008918473160097844) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 1130507970007253012) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 8191246162823429537812) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 105560230330392) (lf 3288473613) (lf 3288473613)) (node (lf 3557072917) (lf 8855473083357955145782) (lf 3557072917) (lf 3557072917)) (node (lf 6510338139) (lf 138003608223776) (lf 6510338139) (lf 6510338139)) (node (lf 3277119) (lf 972881985465417790) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 85767947239452) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 8855464081656258527296) (lf 4362592305) (lf 4362592305)) (node (lf 1108012517094375590) (lf 138000521297968) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3252619)) (node (node (lf 12013838499) (lf 1026915279751823404) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 1130485978969063432) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 8191029983444245594120) (lf 811091) (lf 811091)) (lf 112159514787892)))) (node (node (node (node (lf 548871) (lf 1116992772206690358) (lf 548871) (lf 548871)) (node (lf 125355869642884) (lf 94565114265644) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886822541) (lf 1130522262853320712) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 1071957875511640072) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 864776894657298456) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1035951066443415604) (lf 7449485359) (lf 7449485359)) (node (lf 14564253847) (lf 1130496975025029142) (lf 14564253847) (lf 14564253847)) (node (lf 3326223) (lf 118754235842592) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 1080987063388209176) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1080980466318344250) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101296856) (lf 1130522264732368932) (lf 15101296856) (lf 15101296856)) (node (lf 3178833) (lf 1071975465952673872) (lf 3178833) (lf 3178833))) (node (node (lf 15944730714125) (lf 8412670146501176623132) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1080976068272013388) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 1130514569895690302) (lf 16175177933) (lf 16175177933)) (lf 9060122648))) (node (node (node (lf 1597575) (lf 131948912001031) (lf 1597575) (lf 1597575)) (node (lf 3288653861) (lf 918834384642424884) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 1130500272888872972) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 8191020978444014092300) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 100059182432280) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 954863182198292534) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 1130500273828397082) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 855785095410728998) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670533) (lf 7822194192156302082076) (lf 117108525670533) (lf 117108525670533)) (node (lf 483373) (lf 1117018059967332410) (lf 483373) (lf 483373)) (node (lf 1876069) (lf 1130522264866586662) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 4228112411) (lf 8855473069064303984668) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 9150666041026793046100) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927759) (lf 134703462809670) (lf 7449927759) (lf 7449927759)) (lf 774704907143184412))) (node (node (node (lf 2483200005) (lf 1008918475777507404) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 131948912001076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298487312) (lf 1130485979774369812) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 210014640652350) (lf 101165002129428) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1433739) (lf 105557411708952) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 8486421108292781178934) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 138000520839200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 1071950177185366058) (lf 3309867) (lf 3309867))) (node (node (lf 12282159251) (lf 1116978477548339228) (lf 12282159251) (lf 12282159251)) (node (lf 4228341807) (lf 1008911876090445888) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 138000118644778) (lf 57731273252903) (lf 57731273252903)) (lf 3457383)) (node (node (lf 53328528744465) (lf 7527091331768779194412) (lf 53328528744465) (lf 53328528744465)) (node (lf 13356277897) (lf 9150621013826612281444) (lf 13356277897) (lf 13356277897)) (node (lf 1657386792662138960) (lf 134704670769240) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 94567328858156))) (node (node (node (lf 319495) (lf 131950724382810) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 1080976068271767604) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 1130514567077117972) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178761) (lf 999881586956828694) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 112156226453528) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 105559156588602) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756454942) (lf 1103473179177041956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178821) (lf 107764488405060) (lf 3178821) (lf 3178821))) (node (node (lf 50031738740763) (lf 85769020981276) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 9150666030031676768320) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 134703329247300) (lf 66527500755045) (lf 66527500755045)) (lf 3449251)) (node (node (lf 15235080355) (lf 1116987273641410604) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 1103472077786349576) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023669) (lf 74773770272776) (lf 2023669) (lf 2023669)) (lf 123154362794036)))) (node (node (node (node (lf 286739) (lf 9328869434) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 8486511174787770613804) (lf 6912598055) (lf 6912598055)) (node (lf 1062970472097464460) (lf 1130534357481406472) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 991351) (lf 666609712812425228) (lf 991351) (lf 991351))) (node (node (lf 1155085) (lf 1035913683047514136) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1035953265466703924) (lf 4228243495) (lf 4228243495)) (node (lf 14161600663) (lf 1130507970141470742) (lf 14161600663) (lf 14161600663)) (node (lf 3277077) (lf 8781397866791225835556) (lf 3277077) (lf 3277077))) (node (node (lf 1220629) (lf 1117018059967332376) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 126450683035706) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806339) (lf 137999715991588) (lf 6778806339) (lf 6778806339)) (lf 3342673)) (node (node (lf 86322065875085) (lf 9150539909450900865052) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150469) (lf 8412724220483030745172) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906480301) (lf 134702925938750) (lf 15906480301) (lf 15906480301)) (lf 3892510727))) (node (node (node (lf 1335443) (lf 136348770959418) (lf 1335443) (lf 1335443)) (node (lf 7046832167) (lf 1026920777309929524) (lf 7046832167) (lf 7046832167)) (node (lf 16040714443) (lf 1103489670241091596) (lf 16040714443) (lf 16040714443)) (node (lf 206716307046488) (lf 828753600296828940) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 253969) (lf 116553870114840) (lf 253969) (lf 253969)) (node (lf 7583703087) (lf 1035927976698921014) (lf 7583703087) (lf 7583703087)) (node (lf 1549291054346960920) (lf 1130511268944838682) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3277089) (lf 101166210482214) (lf 3277089) (lf 3277089))) (node (node (lf 116558232961156) (lf 8855211860285916020764) (lf 116558232961156) (lf 116558232961156)) (node (lf 532509) (lf 131948912394298) (lf 532509) (lf 532509)) (node (lf 1603336999258325028) (lf 1130534359494672422) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440993)) (node (node (lf 6375858207) (lf 94561892728876) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 126450951569498) (lf 1630279) (lf 1630279)) (node (lf 132507192058031) (lf 1130522267282505802) (lf 132507192058031) (lf 132507192058031)) (lf 864776894657298443))) (node (node (node (lf 10000343173) (lf 1026937272333533268) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 105559156588596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 1103472078591655956) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 828753600833699860) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 123151745237016) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 1035927976699183158) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558295504352788506) (lf 134703328296992) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 7969876242132420296752) (lf 3391797) (lf 3391797))) (node (node (lf 13745439023113) (lf 8264961085922410414108) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372719) (lf 1080969471202115648) (lf 106115691372719) (lf 106115691372719)) (node (lf 108203214782563847118798886) (lf 1130507971886301232) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3285391)) (node (node (lf 87046201075363972919820304) (lf 8486322023603420708908) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 118760544960648) (lf 1117019159479009382) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175186156) (lf 1130534363252768862) (lf 16175186156) (lf 16175186156)) (lf 1080958477897957420))) (node (node (node (lf 1368199) (lf 123154362876000) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1026937269984591924) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112149942421) (lf 1130522263658627092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 972878684648833046) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 116554273030168) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 105560230330426) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 134702523777060) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 111063023288394) (lf 3342661) (lf 3342661))) (node (node (lf 85232590957989897477251082) (lf 864776896402423836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953518256) (lf 8855392030659290234956) (lf 12953518256) (lf 12953518256)) (node (lf 8121032807) (lf 138002266783818) (lf 8121032807) (lf 8121032807)) (lf 3187075)) (node (node (lf 3557072931) (lf 8855301941074556616748) (lf 3557072931) (lf 3557072931)) (node (lf 113263389532298) (lf 1130496974085505032) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007219) (lf 738665112659066888) (lf 2007219) (lf 2007219)) (lf 126450682724363)))) (node (node (node (node (lf 1106053) (lf 125351036928007) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 9150611975841031946284) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465227) (lf 1130488178260787212) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 6493920523659648335884) (lf 974903) (lf 974903))) (node (node (lf 81000833945388945089052676) (lf 94561490010136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 126450951569460) (lf 11879702695) (lf 11879702695)) (node (lf 16577519767) (lf 1130525562327777302) (lf 16577519767) (lf 16577519767)) (node (lf 3227927) (lf 882806693040783396) (lf 3227927) (lf 3227927))) (node (node (lf 29139004497941) (lf 131948912394264) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644571321) (lf 1026943867054456890) (lf 16644571321) (lf 16644571321)) (node (lf 6913024035) (lf 1130500274633703462) (lf 6913024035) (lf 6913024035)) (lf 3490133)) (node (node (lf 990878240020267148) (lf 8412724189696705167388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543875) (lf 8486529211176512684116) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929871) (lf 134703328395332) (lf 62129856929871) (lf 62129856929871)) (lf 105557411430411))) (node (node (node (lf 1089541) (lf 1008911876090232843) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 105557411708980) (lf 7046733833) (lf 7046733833)) (node (lf 1071978770998051014) (lf 1130514566540247052) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056429) (lf 909828289194442764) (lf 2056429) (lf 2056429))) (node (node (lf 647215) (lf 126450682724376) (lf 647215) (lf 647215)) (node (lf 7583834161) (lf 7527136373262611120182) (lf 7583834161) (lf 7583834161)) (node (lf 16711885013) (lf 1130522264061280282) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943))) (node (node (lf 30238650343447) (lf 918820090991247388) (lf 30238650343447) (lf 30238650343447)) (node (lf 11658630516849915559964) (lf 8265060184905422045248) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1099008066820260036) (lf 1130507971483648042) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391845)) (node (node (lf 12819095703) (lf 94564040212524) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 8855464099248444571744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957436039342) (lf 134704670638160) (lf 131957436039342) (lf 131957436039342)) (lf 85769020735495))) (node (node (node (lf 11074117765) (lf 1117009264881107028) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 105560230330420) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1103478675661520916) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 828759098391920660) (lf 3260675) (lf 3260675))) (node (node (lf 7600842271574581133446) (lf 131948912001048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 8486511180285328752694) (lf 3959873587) (lf 3959873587)) (node (lf 14832804045) (lf 16442327072) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 1071953475720249392) (lf 3359031) (lf 3359031))) (node (node (lf 48929945346057) (lf 8855256896282189807644) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935485086) (lf 8855446067257749012544) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407143297191) (lf 1103500667773452336) (lf 131407143297191) (lf 131407143297191)) (lf 3457393)) (node (node (lf 2886000675) (lf 918828887084318764) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 16175169712) (lf 828743704423596040) (lf 16175169712) (lf 16175169712)) (lf 9328607284))) (node (node (node (lf 9739988966106397196292) (lf 1117015860944044043) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693907620) (lf 1117009263874179124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406036) (lf 137998642249748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260685) (lf 101166210138144) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 1080980466318344216) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 112156226453562) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287299617) (lf 1103489671851704356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 122058139566174) (lf 3260743) (lf 3260743))) (node (node (lf 711654513434574986) (lf 864776897476165660) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 8855446073854818779212) (lf 5033746499) (lf 5033746499)) (node (lf 8121098345) (lf 138003206307928) (lf 8121098345) (lf 8121098345)) (lf 3383707)) (node (node (lf 6778429477) (lf 8855355984270085161004) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921925) (lf 138001058430984) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 747672311913824264) (lf 2023603) (lf 2023603)) (lf 131948911951883))))))
set_option maxRecDepth 524288 in
private def p38496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x346434e8fbd1a6e08c460b80551e813e0e1b282eb06b51c2634e820f04ea35a402f8fbd1f0634dc11a87089f0701dc15581e31f0608927f1c1ad02813f86155830c9f6b0f1c2b04fa1846a35a2384cf41182d1a7634e80cd1f691a76626820f1fbe33b407282a1010e18fc7f08d5105061c247da80d3038606fc0dd8dd7194a33140c5869d02b605547f1469d820a01b47cb8fa11f8603041488d37044a0bac0a0869b0d3a195432c86b10d52075427381749f6b083c7ef82a11f693f8e6408c1700c63d52384c20f1fbe0a843848fb59f6a0d7a384cc4d041e33b401b8faf198a062c7f08d510c7e0a0c0f18d37052201bc01d80e51f42021c06d81c3037e0fec6eb8ca51b7a3e5c08284cf0e113f86626820f1fbe33b40728fa10542021c12f826f04ba346401b803b00963ebc662818b013a19e432a86a71fc20d7c06d81c3037e0fec6eb8ca51b7a041426781749fc3083c7da8fdf8c7e0a041428093054e3f6a7dec20f0c7e030c06380c906be0b2c7de82811fbb0a147edc1e504b93ef610780c701920d7c1658d691f1e03dc1bb8fbd182d3cee1fe8b8d081236cc6d38dcb00e210841bd8fd71bae10d427a84f71e753f663bb86f89faf108403881b11fab0304344865d0dfa0ee2384c17501821aa4330c7790d0d003e0ba86a90d5a196433086870e12030400783ea841f083c6c44fd38d5a1d5c3844fd18d6207527e1c10500da3f0a7e6c0f11f991f0e320808f012206743e1824b0f653f3e1af80df06ca10747e6c1d31f9703047cf86b09f9302440c04f9b9f36062c0478c4c9f7f0d6c1b182a106ed1f4e30285f900ea01dc1868f92841f3e8c6a8820f00e6034c06a8c1706be0dbc6768fbf1ad1083e3e9820f1ad20dbc1af8fb9818e0b4a107cfa31aa2083c1308d1904ca31343e98ced1f72305c7dfc06b01e23e84144808b1f7e070c0df81bb1bae32946628f9702b63f1e0828fc581823f0e3448fc18cba1a7c0a14fbf86c63ef617c8fbb846a34da7dcc05f1f6303dc0414faf83763e1a7cec10702a51f4e0648fa31aa2083c1508d6904c234641328c4d055634dc02f82350106305a3e7c6a10eae1b023e6c6b30d271de4349420f8f9e36241b78d69041e1f4c1048d19045e34dc3e682f906c51f3e10787cd06bd083e7d8820e8f9b1f4c15582a11a6e35a411782091a31083e3e787cd041e3e8c6a886030bf2031c0e181bf0376375c6528cc5020a3e747d74fb78efe1d8a7dac36f1b113e8e0498fa29e8f02547a34fb38cc61b0a7d8c6030bf2070c0df81bb1bae33142678faf9b7a3eb65c684aa9f5701540414fa98ef61d427d3c2fb02a53e9636180c10cc61a327d1c2a704b1083e7d08cec84130824012820e9f43068c0d281a7198a32947c8c0911f411f4e3e98f931f213e8608781849f3f1ddc3424f9d998a33b47cd8f970112133c50789e3049a05d435486590d0e03040798dca9f37061c0c4818b190231347ccc05d015d3e5e21684291f2b36cc5c68dbc9f27034c06a83629f231f4c7c78f9305560a8469b8d69046a3e4460b4f938fa63e3c1ad8f91182e36241b78d69046a08ec69b8f811a313e4650880829f1f031c06483629f1b01dc7c5c2ab1f03078c11247d38c7e18042f88f810fa6305c1e9853e8fa71f4c2fc85f11bb618ec17c82391a6d1d7e03b82ab03c6089a333c6670ebd3e1606480fb144f0ddc1af4a118c7e18042f8805900b615123ecc6170c9e1f5e78d86308fa73e0431f86010be214fc3ec87d30bae1f5a3e9cddb0be218fc300853f0bf215cc3e983cd0ac11f5e3eb8a2514220e9c1cf8f8513fd1f4e3e98a21141a0e9c1cf8f8513f91f6630085f10c7e1f6429f4a13804e00ec10347d9874e0e7c5138a130fb228047c2c3f907ca36f27c0cf811f093e2632086030be20ea423e4f87812206127c2c6030bf2129425381c308723cc679884f49e3f185c78f4f8385f236227c0c2fb1b110d7630085f90ac50d6e1ae80d906b53dfe30983a509be11f2335c66b0dc107b60f681ef0c193df630784c90c713dee23886698e3e18d433487728cdb19b43be4f798396140a7bbc6170ca13dd63b586d78ef61b5a336c66d0ed218d27b9c9e7065a270a7b8c6170c693dbe7a4803c9edb187c3284f6b8efe1b7a39ac71b0ef61cd27b4c33313853d9e22b84709ecb24d419d89c29ec7189430784c50c711c763b7871c9ec3183c31c42c985a20b2406f4f5f806e00e42964f5d8c0217cc7944f5b854a095a3adc64d0b9e1df43bf875a9eb3140476bc76d0ede1cda722ce4504da3b5a7abc09303ca0a9c12b4f5580e63d4e07d80829ea3042c09843f387120fca5c6c09508660e241fd4b85820e04c25c0cb81170a15b42bc8b8c970b2e442b78b8a97032e1c5c2857317013d3e098803704153d3637f8f4b8eae1a827a4c1e703d218327a3c43507f53d162eb85df05463d0e21e80de9e8301cc0414f3f820e04ca79ec4db083518f6307863c9e770ee479cc44b1e6f1be479ac7770e1d3cce15185c087e7025421983f2895317e425244a3895217f42514f318c82143a797cc09099e3042796c61b096a18d2795c6030bea3ca627186489e4f0f942c44f258c6614d4791c76b0e7f1dec39f4f2187ca135a78fc6331e3b193c78dc7691e331dfc3be417f822605fa230c61b0c69117e22f846100793c5e0f582a50459) (ReplayFast.packedGroup 6 0x19e4687803f00aa016402d8fdf1f4635541178c271a02100c0504d55a0e241246164d0f8cb217e430090112106083c32e907f207201bc078828f011a030434286550e1e343c2b580730c7e020c07b8fdf0bb63e8c11b905520ae405c6a74d0f80e6197410786590c7e18042fc85f11a1e020c07b83cf1fbe176c2b1853f20ae3e8c6aa820920e208bc6134d0f8cba196410786410046015402b8faf0342343c31f86010bf217642b19057197a37242a6902c9a1f01547ef805b00b203c432c820f0c7e18042fc85cb0bb60f44228844d0ac613fc1ff8d551c8a343a81cd0830cba40e45c69052a07301cc32e8659041e190431f86010bf215ac2ed903920a602541fd83f7004e0e0c7d8841aa0a708dc6dd503980e6190431f80cb01a2020c013805500b2016c7ef841b07f241548299038a1071974840c235046e3052837cd45171a350a808c65d041e41bc808507f884a41f6215842f209a36d283dc1df0aa6087283cc7670d7d41de6478c5d17ee41d60ab8140a0a7414c6835073845e08d45f8507184da0994679506f80e601bc147906d0106031c06480f706be3f7c6118ce106ca3e8c04386d504ca3332836c05920d708bc66450699f56308a833c6b520cb1d9c3395051810608d45f45011846a2fb23dfcc09171a301a32ec20f051e196482090110cba01d40df82fb06b60d8c1b280cf01ba0a9c68d81531f2232ac66581a520ba190401c810707f6316c0cd8d2b0312160c3df899b0182133c3428d310caa13d435884f703ad197632c90112082323432e81a7199540460428089011632ac68d81bb2021197632c8c8d00da083c82e828f01821a2432e869f0dfa332c036905d20a2056c0ae8bf51a5e0f441e98d291a4e34d41bd854b077d4146828906380da050a830c5831a55417e6958b8d1a5141762128d2ca0b701b406090090291414607f810520a1416607a80c0a0af172c2e48dc8a0ab15342a98db0a02f405c81c505384be09847d18d44a0a33ebc655504f81b60d8a826cb8d1b55412e0d381ad194d41261308c2695d32ba42d08ae4a08f34ac2a98da8a08b1de433d5043995632ec2a98b8d1971410607a8d2ca07f36ac24d8dc49f6f30ec24d8c468e7b14d42f68fb70e7940f602f80aea0771de43645017a02e2f5281cd029144140de0d2818b0182027c81ac6850eee19e2819c061016540c60478055015d40be2ce8b30a05b2ee4599816d135d40ae320805500ae067a814c59d1445409e215842f1b51199638180c10cca1a3a812c65d20471a24060502181820eec344901f8ece1bf280ec06f00e234a280dcd592033154c80a501784962cca80ac37f077d404e2a983baa0233e1c153900f806e0972806c2a704b94016215842f1feb356c5c68d589fe3160c1bf84cf07e1355651185a714491a765c68dac8cb31a747ef8fa3041e19646aa8d3c9fd31a7c0a04fd381fe04147d78cac9aab083c34e8659055601dc0458d5506ee0d6c1af82eb0606031c0d181c3037632546698ff1200a0554041805718c91b5607a84250da9198e33180c09f6b020c02b805918b13556107869d0cb23552507c057010519667ef8fa3055601dc32082f91f1e0d8c11280cd01b6068c0e181bb004a00ec0ed81e3033a0fec7da8659199e32bc6178cf51a72358c6ad818b099e09a4498465980da3f4c507865904c209946134a0f80da283c6834fd38c8206746168cf3195a33346a28d4b04da062c26789309f6b06fc0668fa31fd2323a34ec2ab00ee1a740f18fd30d3a0aac1078a271f6a068c0e181bf03760ddc1ad82eb1fe9402e80480c0a007400c06050078ece1a7a5b5cb6d0b4e2daa7fac08f1fd63554803805f1fe93fc61478c9519a632cc036810501e205047f890098d3e1d9c34450079ff63254802cbff00da0a3c0768cd319663fc40ad810520071a2c800cf4b02813ed61558a270d3a078c047807701be089c30085f91f691b5606085cb0cc71a3416186630da93ffe0d681b1193d3ff62c18c9a9ff702240458cac9ff303d40768c0c8d3b0aac34e835f06c60be41bb4fef8b4e2712384c7770d351a7634e82ab011e3fac03b820f018e068c0e181bf03761c2404582951ff2089417c8fab1fdd3fe603b8cf5191632a46648d1301e210c47e3815502b631645f8805d01053fde02a8ff49f8f01b47e34ff580ee020a7f9c0c11f3f3e7c3374ff1992a360c036843101813fb615580771fa70be41124709855601dc11282f91a791a7631f82ab011e3fac13f820f004a00dc01d8faf1fe2031c06d81a3038602cc05783fb07fa061c34e81bf0e111a7601b8faf03b6009431f82ab1fd609fc03b808b052a3fb4036869d141e32bc6b18d5b020a10c4267858307de3f4c0ba46ad8eae1ab2507c23b04c219640418c088cb30a54045842b0b06283c12886c90cb21a1c06080f1194e133c673469d99ea32a46648d131a0e0414078869c9fe30aac03b836305f2289c0418cf91fdf355411d8bfe9fdb18fc1558feb04fe3fa41b182f9060632527f4c0371f5e00ec06d81c3037e0fec6488c8b1906326c64f82610b06133c50747098e12323a513c0c7144d1c266668d39195a352c6a280f1051e0224082869d8862133c007420f8c7e083c34e808f0e123ef41558fe904fe3fae0f5825c9fd33ef47f28d889fcf0d940e94fe586de0be41ad4fbd8e12)) (q (ReplayFast.packedGroup 6 0x13245f450a9827e41440ab8c8305fa428e6558fdf8472330a7dfca11027e3efc659831f09922fa411d8231195e32ac7f282fd196a320c0ab8f9f91ba0d1c47344c9822e19042f886031f963e7c264847e9f9701cc320819f20563ec27dfca11027e293452f8cb3068e32d417c8cab0466330a508c13f19660c4c50888c1154e3efc8558cc294233f2c5f4811720a2047c7df8ca903fe2844657823d19852846039864101f6066c0418a1113513efe7e58be91966045c7ef8fbea0a30cb446e500183d60a9412e4fbf9f7e3d541ba4fcb9f963fae46e832d11813f2e0b08ca69f7f045c32085f10c06019c02f8483033e3ed67cf88c114f604844a54f9f9f3e047c09189929f3f23f409388989f27192c6524f8b853e0892362c7610d893dee0608cbf9f3e01fa63bc02300aa28ee0d08182914f3f2c0eb42118eae1a2a09fc211120a08441a6813e905b031c0698a0e90530dfc1dc4211963220a4108882d190628ec08381530382229c6604a3b842220b464186410be2180c6288f7b198228ec591848d08fe32fc58684b111b928ee63b8a3b161931de320819b18ee23727bdcb1909ca229e27388a7164531de090896e947719042f886032145229e320850a905b3e441088b190c8220b40848f87037a327c273850b164520b610886410be2180c416847f097e0c6c854482d961a3e441088c4f149a048c46e472988ae12cc7bd44a9853e3e02108c8dd027e426c8508341042232cc18d8ca702ba131465f4211827a180c10881091f0e06f41b984a9098a0c6a108c21111ba319418d8c5502ba131463b4211949a237432085f10c06045c0918b0d097a11fa09fc211027e42b465a8d6d027a1ca463390b111b91ca658c860302123e1c0de8d9509ce12a459184c3063504fe3948211157229341ad882d1052229c51d813f11b928ee3208c51033625bc08f88dc914f18fc8298cb3123232bc51d8ca903f608bc4538cab04fe0aac7f54a3ba0a624646578f8f1f16018c8288caa8dc3190406c80c70dc20b4a48cc36f06b508461088905865a28ea36fc6170c65084619586df042235b4394cfbf037632ca108c6010bf21ca47c9836f04220d8c15582af0cba08644829053027e158c48c4905995e08d45f490010ca908463948f931f1e08440fa81bb037e070c6538c8319820c6c482815502b63ed45f44729842242b465a87291aae33543c390af06351e1e04881850f0e0602857c13d03ea034c06381bd1b2a2414858815b1f6a30023c3c641006e008c08486e1040d1ca615983748dc309d40d0465d8cba347a108c32b04221b7e1968a5e8ca31dec3944211865a0844553861f05be194417986df046e08cc67c8cfd06de33d236fc211154e1fe42f885f91986366431d9053027e2302328ca870c3e190437086ed0f0e194427284e71522130c28442118c3e0b7c30085f9065a42ac78f86330b321da43bf86df05e6084410c8563153d42ae2f886010c7e15f42a08a98827f3e441b781bb1f5e3e3c1b18023055e020c855813f211619545fd50ab990e42ac0b08be69fbf3144653815502c2320c5f480591fbd241627285f90c06241427390af121942c60aa8cd4a15f130c252476d8ede1db2346c68d018142b665a8f91192d42ae85581bf1f220bec0a9810718a142ae6419053189d42a664a90a79f2232ca38dc77b0e3542961fd8d8ea13b097469f509b86ca427484d50a3897611fa850d09d15ed427e1b78cb2a13b0d341a38acaa1370d2c55c5099a09a363a84bcd8f0856366a849c091212542560dd8362a127096c12c803701b23e1a848c56f1e493e460dc8f90a11b0244846508f812201040218c3518ce423608481970305422e0ad815718a91df63bf877d1eed4226656858319753e160638f849e5f3cbc5f4508788860f946da50858c7e10f4824507f820a416a836c2890516346a80bc43d09e93f4e0368d4b1fa606d40a448a78566229c32e82af20da41fc80b82f920822fd4841c2411a69410602b904aa02f229c159865d20da0abc8388d551f463fec7c9835b06c60d9406d81c30b7e171480b8c8d1a364104698806d0512198c82fc42d0852417a80bc2b3044a00940f1904b202e305411d8d16a0ff0abc83885f90c0641fc03b82f906c608ac0e190818abe12aa83fc641033632346658cab18b605540c48886a0e306fc17d8362a0db0acc32e82af03763ebc1b1803700460be48258bf5040e415e11d8cf0a06303dc818505382123eba80bc23d04822fd45f88f9983c6081a494c32d1251316606380cd1f31063e0c78c591836062460f4c598322062c628418f98aa329c0c78c22914f420480b82af0566412c011805700b241b47d78fa7114e08bc62c81551915229e11788a6a09701cc31f8083019641262ef85be914f22844538059205632a40b688869f4f01d40df8fa6a07316ec2e185c5083a198a80bc2b31a02420480081a31f22391410782111f4618042fc863f1a1e160c2ce85a720222e342b585db1445404666e81a71935400603981a32002008c7d38d54a00301cc8004fdf80e63f7a800cd551fbf0bec7c780829c8b27ac19689c69aab412c64181a5190d343e0d18ccd034a069c6568f91191d340615986548b5f4004037868b0d8203042d7821c8d8f1ddc3634655841e1974037828f202203c4841907f2072023406086850caa) (q (ReplayFast.packedGroup 6 0x451633d910d034601ac34487670d3e051a8a1cc23211a31528a0c1e32172081a885d0df0cf644340de81bb0346031c06c80cd00d636546738d4b01d6056c04582932282030434286890eee1d9c33c86b10d3e442c0a0836506d603fc00281011ac6060c63d82d3030e423412f809d188d45060de913f1b722e346d684211b8944fe06d80d9084e10ac6d68dd71f03157c2e1467b8cf606f417582131a62449c689823f1ba91ace2c18db88cf7443410981bb0346036c06c80cd00d63e048728d251996056c82f913b227a346c849825d04be00dc01d81e503060fec67881871a56023435987790cf6027461590f30476347a359c6870d6603041a481d2a27b084c89d905f221a332c0ad81bb1a4a43940d1806b01160a4c7bd513b8082010c615908d18b544e60359137808e01fa7c0c0db01b23e04894c431084610b47cb91258b86157c6d54f81837644947c0823f1b313e0689290df1f0244a289ac29b1aa13e067c086fd0ece1a240d1806b01160a4c060912d81d603bc67051259f021bf43b3868905d606ec0d1806b224e44bc67e8cc901160a4c07580c09f030bac06c80d3224a44b47c0913381b603340358d07171a0fec682913186f20ee2897d0df224e33ca896d12505d6036c06c80d3019a089401d83fb047e36ea892d0df05d6059c7f591250b06449c895ccf3225308fc6a7512781b2034c7c0512585d60364069806b044a08ac0f18549202a444c68c823f1bb5444e2af8d05047e36c2887c549044d44367c881bd193e44340dd8c970426323486f8c8f0526321c07581a300d6022c06086850eee1c3c06d80d90c9632942df85c5193a3e4e27e8450842706f40dd8f910346036c06c806b0426444c6438c97193e03ac14b910d224a443c06086890ece1afc1188c8b21ba323c0ef821d0a92170c7c951259f22444c11a8c90a22701ec889912501d63fe46675125a226084c0b38feb037a068c06d80d900d608d41188ccf19ea441c3ab911ca24710c47cb511381b208c411c91130426059c7f581bd0346036c0359119220e1d5c88e8ceaa2430d1c558511f99ba2e3466d511d8d42068c88dc06b02b6051a88ccd1721ba353a88bc7570dcd445666690dd1991444e0758ceaa217068c066806b02b605040e980ff2215084e0dd821305de1b8611c8d98842706ec7c8821307c708d47f342139f2206f464f910d0376325c14b8c8701d6068c06d80d9019a01ac88780c10d0a1ddc33c86e1183a010410988e7189e04240c18187013e0ff41fb8c9b08023272109cf910dc2307402081bd193e44340dd8c97052e321c07581a300d6036488780c10d0e1de432b86850eee1ac433c81671fd6031c066821307c6060c0c381d3013a44461b2825f05a50f8e7c88c8701b6033401c80ff02120fec00e8c4f19360f8c0c8809e8dc33e440de8c9f221a06ec64b8297190e03ac0d1806b01b2443c06086850eee1ac48468c4f02c208c464586e11421443e0458087191e43cc60e510d885210b464d8b8d1931442e0c38182a21310a40604fe79aae0bbc64846e1830e3e440d18c8b190e3f9c37051078522077c045868b0d82030410e85490b52170c7cb8dd6a12b0a8484a5105820a06b4045832905de05cc86790070d553f6e84d8af68cc3007406086610cad1b3e39986ce99eb33d469c80931fb5440e17d8918a2030dbc18f50ff8546170a87dd0fb198943760f290dca1fb0fec68350fb8652354287cc3fb1ab543c60d7808921e11bce3b386f2a1ef079414050f5820e3e9a381c6eb0e0543ce047827104b143c61aa81730dd21ccc35750efa06a0302876c77921d71a1c06050e98182114479a8684a1cf0a8c2eb50e581d6332a871c103020232ac7c88c8ca1c334e41948d56a1bf024c80050dd812609bc12d48e782ae239a86dc36f0621436617c83749fdb078c7f650d7865a2cb286ac32902e5434e03580e3013a01fc868d0650cf9433e0828140a19b0ca412750cb80ee12a2864c1bb218f0a841af50c588ae11ba861c08b049d4306199832b1499090e36f82430d8a1dc285fcaa5065a2cda108c211018142f631f85d683030244320829f05a6031c07c818121773e1c08481a0a1730244320802300c6017c51d50b7865e293285ac32d13d542be14e825ca0830cb41998af69fd7071c7c8813f0c0a17e482081bb06223fac7c881bb037a036c06c85f90c0642bc66a8ce70c96420467650af9f2206ec0de80db01b217e4301815b215a327c3258ca5210342042e15041838e247c7f54f9f80d603ac0d381d30282314680386b4923f3e1c0848f912116313c473c161190d195646e832b11cd13261208ceb02b6328a0e3c13f215e32bc65381c717d208d46598cab05f20bf465a83751906056c7cf41c7994e42bc65784c918a2190431f807300ae020c7d880c9033a410465e8cc50bb6172c48f89b10392071c5b683770caa0dd2857c4c918a242bc859c07300ae3d4a857d0af17d142c637e83baa15f42bc6418ca702b63faa857d0a3027e0bf465950ab8e2e1bac34146818d9e1ccc34050a9995240f607c827505a53f2e4a58fbf865a25ba508c08f01f209d481e44c999663efc6548a11022e13245f480731f9601647d88083031e0324063897f12de0d7c1a38cb489931324508813f149a297c460834702ae32d417d8c8289932844659831f2152) (ReplayFast.packedGroup 6 0x45161099143a1ba08c4654505d868a06fc82e864b19a94176218912d034601ac04480c1227a1a143bb8679068a06fc325808901b2033469f825921e6097c82e8c34a27b44b406680db068a06fc21881a300d60224060913d07f60de45c686890ece1bf48a18ccb2026336a8a1c345019a036c0df8431034601ac04480c1227a0fdc1fe86850eee1c3c3258d9109fa112a89ec64b227a363a890d12119a945062c18b18a24333741948583099e2c621a2c345224144f626791378b060c9458c5129868a0704890cc8d0472328a88fcca50c0217e412a8b310d9215ac3bc8b8d0d0e326c21580c0a23b0de43b390b0a233036406681db03be0974647510b8c963542841c42b085e447a67cc25f04b130ce0e18cd4868b30cc1a28cf88ecb1dec3b285eca10308e46ea4fc383be0ca46d0c25f049d33e611c8cea98b71c3c2254c33868a332a34dc34b2241167e561834d15dd0f8e3258d24868b0d141f1859f18661a6c17589191a451a6e1a283e30b3e070c69882131956056c07581a300d6433c34d87770d62076427e8d2c98670f8c1a2859f15b7420c68f459f8b3e16a611a82391acd167e2cf82eb038624646c185a9046233e22d4c213196602240ad80eb034601ac86e8d3d1f860a440608423085210b48268d768b3f084c11a859f195e32cc1b785a88b3f068c11a815b01d601ac0448105219e3e7c350818703161d5c2d4868b0d8208c46d0836f1866284467c43e3868a056c0758213034601ac1f18c5b046a167c65a8d57020a433c7cf869b030e062c3bb8c350cde01fc508804519f9167e0d183e318b60d140ad80d9019a01ac14b82310472167c12c8adb020a433c7cf869f030e062c3b385a90dca0dd41aa8329185a28446794adb8426330a2cfcc5b07c608c411a813d0c0a17e418883450426036c06c86010b3e3fac6578ca921ba32b42d482cd0b7e33148448583171a410c2b5859d15cd167e0d1815b01d60a5c11880db01b201ac0448105219e3e7c350869f0eae1d9c2d4868b0dca0dd416680c106aa16fc194816d21522b642cf8ada98b70f8c109834502b6068c06c806b1956349408290cf21023e7c34f8c2b030e06243b38c5b0dca31648858d1b05264436194835487c7084c1a283e3195634940c6910ca21743cc139910aa21b420461582131956056c0d180d9019a01ac7ef83291a36097487981e52217415c68f5081842632ac044834502b603ac0d180d9019a01ac0c581d31fbe1adc19487571a3619fc12c825f008202727efc1050112438c0b943e38426056c07581a300d60bbc65a810507c63f060c381d31f821ad21f1c2ef027a0f8a1a2c13d06ca0d14175835b1fbe0bbc84083e3a20e01040228c3519fa28441f15107842632d4082815b01d6068c035807f0cde1ddc34d8142a13b036406681db03be4272840c21305d60d6c1778cb5020a056c0d1806b02861a6c3bb866f0c82084c0ce818705d60d6c1778cb5027a0714272815b01d601ac03f8045046a42047f350e39f821aaa7efc365068a0bac1ad834b1a490d161b2815b01d604f410981a300d60d142d48cab0112433c34d86a10eee1d5c33c868b1fbe030487190e599e208fc69a50e3842632ac044836501d6031c06c82b51a3e28441698c2b04be417602090e29fbf036c06c86050c0217e482e905f1a6e34c42e181c306223494890909b07ce34ac5c685668b53084c7ef81a3046a056c075806b0112433c35087570d161b042d482311b4116a62d490e4a20b15242e150e5846208e488c50e383160272854cd5121ba34622d4c06b02b6068c86786a10eae1b34360868b011203ac06d80c701b2077c14880c1043a152416985c304be094412791070b520ca40e18d9a9b43068c06d80d919ea077c14880c1043a40142a4867b8b8635a21a2c365042619040ce83451b4202243208213033a01ac0ad81a31b42433c11882350d3e1d9c3558105030e036433d817502e6133c8408cf51ac6091c0e190e0a1030364879903d1a2633cc0e1910519f9368610980d9046a08c4693467b82b6068c035867b0eae1a840a3467b82b603ac33a867b11cd349e8548cae8cf71a2c3208213033a03ac0d180db01b2033403580470cf62e341fb8409015a36746d082590842350414880c08cf7011406c8d07046a19ea473c06b00fd19ee81e8d5a868b1904109819d030e056c075813d0346036c066806b1956022408290cf0d361a8434f87770eae1d9c337868b0d5605cc0ba83451a560fdc20491371a4d0d1604481a30c0a17e42678d3103860c44692909b068a0f9c06042138346036c06c80cd037606f4109910d0cf6239c8728d251a62332c89d913d1a36424c12e825f006e00ec0c183fb030e34ac046908106d6347c88e90f30eae30ac33f809ca103056c89d90e503a63e7c35b90e30eae316c33f908d013a30aa473c1bd1f22036c06c90df22163eb489488e69f5b17e4301808b011a3eb46a248e7a1be06f40dd8f91034601ac4738d3f199a03ac84091410181420686f80db01b217e4301829b210235428a0d10d21be33340ad914491cf44340dd8f9103460334035912d228e239c0ad8cd5228631541498041021203040c18685030e1ddc33c809d04be09a48a08cc8a2930a4c1448d56a28f06f40dd8f910346036c06c806b0bf2180c896914501820a4c14a90811b35)))) (q (q (ReplayFast.packedGroup 6 0x34c032805d185a444461c4cd9868a437c25491350682454c26482131ff6068c06d80c701b2034c0668ced199a339c888912119b20e0c1fd5165868a0edc06c80d30c0217e40f18561044d458e109834521be3fec8a981a300d612a489a80c10d161d5c37386890ece1bf426480c701b2034c1dd854922c308ac16982eb06ca0d52888c06b01821a2c3ab86e70d121d9c37e86870ef21b241bd83bb0a92089c11581db05d6093c8888354a2bf0d1486f821322bb3fac8add08919890fc62c183f08687084c1a290df195a068c03583429fbf0d1486f8ccd042632b40d1806b185a062c3258d4b06870704647815b219e3f7c1a181d2a2b3192c6a55135852644d28abc6890ece1bf41bc803b00d6443c1dd515585d608928a9c4a922a310bc2108dca9a9f056c7ef44a9876e036c066807b0952109c2108db50cf70fec1c183d88953036c06c85bf0b8a170c2a483450426437c7fd81a3019a01ac33d84a91a9e372414980c122961a24226876707fa1bf41fb83bb06fe36ea254c67b01b603642e1854904260d1486f80cd00d612a48a883bb06f20dfc1fd8cdca2a33fec0d186fd0ece1a24060914f85263332254c06b01b6068c1a290df04263fec06c85c30a9219ec254914d0dfa1bfc3b387570d121a840608293195a352c0e08c8f02b604140a1514d80d60ef2254c06b019a036c0d1834521be084c7fd80d90b86152433d914b068213242df85c501a613940e28f93047e342c6bd82fd0951452e38987170ece1bac37e868f077603041bc837f052644be1fd8d44a24f3fec6568cbd0526441e27e90e88cf713241a282130cf632d47f28cb28cf719ec66a84c9068a3f94669467b81b603642e18549034601ac33d84e5038645140ad8105220e0eec37f87570d42050a883c009220d19ee26483450cf63654852cfe51b0519ee06d80d90b7e17142e18549034601ac85281bf224e041433d50a581b603346c884fd08a21c4c3b386fd07760de41bf90a4a24f13241a28213038a43f67f28c94a1f34194389467b80d6056c87c44c9868a084c0d180db01b201ac2648caf0cf6355c0df81c30cb2333c6488d630b863e040ad81050a92356421690f982863d341de467b8992036c06c863f0cf640148248d688cf70d1486f84c91a720a4c1098caf06523fec0d180db01b201ac06086870ef21aa4364867b1ab22e346ad8f811ad242662c1825504a6005c19e81729acf0a4c1948019003605e41f482548cf7084c1a290df1ff6132469c8293034601ac06086890ece1bf406d80cd1ace19ec1dd837906fe43e233dc0db01b215242a5867a8993036c06c863f209213226c4c6650779132626483450cb2335484c834521be19641f184c904263fec0d1806b19da420c0608689194e33341ba876706522bdc37e85831b1142661a284c90cb20d9c66a4d89a106036c066806b0b4e33745c683fb19b60de41dd4d17971a36e25b6c34521be34fc1098ffb01b60334035804503ba007412883790b064292264c34501b6036482f85bf0cb22db4264836b1b3617246cc44c9a0be0d1406d80d90b7e19641ba8b6d057a437c1f182130c7e345c2648cc51aa2439413f81e3068a437c10990fb198a068c06c80d300d608946c482eb05fa0d5465286e502b604147f4c7671fd113261a280db01b2034c066823b0992089489790a10076078c2c190fc8993084c1a290df1ff6068c03585a501821a2c3ab86e70d0a1ddc35882eb06aa16740e38b55065205b469e81d305fa132268bc213068a437c7fd81a300d632d46cd85a51a2d2db61a280db01b2417c2df865906ea437c109909905762d5c57c8b6d049635446568d3f0c9605c40b6834d1a9607046478f9f82b63e7a84cc34521be036c06c905f0b7e19641f183750426068c03590991ff6198c57c8b6d0b5a43ec6cd509986d6366c8938425085610bc84c512786d6084c65a834521be3fec0d1806b1a2f030411d868919fa345c3b39127192e1a7c175914782b6433a813d0271b66109c6de51459b2a070464b51298d0a0302872c36b0652277282fc63f0bbd345e67e8d6d05fa449a1f1d149051a34fa1a2c345199603ac1098cab011243940d1806b225234c482f80c10d0a1ddc38780db01b20f8c2df85c51f2634b21a2c345225242021a2c34507c644a41098235046208e46758cc31ace036c06c85c30c8218042fc85671a2e142c6e48b8d21ba13f46dd8d4f099e44f61948b12868b0d140df86e0a1cb0d140df90e5052e1b82872c345037e3494149828d1a36347c86e90e487c70d140df83e31f2f3e5c14c829b1a493e5e69b82971b350f8e8968345037e44a406c80cd07c634dc6768d9b1bae3e5c6a8825d03ca08c468c4f978426331404481a300d63e5c06086870ef21b2435480c70652077c127825f1f3605cc0bb8019099e36f45c68db31fae372a1f1d12d068a06fc894821307c634c46ca8cc1227a352c1949145085610bc34ec69d1b71451689e8d4b03be084c66080890346036c066806b01821a1c34487790ece1b2437e82550b0636e45c683fb1b5a0de4809513d81b2033412e905d83ca08c468943e3868a06fc82e913d07c6036411a8cf5846233d289ed05d042644f488eccab046a32ba82ec431225a084c0d180db019a01ac82e8feb195645147fd8cad211203042c18b8d07f61a24821911d1971) (ReplayFast.packedGroup 6 0x9547fe8ca4986731ec05f83430d121d9c34f81c309ca068c0b8832922dd0d0e34487670d3e1a143bb86b103860d1486f8d3f06863332365cc991a86363408290d4817f31ec0e08c3319b202fc339d08319d902fe1a290df02d2444c05f816d030e13241098ffb00d606240c5913f084a10ac8268c9b18de30fc0ad8a1118b2341c12f804503ba093c36587670ce601fa89fcf952267107c6e5512b8ece196a889d06f08563542619cc7b03860d1486f8cd918663f7e89a9174986731ec0e18cd902da061c0b484c904260d1486f8ffb0346031c066806b01821a1c3bc86a90d921c147c18da1171a06346768c3319ba359c2c183ed04a60ff404d825f016a308a6d0c18719b606240c58c6d1876284462c8da11a093e0e109834521be3fec0d1806b01821a243b3869f0d0a1ddc35884c91a7e35447ef8a11225533660c3816909920d1406d80d90b863e0466d818b187628448894c7b82d2084c1a290df1ff6068c03584a91a2e33640e28ff1041e0a5406086850d121ddc3b386b10d3e31ec8998c9f1f06339a899c34521be05a4254821319b207147f8820f052a345c7fd81a3099e44fc5c68cdd2266326a89fc16904260d1486f8ffb0346336c64c913382b63f1a63dc213068a437c7fd81691a2e068c03584a919b207147f8820f052a030434387790d92061c0b6913318f636b2899c16d030e084c1a290df1ff613240b48d17034601ac2548cd9038a3fc4107829501821a243b3869f0dfa1a1c3bc86c9099e44fc5c68cdd0312062c6378c3f1422316412f9132a27f05ac0d18cdb224232627f8c4c9068a084c0e28fe502d2036c06c8f811ae533661a281691a2e437c25482131ff6068c03581bf16da0ca414980c11fe21a1434387770ef21c3c35486c9187205cc00b825519b236b46eb8b8d0d6533660b48cd89a2f036c06c90fd224636b489f8d16a1fb3e046d684231b553fc60c3834521be05a425481bf16da0a4c19482131ff6068c03580c10d0a1a1c3bb87790e1e1b2461c8ff11b5a375c63dcce7171a06240c58db918f6311c2c18c5904be094a7f8cb6d19b3133c3258f94987305a41a280db01b216fc7c085c51b5a336c7c98daa96db36346ca8b8d099e363a254d06f099e352a0b4c213068a437c7fd81a300d612a48a98169198a32b466c8295018105a661c84a9068a437c0b48b6d16323fc40e18d3f1b3645ac2c18d8e9fe305a45b68b191fe212a41db82130c0217e40e2820f0b4e158458b4b6d82d23fc461c81a300d62db487e81c31866353c64b50fd9fe2454c2548213068a437c7fd81a300d6071410790fd01820a548b98105191d43f68b68b6d9fe2454c254816b16da070c8b9916482d305a47f88c3922a612a4109834521be3fec0d1806b22e243f4060917722cd43f67f88c390992084c1a290df1ff6068c34387790d5205d408290fd192d45c60b48ff11872454c2548213068a437c7fd81a300d605c48b880c122e645de0e191759a7e0a546cd5173868a437c10981a301b6033403581c5041e0a546668c8f1a96133c8908d450d420fec3ab83790dfe0ee28b8cc3903461a243b3869f22da13940e1916f986644848a2516d8d121d9c34f86850eee1ac47f884c9068a084c0d1806b038a3f94669916d1f07056c0e98f83219d45b67f89153068a036c06c80d3019a327c2678c6b19353fc661c91530952084c1a290df1ff6068c035813d037e451469f8d9b052a030434387790e0a45ac7f88d8ea2d7084c1a290df1ff6454c0d1806b187212a46cd8d3f052a030406d80d901a60334635416982d22db40e18b6d037e459e1db85f90c0612aa8b2cb6d037e13241a28fe522a6084c86f8ffb034601ac06086890ece1a7c669912119292db60c38c3922a612a42648213068a437c7fd81a300d634fc6cd8cd5052a06240c580c118ce30d43438a1118b21de467e825f0cae1b245b64c39a2a612a4109834521be3fec0d1806b226a030461c8cd8a267084c1a290df1ff6093c12981dd1a32160c8995157a2b2354266cd15309520d1406d80d901a603348af8c6ba2ae0fea61cc213068a437c7fd9153034601ac254913501821a243b3869f0d0a1ddc3588c3918d63544666834322b131ae61c8213068a437c7fd9153034601ac254913501821a1c3bc86c90d520ca466c817298ab0ff41fb4c3984260d1486f8ffb22a6068c03584a9226a030434387790d921aa426480c701b2034c0668187187231540c79163065244440bc80170206093c635825f00c202ba8b1cccd0312317262acc3904260d1486f8ffb22a6068c03584a9226a030434387790d921aa462a832902f2336600c8017049e097c8b14c55830e084c1a290df1ff6454c0d1806b095244d406086850eee1c3c33784c9018e03346a38ccd031630b4508805d016233cc1fe80450896072c03f4c4f82ae01fa61cc34521be084c7fd84a9226a454c0d1806b01821a1c3bc86c902da1a243b3916519b205ac0c3869f187207048b38c4f190e31548b4c1570285313e0c49121189d459e109834521be3fec0d191692242308c6669167199145a66478c1d1916459e62c8da183ba3682890c06b02b6050a66cc18b199a33240ee8269049d30e6254821302da061c1a081c519b206240c58c391902192c63d4c39820e04c41a290df095244d48a984c904263fec0d180c701b2)) (q (ReplayFast.packedGroup 6 0x1ac1dd4da3816a024c82e4029816a36e46e280d1019610ec6d690331b2a41746a58029227e3ffa014c0bf06be0d8c05a8db906fe107c0778029011201ac8b883bb0a9216ec2e28da30512358c8b9c36f1b05368e20f80c10d0a1a1c3bb87790e1e1b246d1517185d636e420f80ef011201ac37e86ff0ece1d5c34486a101820a44698830319ce451c63d5033816a10ec6d6837f0196034420f80ef0052022403581af20ba352c14980c10d0a1a1c34487770ef21d9c38786c90dfa0eec2a485bb0b8a368e22683fd07ca0ffc20082531b46311c12f9032a0bb400482e516f80d610b4812806b2161443e131824e816b02d415682a3050e037406784cf0d962e341fd8379221d457e06086850eee4536387844ca21f443c897cd2d222708d46ae510f9872425e6948f83846a3562365cd5b099308d469540b5817e190431f86cb0b7e02d404a83f709920fea05ac6cb0b7e00a405a84cf017e19046c78db506be417c6a7850b19ba207627e881c9a9f0b241b787d28d9702d426785f90c0610ec21b8f83095502d605f86410c7e02d404a843707ee0fec2df84c9805e0e0c84b80de816b13241498d4f099e06c4014808900d631ec6da810501de108c06086850d0e1a243bb87790ece1c3c35486c90dfa1afc0b980b50b8615248718da91f0234ac17781df043902d66da842301de034406b80cb087636a436580b5049d132626783ef0992025421b802f07f5439613290e49a9f01d401480bf0c8218fc26482931a9e025421b83f707f6037c2df8383212f425c20d4d4f899e06c4044806b1b6a03bc21180c10d121d9c37e8d4f0b8615248718da91f0234ac11c8dbaa1c7108c8a64d4f8112133c6da80ef036201ac21180c10d121d9c37e86870ef21b2435486850eee1c3c03a80d1019610ec6d486cb049e02d40b98a2780320ee2365c06b03b6006c0ef83bb221e34aa05ac1870c8218fc12f86cb015e02d403084108d9736d42118c3f0136139c22544c9899e0fbc7eb84c920dd00a60b68171144e00a436582af22263652365cc9f017e444c6ca836306be0bac1b28f9f19cd00a601480891a9e025421b83fb06f2438c14382af1b221b2c5b650e38c7e353c04a843707ee19041fd8383083600bc8714d4f8052133c513817102da02fc63d8d8f055e0d8c1af82eb06ca3e7c66e4029899e0ca46a7802d005200bc06a80d704ba44ba513ca2722263654157913fa0e2360a889c3291a96024c80082a920bb097482e8d30944f01d46a7911316da0abc05f835f20e2133c7c18095086e037c2df82d1144d444e26780751a9e3e0c04a843707f60de48898287055e30e46c851138c7e133c7c18095086e0fdc32083fb0706106c03a90e3817e16fc06f909781f2177a7c1cd8f055e41c46bb4d4f899e0ca46a784a901264004154825d03ca3e0c7ebc0930552097401d843707f53e0e1098d2a9a9f0ca42644cd98ace170a264c4cf017e190431f83ef012a10dc1fb83fb00760de41c1841b099230e46a382a904b930e604486cb81de3f5a264c287051a037c12e80f91a710fbe6a2809320020aa41a2c25d1a560794109c2311a0d05a686f8d46817f44b41a2821301b603640b480bf19722e347c0915e86870ca40bc40bf817e05a4109834521be3fec0d180db01b201ac1f781c303823ff461c84c90d962e341a18cd90d521de434380c121c6425c1948b191a9e16b46764cd982ea05dc0828329192d0d0e06c80db068a05a40e18ffd0426437c7fd81a300d6444c1a180c0899330e41f781c3017e05a40c38cd909923e0c5c6909706522c642d6913e9f0736cc8138da1884a4132264c18719b230e406c80db068a05a41f781c31ffa070405f84c90426437c7fd81a3018e01ac06086850d0e1ddc3bc866f0d521b24382916b1b422e347c1810502f20ca466a8d8f02b645cc1f84f83992e326c6b383f09b4336341948da099b330e406c80db068a05a41f781c31ffa437c8898f829873036406d834507de3e0466c86ca87df0d1486f83ef1872036406d81691ffa083c14a84c91a2f3f9469e43ef98720d1426481691a2e02fc10990df1ff6068c03580c107de3f940df820f22e245bc6698b8d04260d1486f8ffb034601ac06086870ef21c1434287770cde02fc64a815b22ea0fc46bb517580d645ce004807ea2e305a46b9516f868a45b686f8d3c87df1a1c3bc87050d921aa47fd81a307de05dc0ba80191fe20ca46c68d9b171a0fc46c743ef8346031c06681871fe245ac8b68d8d19aa2e340c4818b1b1e319c61a858300ba0fbc1fe80b0a2db0ca46d08b19171a1ace32586b2a2d733b46cd8f9b0652097c0bc8017049d3fc68ab8d3e98730d140b48d170426437c7fd81a301b603640358c391fe21c5c0df86eb1ffa459634780c0a2a7192c6dc50d58652160c19e825298f7327c2678c9a9867375c2678f948ce736cc3258dac817f05a41a281a301b6036463d81c3038202fc7fe8c3321aa1b2c5c68f81212e0ca48718d4f0ce5438e652842b1935353e0358d4e8d9707040e1816904260d1486f8ffb034601ac66d8c990d9604140ad90e2a1ab437c6a18f8122253ff67fe8293052a36347c08d9a9ffb437c69f8d431f0244d2619c0bf18f607040e1816904260d1486f8ffb0346036c06c806b01821a1c3bc86a90d921b2c5c68f81068630cc0b98017020a) (q (ReplayFast.packedGroup 6 0x34a424d8c8d020a12240a1815f1a5d051e0358fe71ac232440af8146a34f02fc32091a71f0546b614d81af23571b2c889c08900d6030434487670dfa20a21f0c06b01821a243b386fd0aa645dc889416b8126022403580c1005202fc14e90dd2102096412e825f03b605ac8d483e11b5146a632091a78872309e79d84f487c31a1c3bc86570d0a1ddc33c808900d6341461d804507c105ae044806b01821a1c3bc86570d0a1ddc33c8c27008a08c46958c2b06fe05aa613c6870ef2195c34287770cf202240358d07184e0dfc020816b82d602728cdc29b011206bc03580c10d121d9c37e8d451a36465c6a1849b1872323a8cbc55322ee351a7d0c0292326354404990011a6e3e84854cd510126400469b82312151464e05f843d09ea13dc8c990df055a3e042df8d43234617148cb86f90eee1c3c2288d46a32702fc21e91932336469668d82351a71468e8cf8da92343107c6d5519f884e10846da519d851a0a5c68f519b8c7e0aa4824519780d620a41f75193887a429627a86410c0217e415185c30ace3cee244850e987304141a2c2ef20b500a6014834518723cec8c38d952027404c8525187a30e02240d783292326465c6b151998c7e172c2ed85a7166d465e1208dd4a3272e346eb8dad085e0a5403580c10d0a1ddc34487670dfa464c03b86870ef21b24387829f1b8a465c8198549044e076c2d38254a32f0a5404a837900360fe412a83fd0b3a11328c9cdd71b5a10bc0358d310aa60ef279dc3451872352c04a90011a623cec04a829d20b930e61a28c39230f03bc6e251838a962cc28b9cd311bae18042fc8dad21e715ac86ac5531661420614e90f2987300a41a28db91872365484090a59a62429432c5081868a404e79d80bf054245cc1af4c3980520d146eb842b011201ac0d7829b01821a1c3bc86a90d9230e486f8d4b0b060ca486a8255002e05ca61cc029068a375c2158089035e01ac14d80c10d0e1de43648d311872352c2c1832903be095261cc3451a6200a46eb842b011206bc035829b018230e479dc2351ac530e604986870ef2195c34287770cf20d14044806b053a43cc12c825d188e097c0ed804107c345ec04e83e102d705ac00e4345a25a30e40148345202642046cd8295224606c4044806b01821a1434487770ece1c3c37e91830cb22db479d8d90a30700a48918089036230e41a290132102366c14a806b01821a243b386fd0d0a1ddc387829f232636448b7cfe51af5404e1a280292306461c80980ed01de36441508d5ca02700a41a29183230e366c04a80dd07f60de41438b8d224606c4044806b01821a243b386fd20260a8484b916f0aa61972809c0291b3601ac5b690131a49461e04a80dd07f60de41438b8d224606c4044806b230e030407791958c96372a8c3c64b230d4636694854b1a69461e34487670dfa448c03583b91b65460e8968c390052460c6cd8295068a2e3489181b1011201ac06086850d121ddc3b3870f231a461c84b465d8cba348a8c3c6bf0dfa3cec8c3518d8052448c04481b11872460c6cd829500d6030434487670d7e1bf434287770e1e0d145c6918d23272e3405f8f3b232336341af918f86de35ca8c6d1871b55462e05f902d9a4a40b41af518985d60d8a8c3c295017e01ac6968d9103be154c1b182eb0439460e0148345187242060d880890c9642028bec38301f2106a840d081221703bc6e550818526448c03580c10d0a1a243bb87670e1e1bf45c68db32246372c79dc06b012a139c1dc844b06f20ff41fc4c39868a2e3405f85f90c063cec61c90df1a7e0aac812c363060612aa61ccf3b18724094153829d20e3349411a8d56a04b30e40148f3b1b360d1405f917d204a3e5c147829906be347c816c36f1a45409604a825d00760fe41fe81e504b2097c2fc8b8d0c0215ac89181b1011201ac31f80c10d0a1ddc33c870f22f6420487980ad0bb6139c7e9902d089e34b42a98daa9fa716742d0902f02da26b26cdc20f1b3530e679d8029224606c4044806b1aa2346c69f8299187245f48128fd2987300a46a88d1b053212a41a2809501ba0fec1bc8c389fa71a7c05f836305d63f4c64790711a793cee1a280951e76037414383fb06f2442c86f84a9187330e46a3510b9e76442c14e9182a30b03b40778d5ca30700a432591819f4234da885c02922153cee014917d1e7645fe86f910aa2fb03b407180ef1a8e35748798c429e7700a41a08f97068a448c0d8808900d6030434287770cf2192c79d517b80820282840cc2b0462309a79dc095011202fc6a8825904ba097c01d81e507f234641fe8f3b008a028462643458052133c1a290811b1e0aac15086ca868b133c6da80ef005236f489181b1011202fc03583451a8a0a5406086890ece1a7c8bd80b51b1e0d8c175830318f6451c66e517b817e34ac3258d8f22f20d7a1a2c09320020d128bcc2351aee0dbc6ad5081899e02d63258dbc805302d40148095171a10dc1fb83fb1b5a0ff41bc8dc52102108407785bf0b8617142a4844d1e6e40ca014c0b50052420615182ad1b47358c11a8d30805302d46e280291b46352c8409171834a339a840c5c30a9202d46dc80bf227e36541b19171210245de20f806b202944fe2e18549083e03bc044806b0526030434386890ef21d9c35486c90dfa359c81990819b5a3e048408d30a067) (ReplayFast.packedGroup 6 0x1d9c37e91cca27b190428580291bae33b485484fd227947361db83b9077a0de41bf8d77208e36f21f7c421011201ac1f78d951a4a06c48e68d9b1f2e154c6c451cd884200a4044806b086e363c1bf91cd22ee153c6cc51cd8df61bf43bc87670e0a1a241f580c108020a445bccc35210234fa1f7c421076e022403581af07de3e5c21f80c10d121d9c37e86870ef21aa434287770e1e19bc0d780d1084200a4044806b07720ef41bc800900320fe403f817902ea0ff4194844b2152072c2a98cca87df10dc0d784210052022403586410c7e142c8e680c105260a5c1f78d311a36332c84084fd082e30ac2008b78a39b10dc21091cb80d61a1c34487790ece1aa437e91c90771458e0d780dd01a2022401b80ff020e09740bc81750652458a8e4c1af0052022400c837f02f20ca41f74029a25a00a283fc50f0912350c64c829520fd463e05f863f055a3e042df8d8d06be463c2ef51c78e1e11428e2cd8d0936122464b8d93020a06b40af8fc4a38718fc8e0c2af209146fe05f90a48f0318fc3c05199855a46628dec06b23320abc83851bb82ce06946aa8cd502870c0c1b14029828600a405f84f50c8246ae260850ea34f03e479e5199884216fc2e185c502d715240b54d77812a0fea0b5c3bd1e6e11420a1c143005210e421e816b1b1a35dc6ac8659232308d46944d77817e03740a18029087246440b5c143005210f40b58d911aee357432c918b846a34b26bbc0bf01ba050c0b58d9106be0dbc6bd416b828600a421e8d9b086a18fc0b58d770bb6462c32c8d8f1aae160c2e58325166d462e014843d0c7e35dc8cc5189a05e168459b502d8d121d9c37e91ac9aef050c0148435205a46246c78fe51aed46268c48143005210f46cd816b087218fc2c1918b166216842eb8b36a31718042fc8560a3130c940b5502d828600a40b5843501ba02fc8c4902d1b1e0d7c1b78d76a05b00a421e85f9087218042b581431b36037405f85831662154c8165189828600a421e8d9b02d60a5421a841d01ba022405f806b02de030434487670dfa1afc8c581df0aa645dc10e91891b1d05ae014843d028605ac8d390df0cb234fa8d3c029087a18fc0b591998bb6050c6cd84350872107430085f90ad6465c0b7902f0aa6466468f502fa05e2cca8cbd1ab21e70a3c14c8d1e9a2f08d468d416b828605ac86f8d171a7d05ae0a18029087a366c21a8439083a03740688089017e01ac30085f90ad643cc8d391af02d6420468d8299232e343c332416b82d6069461151af8c8218fc04b8401082e467a8d3cd45208e363c12c902f06be0b34599519f960a169c58150f38286107406e8089017e05bc0b6919f21e605ac8408d3f06be0dbc69e416b828600a421e8d9b086a1074616816b1855467e0a18029087a366c21a841d1a8a34ac0b5c29902d543ce020837f0802027c33e87670dfa469a84bc2ef209b160c55c4f83887236aa0a1d12d02853cf603b829f01bd35866da8dcb0b0635826dbcc432102351a66cc6010bf233626d0c6a90d92425a6b0c3b70c0217e48798d2c828700a405f814307be10d427a8d611b6e3684017904d1b8318fc21287811f2936860148435171a02fc6948da1214a3e0a6d0c3df1b4136de6b08029017e050c21a84f50c7e10bc2108dcb1b6e0ab401790489b6f10d405f90a5225d00be04a83fb070600bc1fb863f053e037c07c8f3c9ac3050c04a8029086a0fec05f84f507ee0ff41bc8d61052602240d7806b01821a143bb870f0d121d9c37e91a709ee112c82641439ac20ca40d78029011201ac8d7841d233e37046d4849b0912326c6db810502be050c35087570d9a46ec7c08dbd084a36d27c0c2ad1f0146ee20e8293017e34ac0ef82550b5a08d46de90a51ab537060148d61235e467c194841f07ce13946d5848911ba40fc0af8dc0a36f0dac57b51b38c7e4122833d06703b146be6b08293035e00a4044806b01821a1c34487790ece1aa4364869f235e46cc84b8da90936326c08284890286057c6db51b3a35e35841498089035e01ac06086890ece1a7c34287770e1e00a48d88dd1210a34bc8d98c391b52126c64d5085817e13d427b82ad237242126e8c06b1b6646dc24481050286057c6e851b9853e44942df85c508a146ce0148d61052602240d7806b01821a243b3869f0d0e1de436483291a5e077c12a83e5236540fe81f8c9ca36f36cc24d8ca4987306bc0448c38a36701ac06086850eee1c3c8d991b5847237228d9c0bf236213d427b844aa36310e421e8db2a35f35841498089035e01ac06086890ece1bf4343877906520ee48a8c6c90d52022400c801b02e6426619e824ea12f0ca414981af011242623c0c2ad20911d463a8877b0f02193266cc2a319b13e8621e8dca9ac306bc01480891ac20f7c7d090971fae45446d0cda11f29425e1ef906f0842351a7d0c435012a0fec1bc803b171a0d040358fa120023f5c12e8f97053a030434487670dfa469c84b4fa1817e10d427a84f7012a0fec1bc83f707fa0f7c83791a70df21ddc387844b1a8d35867d08d61084a10ac6da4d619f420a6c0d78029011201ac06086890ece1bf434f8d6121be35148d68d499a86126c64781050912050c0af8d48a35b0dfc8d3c06b077135867d0829b035e00a48cd816b235a00a40d7829b011201ac06086890ece1a7c8d38d2f80d6))))) (q (q (q (ReplayFast.packedGroup 6 0x22403585bf0b8a1c1c8888cd4909b1004426511189ca0d3c883470784260a7c09985c30a9216fc2e290df09ca0edc014808900d601ec320850b0e0e453c66680c1065246d433dc8170cf51c1e27e8f9310ca452a099c213053e437c05f813306820d8c7f291bb05d60c0c3838d73192a083a867c06b228e339a64ac08900d634f414a80c10d121d9c34f8c95219e056c6694d73887635ca6d3cc5103b11c1e0998213017e0a7c1b1830305d60d048dd808900d61c1c1078da7202610d4888829501821a243b386fd0d3e44da1f8c37f07e144de1dc801906fe052464d511184263f948b647078c0604cc10980bf053e0d8c18185f9076e10f4255413382661c1c0d791c508723632383c1330426437c8df80290e0e417669f8d8d1b362e3489b8d8e8e0f084c86f91bf1fbe022403580c1026600a431f91db0c961c1c1948b190b3a175c58d47079a9610e46a14133a37e084c014808900d604cc0d781ad238a366c64b84351b1e0dfc82e87070ece1bf488841338426437c8df8fdf0052022403580c102661a1c3bc8705235a36546cd84351b1e0dfc82e51ad8426437c8df8fdf011201ac060868b0eae1b9c34487670dfa1a1c3bc86c90d5204cc065829f00ee00a48d6832902f2006400b9033049e152412f9160a35b437c6a5843522ff1a243b386fd21be46b46a24133a37e084c044806b01821a243b386fd0266369c888d1c71ad9369e27291668267022403580c10d0e1de435483b709ca10fc06580d104260a7c03b802922fe0ca4888817702f2192c6d3818701fe040c1c18c8107f201941d28132a2ff45fc10951c7853e01dc17e822b0a920ef28dfc21321be00a4044806b087a10ec8e291bf1b1a350c84cc3290526030434387790d521b240bb8179002e42628e2c1af036236528dfc08900d6471406091bf238e0a4c6b651c78426437c8df8d3c869f190427e850b069d47168df8437239635b28dfc437087a084c86f808900d646fc8e280c1229f453c66a51c5a37e472c66a51bf8426437c014808900d6190428591bf01820d3c27e8d950526352a1a7cb13176609341a78d3ea37f084c14f807700d61a1434487770ece1c3c34f91b50a9216ec11585c505d60bf47c99147a28e327a8dac6890ece1bf434387790d5245dc81991c91b1d466e2c18d3c99d702fc150835f06de334a109c213054202fc1af836f19d6348a8b8cccb0c82142c69884fd1766169c5d84ceb817e084c150835f06de08e46c34a0d836245c2434c5490a9e16ec67585c51f25219e6cd8d250c0217e41db85530ad6219c4348bb7162e037c2ce829d177234fc163824b141946566cd837f0aa6408288ac2cd04b1084e10991b51a5942a68ca8dc49e7742640bb43ef8a9e3722109c3ef042610742108425083e46fc7ca4213842634941f78029011202fc0358f3b09ea46fc27b8f971b36471430085f9076e1b842a9856b0df22edc3bb859d238d3cee0148089087210f421a8d8d1b36363c2a9837f22ee417437d8a278ef21c12109c3ef017e084c20e8421084a107c8528f9484270fbc05f8641042613d48528f971e76289a6cec093053a037a513c0bf214a02240d7806b01821a243b386fd0dc21a1c3bc87050d921aa434287770e1e13d427b8d291b66112c1fe8a271b5230ee04a83f6944f00a404491cf08020fc461d90811a851b8603591cc842706bc1f7808900d610e421e84351f2e030434487670dfa084c69491ad1a55084e04481af00d6030434387790e0a1b24354843d087210d401482131b5236748e783ea842702240d7806b01821a243b386fd0d0e1de4354802904260ca4339ca2702f1084e04481af00d6030434487670dfa42a48cd855321ba45dc10943ef87de3f0c33986e11a493f0e211841f0d3919ce7e183ef23ce3e5c33991dd011206bc03580c1171a1a1c3bc87050052022488a91df227a0fc48a951df971a1a1c3bc870500520224854864b23bd445634387790d521a143bb870f0cde06bc88a51e799b20a8c8f2c3c90b85375603580c10d0a1ddc38782391baa3e4c67551e3812609648f0c2cf01bd3f0e1f78029011201ac20e8fc31b2a36340d88b8d0876363c7cb8d9b01821a1c3bc86a90e0a417400c8179066205d282ec3f107d634fc200908118693f0e20e83ef0052022403581af1f863e5c060867320ba47728efcdb91a960fac8408401188d476e34387790d921aa40d780891f2a42a46b391daa3bb34c48e8c64b1a6d41765c686870ef21c148e891db0c96107406e80d10052022482e51db8d0e1de438286a9035e107406580d1005202247ca90a907d60ca41fe83ff080205dc6d38c4d030e0184058505da0ba36e41f88d4aa3a31a1c3bc86a90d0a1ddc387866f035e107488ac029011201ac004801900fe05e40ba8231065242a4320850b222a072c5d9859d08a13f0e0d7841d01ba03440448437087636a4694829701821a1434387770ef219e435486c90e0a36741f580091ace350c84082591876097c0504d9d852e032c068808907fa0ffc2008d9d187642040308d431f8602ca8e7c1af0112359c6a1823121ba34121f7c08900d60edc21083ef19b23e5c8e88d950362473c06051d1876e0fbc66c8f970842022403581af23a203028eccd1b210230aa8ebcd3723ab153c6ed51d3816a36e28e8c06b08420edc66c91cf8d12) (ReplayFast.packedGroup 6 0x51a62acd9b1b1a34fc2e58b8d204921be6a890fb1ffd1b2e30085f91b6615ac8164147805e18fc33985db02d600a4044806b1aae35646b48fe5035e0a6c04990010182347c34487670d3e1b2c24d8489028d19ce0b5802f017e19cc157836310de1e0417c8d7290df00bc62a886f238531566ac843b238519ce0b5802f00520224035867318aa437c3c083e3087a10ec8e28d8d1a86030419486870ef21aa43648179002e443a62ac16b18aa06bc0d691c51b1a345e24d8c9698ab05ac3398cf5005e18fc2ef808900d605ac339828d01821a1c3bc86c90d5241fc0b5867310de16fc1548d1690df10ec8c84673805e356421d8f81042716a468f416b805e00a430085f90c7e0edc33985db02d619647de856b205a402c68f85530b3a2eda0b5c02f0c7e19cc2ed8213005202fc035903921be3f9443781af238a366c27a85cb205a13dc0b5486f8ce640e486f8fdf005200bc31f85db1fca084c044806b01821a1434387770ef21c3c38290711b3634fc2e583f110de113462a8d8ea0e319cc81c90df1fbe022403580c10d0e1de436486a90d0a1ddc3878029005e18fc2ed8fe5042602fc838907f86523ffa838cd510b96114432584f709ea352a81cc02f0c7e19cc2ed8213076e00a4044806b0c0217e47cb856b0dc203040d78d9b205a355a370c6890ece1bf4370502d8b96402a64acd690d97192c6b14673842600bc31f91c1005e084c3c080bf0ce606bc8e284f509ee46f2339c02f011201ac365914901821a1c3bc86a90d9219cc64a832919eb08d46924c95805e18fc2ef8ffe8ce70224035802f2292030434487670dfa1a1c3bc86a9048e00a487086728d9700bc3658c95233a0a2c6924c958d96084c044806b0182345c7eb82a9220a46d2365c02f1aae34e47eb82a91929084e01780290c7e1b2c86f82130cb2176c7f28cf5035e47146cd8d3f086a172c812cd8f0b062eea67ac029005e1b2c86f82130cb218fc2ed8fe51fbe022403580c10d0e1a243bc87670d521b2437e8cf5064a3ffe014808902f22c6c00b82bd049d3f968708d691632368e2ce8b1a99eb18fc2ed8d3f1a7235442e58bbb0c96169c6a59177086a3512109c6cb01ba02fc21e8213238a050c7ff4213887a1b2c06e83b7017e17e43019025086e0374017808900d618fc67a9149042533d621b86cb21be0374017808900d618fc69f8d39051a084a365c3b7005e00a430085f90c7e368c2ed856b19ea06bc0d88d9b2016172c68f8d631fca154c21a8bb70b061b2a805cbbb0b4e2ee267ac02f1b463e0c06e8089017e01ac0608cf50d121d9c35f900b06c63ef4175907b0cb9402e0178da31f0633d4123808900d603041db85f90c0215ac31f85db0052402c81c82351a62349469b8435065240b4823902ea0730edc2fc86010ad6347c8708d690aa62c5a805c02f201608d48e88d24a017355c3258d689f073e5c8798fbc99eb00bc06e80d11b46469412e803b011201ac06086850eee1c3c67a8f83232e3eea7c1c3f907fa11342e591809b4700bc21e8f830362368a7c1c02f2016091c7c19013a0da0a4468f4f83817e03747c1835f086e444c8bc8d2aa01703747c180d1005e02248d2825d03ca402c809828b20ad404e06e802f19e9402e06e80d1017e0d7c1b291a504b2097c21b806b01821a243b386fd1fca40e42a4823522ee34aa7f2c0dd19eb33d468f4f83886e03740179071192b00bc044806b0c7e4674109c0c1236a1524099c5df0b7500be05f821321be0a7c099841d0686325489291231f06366c215802e9f07448c01480bf20ba46a46d54c9586861074213842d005f37146da802f09e90d0e20e8421084a107c7e18f9509ea3e040178da88267084c14f80bf068604ca33dcf830cf632546c8864b20b932566e5867b887636aa099c133042645bc33d4707887a371233dc1330426437c014806b0112364484c8d468267084c14f80bf02660d0e0d791ba826704cc109829f21be022405f864106860d041b182eb060619ec383918f041e325483f84f4992b02240358d4b219e0a5480547078cf60d0c10980bf053e0d8c18182eb06be3f941a0813321be00a432084e5192a142c6cd8f810b7e336c6a784fd10c919ee1a18213017e0a7c1b18303026617e430183b70cf61c1c8098ffd89ea374626084a68e0f3f946358d828cf70d0c1db8213017e0a7c1b183030bf2180c27284aa868704cc109829f011202fc03583431ffa030434286890eee1d9c387869f0cf61c1c6e88d95235236326e8d0df005202fc82e84f51ba200bc6a483291632160c8d48da89a9301ac6a4505d9b5a352c6eb8b8d065245046dc47079f0242146d6467b811201ac0998213053e0d0c7fe80c10d0a1ddc38790df005219ec89b905c8cf704cc1098f81237213f466d43438266084c86f8029011202fc03587070cf63f7c06086870ef21c141a18d3f1b3636541f884f5005e363a1a1c6890ece1bf434387790e0a1aa410990df0052022405f806b227a13d401783b922fe00641a1513d805202246eb8d4b230e0fc46dc467b876e084c14f90df18d619ec6ca4c6b817e01ac27a84f7233119ee014807b1a9644fc194867b1b711c1e0998213053e437c03b8029011201ac3838fdf01821a1c3bc8705226e34fc6cd83f11b1e0254635513789ca192c89e47078266084c14f90df0052)) (q (ReplayFast.packedGroup 6 0x30434487670d3e21bc0358553194a3204693c2ef20e916be077841d01ba0344035802f1b7a34ac34d8c9b0b5e31ba68bcf9122cd16be04581df05de055c2d74c6b9aa2154c68d434580523fac662834521be31aa1a2c029198a3fac655834518d74224332c43503010d160149142868733140c0c64b198105a601480bf0c820a8c8968169196a02447e48185005604243328029215a32d404880bf030a04246338157211e01ac20e84370876363c6c6837f1a2d05a61518029017e19040b48d7302d20d0c014884d068a31ac15185bf005202fc03b8f811e7a0b2465c82cf030131ae15181690b7e0d0c01480bf0c0a17e466c8079059209841888f9121450d1615185bf225a0edc2108cd918d60d12426c6410c7e02440478095183e105c4268cba868b00a410990df00ee171489680bf00d63cf416482cf030233048938ca682d300a42fc8603087a10ec6938169068a32f2693c029087a084c21d841d01ae034489682a3017e01ac62a8cb901160a4c7c881850182326407f81090d1231b43b381570d3e05046a482ef1a5105a6014843d087610dc2fc860302d232ec1a2cf91095505a61a290df005210f4109841d01ae034489682a3017e01ac0b48f91030a00dc07f8109044e15248bb802f0dfe0a4c3ab8c8f18ba1a848b44169868a437c014843d0426107406580d1225a0a8c1598cad052605a401783fd07fe10042a48cb7183e16ec03080b3059a330c11f8d26868b00a421e8213086e1074068912d054602fc6978d2b0d3632ec14b808b068934be014843d0426107406882a3017e34bc0c2803704ba368c1498db7852e346a6d1c37f011a44b40358fd49a5f00a421e8213083a44b46558297005e0fbe2a78cc2868744b41518029017e19041a18cb501223f240c2802b0212199401490ad196a024405f81850212319c0ab908f1fd601ac20e84370876363c6978d8c868744b41518029017e19041f783431ae732f4675c0911f92061401581090ccb35cc06f4343a25a0fbc01480bf0c8219941a18f81197202447e481851e7a04246b94343a25a0fbc66c8b8d0cca0a8c2df85c506860a4c0458029017e01ac85282131f86030434287770e1e33ac6ea8d2a99d7171489680291fd60f942264665854644b41f785bf0b8a170c2a483430526022c014806b076e108466c8c6b0426030433286850d121ddc3b3870f0dfa438c2268cc11b720ff404883f687df00a421e8213087610dc20e80d701a20d0c149808b054602fc03580c10d121d9c34f83ef1a9233ac65e8f91030a327407f810918e745a46394d49805202fc0358cb91f22061464c803701fe0424636815702820bac7c54ceb805202fc035866519763e440c28c9b01fe04248b48c6e87df0d0c0458293005210f4109841d00d6030434387790cae10ec21b80d1054633ac3658d2d07de36d2675c08b00523fac05f806b197234a46d4818503be0fa407f8109003a010c63646cb805210f41098437083a034405f8665197634ac1a2cf91030a326c07f834486870a8c01480bf0c8233ac36590df1a8e32b41a180911f9206140848d491e7a35ce07c81a09a9300a46568f91191e024405f8185021231740ab80431fd601ac21b843b0d363154697c3e91a2f01fc1dc8cf59fb219ba339c029017e32d469f80910ce51b2e67582a3005202fc3658cd90b7e01e41db85c523c641bc6a38d1b011a107c14b91a904263752365cceb054600a40688437087a10ec3658c550d36084c14b83ee99d7038c0778db687df023420e82a300d6030434487670dfa19941f7901498ab00a405f8cb90ce6350a365c029017e32ac3398d1a8d3700a405f8cbb1a8a19ce80781848ccb00a47f583e502d1084e0d981b7193e3e446604169811a01ac01780c10a921a142dd87770b8a45320a3cd4521ba341a017c06b011a19948bb4029805e03b40778d5d005200bc0758cea80fb34946cd86010bf215ac6c68553176d00a601780ef01c603b46ae8d911b6e0ca4017802900fa2352017c213005e051c0b4841d1aba1e048c5459f86d62bba130c69b0b3d084e0b4814720fa372a0b5d0051ad105a6017816b02d2098432c82128cbb2e342b5426182d205ac0a380bf055e0d8c13082890d960bac0448d2d0606327408281ad20b505a60a38d9104c205a40a3802f00520ca458c863f0bb6368c6e542618cba437c0a38d4682d3051c339808900d605ac017865d21be0f8c06086870ef21b2435481691b22051c017802901120ca440b817902ee005c0818187049e097c132826118e6310c685878100c6032c057486fa0c234da365c23502d519ce0d78d908cbb05ac0a3918a82d7051c0178d5c828f00bc01486050bf2051c20e8421084a107c7e18f951b82470c7fa865d171a126c6c78d2b02d6464a32ec421232105ae1888c9b06520bbc5584147805e19cc0a3865902d6084e11a865c82d700bc33981470cb2084a0a3c02f0c7e19cc2ed816b0052022403581470d96437c7ef8c55035e030434487670d3e21bc2e5864b163641741948d4890df19cc36590df1fbe0224035802902d600bc31f85db028e31540d780c10d0e1de436486a902ce21ba365c147005e18fc33985db02d600a43658cf5035e06b468b91c499eb051c67a86731f2e022403580c10d121d9c34f814702d635cc32582351a5e34c26b9c6731f76) (q (ReplayFast.packedGroup 6 0x3eb4060466580d61a1434487770ece1c3c34f85af18e632722d7c5cb08990d460358d51194a352464042f1805201ac1784345805201ac7c882f1995e3fec66280ed085e030434487670dfa0bc48988d7685e300a43328cc4830310dc3c0416980fe00bc5c683df02d246447fa416980fe00bc0b48095017e05140c2803907f616bc21a90a882d300a405f84371aee00e47c3911c805f00a47f5802f05e2437c7d08f911a5e00bc17890df1f42024405f8185021201fc8c28f91226a06040358169193631bc6a2804302ae022c1a280c1083a37046da434580d632fa0b4c02f05e2437c7d08091017e0614084807f230a3e4489a806b011a05a41a880c082d300a47f590df0d3601ac34287770cde0d142c1816918b90d1634287770cde01ac0b48c8085e301fc0a28f9105da01fc0c082f109923fd2178c02f1f2e01fc0a282f1068a0d462159132868b424c12f808d012202fc0c2810901fe3f240c391851f2201ac06086850d121ddc3b386790d3e0d1411a913b013a30ac1399056868b01ac6488c611a4e347a178c2f106890606017807f00523fac1a890df1f423e448c283e11a5e3e8404880bf030a04247c89135076e409c03581811ae635120c0d13500d6023406086850eee1ac433780291fd63e4434d8091017e06140848fc9030e06042c1908b19da1a761b581d28d3721bc65243e19ab634e42c18d6886a300bc03f8f9706a23e44176807f005e3e5c1a88091017e061408480ff006e17e47c89185076e180c1f08ffd005e3e5c03f8d1706a10f8606e825d1ba90d461db85f90c0215ac81380290c7e331465d8cab0aa60f842ed8351205d0f860468029195e03b41f0402f80fe00bc3c0807f15b616a603f85a885db06cc0d48c86828b00a488e402f80fe00a405f806b01a2035c06e841d087a10ec8968213005e3e440c2803701fe042412e83e3028a35646d48c9918da02340ab80c10d121d9c34f823502824554694414580fe037406880bf005e061401b825d07c604247c88029087a084c06b8145044e152417643e3a2920f8c69c42ed9b4637241208d5c830344b40358c5d191e05a60218c4e828b01fc897807f233a00a421e8213225a037406880bf005e061401b825d1f2203fc084869b011618142fc83110d960dd4130402f805210f4109912d0876107406e806b195e32ec65e8cc119720a34046802f0182152434285bb0eee17143878f93194d01fe0148feb017e01ac0b4807f196a42b46cd8091030a423c01c810918ce055c0a2808b052a160c6c783fb083a10d48968d95036a3dea0a2c07f0ce60a7469f407f82d202fc320863f00fe051486f829f19d63e8404a83f707f645f479e414580fe00a405f82ed028a02545c683fb197200e40c2414585da05a47cb807f00523fac05f806b030202447c8818519d603fc084829d068a1a742c18d2b193631bc0ef82ef02ae051435087570d8208742a68dba8d3b3e446a28c8f03660bc21a2cd370472376a1a1c64b0d390bc604880bf030a042407f8f9100523fac035808d0856160c68d8c5d191e055c17781410d421d5c34580c101d633320c0c029017e32e466291a903010bb60b48f9700fe00a405f806b06860f7c04a83f707f60ff401d803906f20e0c7c38cb7198a32ac8218047085e0efc37c86fb0e021ddc3bc87330dde195c361839b073242bc0148feb0a2a01ac7fd8cad03be41ec00e823904620bc4176845b0e790d0e03f80bf068613d41db81690bf2180c1a28f911ba10d160148cab22863e821a1c16900fe00a405f8345012a0fec01c8f8706850d160b483b71f2e01fc0148feb017e409c370834519d60a748ab808b0d66024405f818501fe3e440148213194a34dc177910b20b51b860b483b7204e00a41098f9700fe02fc03580ef1f7633ac14e915701161b840604fbb81de0edc8138029198a32ac65d8553005d33ae3208cea9f4300a48ae4c55991e3e7c6664345805232f203fc07f068a037406880291fd602fc7d08435197a36d40c28583006e09746a3434582d242a403fc41d01ba035c0688169005202fc03580ef00fe31541098fbb21be44d41a28f91030a00dc07f8109044e3f0c1ef8b8d20de3264636808b02ae03047c5868905d63fa27e1c3c7087d3eee014807f18aa084c0b48f971f75315606e80d100523fac05f91b1235210d462a85831b513eee077841d01ba034405f806b068a3e440c2803701fe042412e8dd507be2e348378d29193231b404582ef02ae400a6eac41d00523fac035869b0116030434487670d3e37542c18d2b1936349c6374dd580d632946408d271a6d1a6e20e80dd01a201ac03d869b1a36323c04682ef0182402483b434581de107406e80d100523fac0358cb9198a2e348448cbb21ba420412c808d1952307c12f80c1008a100481a80a080ff037406b80d102d200a47f580bf068a3e440c280370212097489a85af044e152403f84351a5e368e077841d01ba0344035802f0d3635ce64d8c6f1a93022c02181571ef501fe0b483450b5e035c06880bf030a00dc06e82270a92097489a80ef083a00a403582131fe2022c06086850d121ddc3b3866f0dfa0eec004891f00fd16be06e80d1017e061401b825d021203fc7c880291fd6345c21a85af1a5f06cc6528c9b10df160c64745afa26a03bc20e80291fd601ac2d78c6b0116) (ReplayFast.packedGroup 6 0xfec6ca8d311bae339c6e2806f089f03cc8768da087f7133c33d83f719aa366c27e858317650fde194864b162613f467643ef8652192c8eb8b16816f00a430085f917ea30046048c170652160c58c8f2f093615ac86a8c06805f0a8c03a807f0052190431f80b7038e32ec5f48cbd194e03ec079802f19b2037c24d808f109a142c660841707ca13f442840b7854602fc03a8029016e336424d83ef182203ec06f80210052304403a808287df190424d850b076e0a8c03a802907de3cbc5b684cf01f60ca46da8cdd103a037a1f7c6410936142c151807500520fbc1948c011b22335407d84fd10ca037a1f7c2a300ea00a440b8b1301be123c07d8c0f09f2303205bc0bf00fe3fec20e843d087600bc14581cf016e339c0798706839f36d40798cdc816f0ca480e86410a16133c05b8b130ef21bec46a81cf1052336a145cd9101e6335205bc6c90d52133c19480b71e7509260148bed01e6303205fc07500fe3fec0148bf71a8a346c03780bf1aa210ac124828b1a89092606082491a8d0d167d58c2c851735442158d1b00de1a243b386fd1fe2126c6a1837f18d60eea05fc075054602fc8f28cd8817f35146a3841f1a3601bc0148bf700fe3fec21e843b017e0304124c0e9185a051602a8fb0817f35146a1837f195a352c267841f00522fdc7fd86870ef21c141f583ff08023504616805b1f6101fe03f82930522349203fcdb71a7d00be21d901d087a107406582a31ff6030434286870d121a2c3bb87790ece1d5c38786a90d7e1b9c017807f028a0bac05f81c7196a32ec65e8ca71982098427e83e5089e171416c4181899e360a05fc41d0876407406086870ef21b2435486850eee1c3c21e80cb05460b6416985c504be02fc1948d9119aa3e4c6ca4145883a10ec80e80c10d121d9c35f8145195632e40ef83ef0439051620e843b203a030434487670d7e1a1c3bc86c90d5210ec80e843d01960a8c169825f017e0ca46928d8d1b32077c2a7821c817f093c05bc01703be05e469584cf1a6101fe21e80cb00ea00a403f82eb016e02fc5f440b7819601d401480b7180202fe041802302a502de06580750052054c011916301063cba03fc3650876407421e841d016e44346558cbd198201fc65c40b78876407421e841d1a4a36446ca8d8d00ff0a8c0ef8869043900be34587570e6210746a28cad1a8e352c66684cf09fa13ba014c0bf005e02dc03f82ab06be0d8c1b282eb060600a40a28d55049210d46754145805201fc0c0802e805300bc03f80bf05560d8c17c835f06ee0514017807f017e0aac1b1830305d60d7c1b290df19d600a4124843d041d051601783f700ff00bc05f807f012a05140c2803907f6037421a835f06c60d94175824880ff00bc05f81450122061401b900d028a3e44017807f0052083a126c7570d2d00a605b80291fd6343c2c1901080ff00bc05f807f055e0d7c1b1836505d6092421e91c28493024405f818501fe3f240c38f91016e09247cf81b519cd092664381ab193d074e21e8cd8816f00bc124912d03a602dc0c0c1810cb102de0178249225a074c05f82ab06c60c0c175835f06ca437c04a824d1f92061405b8ceb030e03fc21b8c55052a083a126c0bf005e44b41a281d38492025405f807f028a061401c83fb01ba107421b8f8303a50926896802f051602fc155836306060be41af90df09920ddc2d48091017e061407f8fc9030e00bc829836305d60d7c1b280291fd61904675891f18aa068414a824d0492083c46a88a1087a02b4166850b11a2237c84388d68b5300bc05f835f00523fac7d08cad051209341248caf0b5216fc6a782cd0f9116a62fc8603087a10ec25544c9805e0a2c05f82ab06c60be41af84c906ee02de04880bf030a03fc01b8fc9030e00bc155836306060bac1af836521be01dc0358ceb123e3154065841d01163f3c06080b7190d1326017828b07ef02fc1a2c2ab06c60be40148cb2851700bc30285f905160d147c8918506a3432484a836f06190d160758029194d0a2e01780bf0c0a17e41a2828706be0d8c1b282eb051602447c88fc9030a0c340c3803701fe0dbc12e901318a90a2e01780bf050e0d7c0148cab0516427c6574345868a00bc0148feb06a216b41074351868a1074017807f23850d160148feb00fe00bc0a281d3054e0abc1f0820f234a160c26441d3812202fc0c280ff006e3f240c38f91005e01ac1af836304ba0d94175891f18aa022c06086850d121ddc3b386b10d3e074c0a08c86828b051403fc02f005202fc30285f905420d7c1b1836f214e0c32017c029017e01ac03f802f196a355c85680911f2206148c28037007203fc08483451b1e0fec1fc80dd083a10dc21a83fd0ce609747ef8d9b1b2a022c0da866501810d16014802f215a32d404880bf030a0424633815701fe00ac01b807f230a3fac04685a91a4a437c69f83e30b06366c156816905da06d46ca82f1887a1e02176c06b016e03020b4c41d084e3e046c640b780d61a243b3869f22aa0502017c07f005201ac0178095171a05a486f83e303020bc405b80bd042610d46bb83f705da0de41fe8f91195e32e466283b9197a1be479a85ae85e32e3404a83df005202fc1788f951972061401c83fb086a0d0a178c095017e01ac1a282f1030a461401c80ff02120fec1fc841d086a0ff464a83510cca)))) (q (q (ReplayFast.packedGroup 6 0x476221fc63f0bae372c6268ddb08022e020bbc02f0c0a17e425483110d5605dc03e43ef905a063a0bbc3ef0c0217e431f807f0bae158c3508329087e18fc3208d37194a0bbc0bb44efa2ae0ca434f905d0c96259c2778cec8d3f133c6198ce7188e160c0c5896e895300bc0e086ab1f2e01f41db81a301b2033432c81510d3e0224254832907ee375c6738dc50856160c6d080f30ef21a1c41380c087ef133c32583f6828f08cc0a346a1818e034c0148fab17ed01fe320863f082e0674359832900fe1b041778d2d19961a8461546c1990e32743508c1c8d67351c6668d1b185a323c200818b05de25420bbc17700fd1aae01786ab00f912a6320850b1a8e33342548d4b09fa2b541a68b128d57036c06c91e48d47311c6738dc50d43062c20089628ce7190428580291e5e30446068bed0b5f13f4589407f95722ac41f28aac80fb022401780db203a3364813807f1b1e34946cd8d8d213a0dfc2a985af192e041403e85831a7e2de486e8cfd0096007432b87790df6405203ec5f91a4a036c66c8d9b1b1a154c0148c010c0215ac320807d166205b44d6882d033516be69280db19b2366c6c685530bf218042b58641027a451466a84cf00fa160c69f8b792102062c0ce899880ff17e401780db19b218042b580d9019a181403f8d2b1b7a411c35080db19b236f405fc1c122a501fe01780db19b217e4300856b203a022406c80cd0c82181403f83110d4602fc12390dd2102096412e819d04be076c33986ab1a52323466591d919e20dfc082818b0096039400e85af01391aae1778c8b0466328a339c673231a4154339cab715ae05b44ad40bf8bf218042b580bf0ce634a468d8d350652160c8c146a38bf218042b586411a6e32946d982ef1bb6153c55b8ad721f605b4840819d12b51a861888c9b05de2adc5728329068e16746a28ac9222a2b9a339c2ef0ce60ca464740bf817e1996194904c87df00a45fb83290cc901fe01780db19b2036406681c10cb20fbc34f8ff0805f00bc01486a117d100be01780290d423002017c08900fe00bc049829d04b2097c84090dd035e1a8435146978d2e169c57446a380520d0c60446a1805e024c14e869f8cf609721a1c029182e10ac5fa806f06851a5e56b8ae507ca2b3a33dc0fb089d19660148c170b53192c608407f805e024c14e825d005216a4065807f089e2fa203fc02f0b5210ec0658093053a0974014807f089e30022d4c093053a097401691e30b7d01fe044807f005e024c14e825904be420486e901d234616a466c80cb01260a74227825c8b5f44ac33e45a980520d0c604444f805a0fee0128082868700a45fa8c0d17e22f7c14b804b080203a405bd0ef014100be30085f9005e01fc26481af035a47146c78d251a7e366c64b849b0b0615ac6c6807d0aa605bc598407f816e32d40d9821300fe320a05bc1af035a471464b807f8936074a017cffb0c8200bc05b84c90cb2113c03f8d8f1b36160c1fd8c2701330edc5b685ae80ff18142fc831100fe0ca404c8d2b193636f403781df020a0bbc55c85a7043a1b0c39986a30291026619486050bf20c4403f866501f602641fd834316321a6c2c182ef1a6d0d0e194866501f602641a185a887f710e41fd45a9899e31ec1778d3081330ca4402880915622ae41f3869b0b060fa40828d3703be30e40a486a10d3e1d5c3b3865f0d9a1aac00e824f02e600fc04c825f030e02bc626444f8cb202dc26485f9005218042b5844f1802363c6928d8d1b3601cc07d85530b0616a403e444f8bf202dc300856b0cb21324302802f06220ca42278d2b193636f482382ef156d113e32c80b7099218142fc802f062201fc7fd844e8ce70bbc64c8ca50d364352227c329204e4074339867b1a6e34b42278cca8cf740740ef82ef1932321c64e8ca50d36154c079911e8ce717e4300856b15722adc2c18d3723aa36ca332c02917ea2f9c84b8c168cb302dc26486050bf200bc1888d3f1a36323c6a882ef017e46a48ac434389123cc20bbc3cf082102fe30085f91a8615ac6358323156d02de151802f016e10ec8f240b78bf2180c0e984aa805f02fc01784c902ee02dc24d83b700fe0d0c6c78b6d1b36160c2d7cd9519aa19042858d9109fa2eca1a1c49b076e13247fd85af06860ca424d83b7027a10ac2c188271632133c6d08ce70ef21a1c06080f3207d16be24d83b718660fda277c18b18990fde6eb864107ed02de2fc86010ad602dc07d807509de363c6928d8d1b36219c2a985830b532cc40b689ad2056020a277c6410b5236f432584ef1b7116a632083ef09df13d4246850e87df0ca41f785830c9645ca1f7c5f90c0215ac6d98dd7099e0fba1fbc50b07ee372a264d15b038d10fe2c1918882ef02fc017841d00fe3fec1fd849b203a05dc6c78d2b1b52073c6de83290aa6030434386890ef21d9c8a890b082ef00bc7fd80bf016e0fec24d901d09ca107403f81771a4a3634145919482ef407420e80cb027a0ca4264843f1632160c67680f301821a1c3bc86a90d9245ac0bb44c99ac240fa21fc3290bf218042b5901d083a10fc2c18da116621de434380c101e6332c2a98cda887f107406580751a6e33b40ef80f301821a1c3bc86a90d92093c12a825f07ca3e6c0b98005020640dc6408c4d00ba3ec21fdc43f076e0fec8e98d8e87f71904285841d00fe) (q (ReplayFast.packedGroup 6 0x84204dc6010be218fc2a080c10d161d5c37386890ece1bf434387790d921aa434287770e1e190428590df0136093c14f90df00ee352c1948d6722c215242af83bb1b59093e26780b504230ca40ee824f03fa2c5205acf931999026e6798d1319920ca426785ae80ff01f407d829f21be01dc31f82d71f560a0a017c02917ee0ca4339402d805a32ac0178caf046e330a016c02d005e363c1ba8cd500fe366c6ab86010bf218fc2ec85631b3217241b68b6a80ff35b403f843d06ea18fc04d80d92091026e32086050bf213d428784c3091a0c4418e407f99aa355c6ca84cf06ea19046c8850b09fa0db45a7402d805a00bc8ce81af011218142fc837500fe033406c809b1a56356c6de8cdd00de0dac07880b51b7207041888c9b21420bbc55583290b5a16746a28cf90cc5026e03f80d9019a00bc1ba802d042207041f08259013609cc1b48ccb20d6333a1b4c25f0c0a17e41888261233a06bc044836906d603c485083e7087e1a7c646806d0cc91a7e850806f0ccb1674331443f887e34da1b4c6050bf20c4468f8fe706d21a7a1f0c6050bf20c441ba919d07c21a846658ccd19da321c17786648d4309840d7808906d603c485083e70d3601b4060868b0eae1b9c35085831a360bbc34f46a1835e34dc6a882ef22190f861f090e11fb50846017802d04223252254caef15ee133c0ebc5831bad01fe0178375005a46740d780890c8201fc6958d5b1b7a3374037836b03ae02d46dc86a11ab6337407880890c8230fc0ce809b031603744bf84f50b5a13dc45341d79ab633741b58dbd06ea18fc6a2832915ee05ae2ce85db15f101fe0178375005a01fc0b5821103ae12a4014814717d91a7e1918aaa89534674320836b0d3e1a5c69b86010bf218fc21c85db1a5a15ac254469f86d606bc04486410d3e1a8634b806f0126037412c825f04e61b541178d0a8d3f190434b809301ba0964139843f845e34620ebc4e5233a06bc0448641033a026c06e84f509ee075c6658ced2106308c03780e7018230e43448c870ece126c37e901919b5075e0d7808906d603c421f8c2b03161ed40eb443f835e022403781d7031631342158c39018230743448fb70ece0dfc2a990b0842300bc0168211028e1962108c3750c8206741088ced0c96339a158ca0f031d08461b582110c96311c0c5832312c108466eb8c4d099e062c4bb416ba33a347c667816b1ad2192c6b1821100de06bc0448c2f01ca030434487670dfa30e4648849b2035026e049863f1fba096203fc02f06ea00b48ce81af011218042fc863f0562026c35086bd00e601fc04780f701be10e42ed901d0ad61a7c19486e1087e1a1c3bc86c90d86077c6d08d368d8709542c18ced06d62be42e68dda8d3f35446668d4706d612a62e58b6a80ff00bc01683750136190431f8281033a1b0c34f802f005a0dd404d8641033a1b0c35086050bf201fc0ef806f065246740d7808908721b2c3bc868709521b866b08daa8d970ca404486c91b42093c1328c4c8d8718fc1408ccd185a0dac0c5892b065e258235ec029182e2fdc5f68583065246da04dd19d0c0a17e41f08d1f1a7243846b4882715ee192c1a58da12136358c3bc83110d7a126c83d8d58805b026c154809304ba0794017802d1a56356c1178d06805b00bc04d82a9005a036c8d9402d8c7e024c154825904ba0794142802d004a00a4361843d01be03dc3608bfa8d870dd43598fb10d8300a48398bf48d6719046678d63099e142c6ae84fd169e0d1c589409b8136036c06c85bf005e417a34fcccb21ca30aa04dc02f013635141948d5b0c820dd466e836b0d3e1aae57786411b72139c578850989821422108c029028e2fea0ebc1d712fe25dc35b83e704211a8e34580c08d4300bc1ba859f028e190431f8281033a1a8419486a30d56133c67390e5188d1aae57789e306d6099461146a3999e30bc6b1818b099e259a350cd39185a33346a5818b06d6133c4bb459f80522fdc5fd8bed1e5e0ca42cf409b8136346c194802f1a3e19041ba8ccb06d62bbc267869f1a6110fe20f9058828f01540398fb0813700bc0a3919d0c820dd404d843f0d3f10f434bd1ab09e910fe03781af011205dc19481df0c721a1c3bc86c9049e097c21f4639895235746708dc501e24422254c41f018203d40798cce887f015407b808f0c8217e431f8603016610441e98343879e12820bbc6410a1634e46668d4b1a8e0dac26784fd169d026e01783750c8218142fc863f082e067404d843d00ff13d4287848d062201fa04dc63f05021904285817706521a8c267896715fe2c4c57789e30136073461141778c82142c69c8c2d199a352c6a3840106d613f459f4147a33a06bc044802917ea30345fb8bfb00de03d420f80c10d161d5c3738329035e00a43208bed0ce60dac21e84f5221a143c177848d17cd00be0178cc3195600a45f4823300fa32a205fcd911b1e190431f8c35082e0674200818b131500be0178d991a4a00a4600823319fa01f602c8f54805f18142fc86ab00fa34ac017831119360bbc05f81471b7502fe6de86010bf20ca455c85a70ac62ada017c6ab00fa36f405f802e80fb00bc06c80cd02ee096412f86412102067486e82470c0a17e425483110d5601f404481a30be2180431f8343082e175c2b1854107a218e421f8697069a1b041778d2d235e) (ReplayFast.packedGroup 6 0x2fc0278b5506562c6205fc02d22060a841b7835f0386320c63d8c870c8242040ce8c1d031625dc1958966809f0234647869b0522170c64e854901e63e9410e402d805a013c05f8132809f00b401481cf005a00a40bb804f02d2437c1f18375005a02fc0468f9100522fec7fc8be717da01b40d9836b03ae2f8c080815503b606f460884291f89076e0148f9117ce01b47e08fc883af00a45fb8bfb0c7e42345ef828104ca0c844ee41cf817e30020bbc0bf181105a60168f910c0a17e4188804f06ea0c5205fc0bf02ee01cc32080831f62031c0b440bf821220b47c3407f820205540a0404f80fe00b40278029180205dc03b8f52809f01fc03b802d009e03ec05f418583ae352a04cc0390769013e03f802d0052302404c8c170052437c5fb842b05263e445f3806d17da06a4046824901821a1c3bc865700523e445f3806d011a02443258c11037a46a40c28787180e03fc0848bf106fe2f8c0ee804f003902660148bed0352023414f90df00ee024410880990a92170c11380db006e0612099c02917fd01fe016807f005204cc600417780ae02443208c7682d71044059416983423f2203fc02d1f2218142fc8311026601fa09fc1ff1e4904ce07d8073017f024432080831f56008c02b8a3a816f01b40378c8c80ff059c09f8f91012200a45fa8c0917da2f9c14b81a905de00bc60b858317ee0a7412e80371f0e06f42d4402f811a01bc01482a3181a092420f80c10d121d9c35f802f043a076c0ef825d17ed00be15180290a92170c21d8c150a9e301a016c02f197600b486f84c9042232e41bf8427055a32d465682931ff632f46538071035203cc06086850d121ddc3b3870f0dfa0eec2a485bb0b86171421e8f93198100be03f8d8f005a437c69f802f016e366c2c18cd50052300403b8145017d02de66a90df1a7e19046c88781087a142c6ca84cf09fa0c94589407f805e0dd401690df0c7e01fc6ad8cdd1a8a0dac1948af70d560bc40b58dbc8137078c105407f805a00bc1ba807f21be026c0b48329016e04cc03b80830c82031c065869682d318fc2ed8d391aa233346a3836b0b960c8c57c413382ee0fdc1948d6319ce0dac25440b78c8218fc02b80552056016c0c7841912ce25bc1f28962813700b410882ad005e0dd40d790df07c63fec31f8781087a05dc12786b30c721a1c34487790ece1aa436486fd1ace04cc86f8211049e06bc2a4834f077636b46d58cdb1b62133c07a85cd222101fe86f802917f6167c17886bc805f026c016802f005201fc600409b813600a4604802d005e01fa04dc02d21be3fec017807f013502d61e484a680ff18fc2eb807e813706bc86f8fdf0052305c5fb842b0b060ca44138da10ef21a1c12480c0805f00bc016829f005210f410885bf0b8617142a4809b1802363c66a81691b220a2c6c6807106fe0eec37c87770e1e114422684ff07fe364c1e98d8a813700b414f802f087a170c2a4821121be3fec0d7809b1a8a36d40e78da9052601c42108d88813706bc016829f005e10f42e185490b7e171410890df1ff6026407d834f016a0b4c12f809b05260ca413080b704a6338466d80e906fe308c1dd903d0df633243bc81dd0d924332129c29304be08441a7829f0b86152407980e5224a0d141bf81dd219a1b4438183ba816f0ca4149825f069e06bc2e280c10d0a1a1c3bb87790e1e1aa43648253219a005c00381dd02f20f9405b844d068b342c13a8c4284c3084421e806d00e21e2464c81c11e79026e1a790df00ee333404d8d46816b00b4108834f21be3fec14f802f087a16fc2e18549035e02642e280770be2180431f8365059a01f42a080b506520d14130836906db0db467080e918450db607980e518850da607d8faa869f109c8d0434580e2207c3e381fd1a09098614980fb035e01dc060868b0eae1b9c88682eb07f63e2a05ac0fb0422437c03b8ccd1a8e468c04dcd4301e601c41bf83bb0df21ddc387844d08020d1204cc02917ee09246068c070526107c038837f204100be01690df1ff601dc01491c5005e30046c78d3f19aa365407d8429099e026c6cd8fdf0b0621ac04c8d8d07e21c143bc8687018203947d58c34813736542148029180203ec66a90df00ee08446c8828b1b1a0d3c038837f01821a1c3bc870507d60ffc6c5805b010500be01690df005e35141948029181203ec6dc8cdd00ee19042858db509fa020c02b80552056063c4b4402f805a00bc32c80fb053e437c03b86410c0217e404d819d09de0edc2b083fb044d026e07d8ff6805f4714016829f21be3fec01780fb0422093c1b683e101360b4c16c825f0b8a09846bd80b501e6334a05ac0c10d0e1de436486a90d0a1ddc3878d83099e0f9c05a4261853e03ec16c85c505a6097c86f83e1049e47141b480c10d0a1a1c3bb87790e1e1aa436482611b8a351c26783e78652433400b817884c3471486f82611a960ca48668253002e11341f2817884c317e430184cf04c20bf4255409ba1be0f841b68211049e0da404d43e18526453c6a58d47099e0d3a1b6c29f083a109c87e436981f601dc1b48ce101ca3eac621436981f601dc07980e920d1093e320850b00e2350c6d68dab19b60ca427e8818842310ec7c0409b80fa03ec8e290df1ff617c4300863f01821a1c3bc86c900fe17141668541013637146a38d0b099e))) (q (ReplayFast.packedGroup 6 0x1c362cb84188e1706e40a9470783660bbc0a0470581d2013420280a08e0314b430646fd8c26192237cc08f033d1bde27086488de3136c2084129867204a2376c4230a8d1bae03a81bf01bd1ba6020840511ce1b9e868809e8dc7018c5c246e18382054a36ec40508991b560118f408d9b0a8c169427784ee1922365c59105051af60e186bc8d9312f422e8f7e8d8713fc22546bf86f60ee200dc01b077d1af61578f428d6f167c82286b68d77101404f46b782520ce404e46b389fe0752355c4fb03aa314483146a98a8e3f42353c46d02551a8626f86488d3f01647a0469b86f60efa34bc5131e491a5621d80de870f0e9c2c98f5d06d90e161c383850c19103e02f827b081e02ca347c0571e811a2e09b84e103390c3e0ad83f4860f0c1c2ff830e8d131b3488b835485db01dc176400f811a003a343c08b21991a16077844a8ce7108c7c9466589ca3eb232fc4292029196e04390d28cb3018c7a7407f834e01fa32bc1a72241194e21090328c77021c8bd402980523cba0b9c08902e5028604380a084a3022c1284175811205d20bcc08902f10276043809c87db02341f643b980e20ee21dfc071077d0ef603883bc843b01bc10e414980da05220a0c06d02810fae04683ea813f021c04f40a3810e028a12ac08b04a918e603a8a0e8be31dbc3a645ed8ede1d022d7c77b0e190fe63b383f88b5b1d9c39245a98ece1aea2cfc7670d29151e3bb912887ef1ddc1fb45458dda1b722a1c73b0e71150639d872e8a7f1cec38f44ef8ec21d52264c7610e9d130e3b0874287f71dfc1fd44a98efe1d22242c6eb0eb1120e375872689031bac38b447f8dd61bda23ec7570d6d10fe3bc86f087f71d8c2f6433f8dc60cfa00ec65f00390fe632d801c87ef194c00e43f5820a01b47f143f180ee3e2a1f7c0931eb50f9e0318f508167023c05943e38c221502112c07704490f8604a83f4877702541fc422d80ee08b2114c0770451089e03b8226845701dc115425d8126097212bc09304ad0966049825884b7024c12d43b78c2611fa0a9c07502a502c604780b0815f023c057436d8c2214fa1b4c6110a8d0d76308854286a318442a2434f8c2612121a2c61309010c96309847c85e3184c24142b18c1e18ea0bfc09102fd05f6048817c830702440c1402f87be00ba145c093215d084e0d7821284c300a43df42538c463d82127c0771e2d08460148c16841f00a460841db805230320ebc0291811074e0148c06839f00a460241c780522fea0c7c02917ed06160148bf0830300a45f6417780522f9a0b6c02917d105ae0148c0082d300a460a414582ca0752060c0751f3902fe02a80751f61020e02e8130809f1ccc374402f805a18142fc802f1f220d42017c02d05421904017836306b6036c02790811f46067416685bf041e0d7404180bf038d020e016802f05420d8c06d835b009e3e8c16685bf06ba083c0bb802d054200bc1b181c31232020a027c02f01820514027802d12320a841b18ad90266070c0b4820f06ba2edc10c91711a59013e06081c7005a0a84017804e828b03040e3802d054200bc1b181c3123219040ce814502d60fbc4cd416b805a0d8c0e18180828b00a479781ce818300b40178919026603040a2816980aa00b4150836301b603341ad8f8f0c8218fc66c85bf079e0b340b54145a336083a060c02d005e2464659802f0c8200b40ce80c112320a841b1813301b60d6c69e85831f7a16fc16683ef12ce092c49840c1805a0a84027c363038624640c0402f805a00bc3e9816901f6013c04983fb215d020e0c08cb2809f05a4016802f0fa6020c02780c0817f02fc8c4816d1fa626c2060c641033a03ec507818f1f9502fe80585a1176d020e01687d30289013e01685f90c0a00bc18686410c0218fc0ce804f0936074c2b5820f0992160c68d8ccd185a350c0c5855313320f9420b8988809f1904016819d02d203ec01787d30c7e013c6538cc1183e105c65e850b09fa10041588984809f1904016819d02d203ec15085f90c0a00bc18681bf06be1f4c041804f017e339a027c641033a03ec02780bf899e0ac43dd404f81a2352c0c2804f188d020e0168a0d02d203ec2fc8605005e0c340df87d30542023406f841d0106332c6738ccd184601bc14884cf0b063ef421d836d19c2336c060840106fe1a3c1f586eb0e15020e01681690bf21814017830d037e1f4c04180be82ef167480540bf805a00bc3e9816901f619040ce863f1a7a283c0c78967049602fc4984083854203ec06f841d011a133c1f28d311a96311c037829101ca40dc01f808282d300bc099404f8b7e062c16687c30f5d00be175802d054202341b7910306be355406680d3018e070c0278177005a0a841b7835f018e034c0178fab005a0a841b7835f018e05a4169402f85d600bc01682a106de0d7c0e1802917ea3cbc0e78029207a2fc41198c14839f00a45f681c70c8206745ef818b133500be027802d05420dbc1af81c3018e034c06691031aaa02340178177a1ba42047d190af04be0094041802917d22fb47978bf117be0414025818b01ca02740ba86790eee1a9a017c02d05420dbc1af80c722063554066802f05a6034c7d581698c7e02fe03e8282805f00a45fa8bf70522160c0178c16809f00b4150836f06be070c06d91031aaa02dc6468c83190e446464f8c7b0852) (q (ReplayFast.packedGroup 6 0x2340458786909b15c40fe884c9a530a7c1154d27806e008c1054d2583c608a268fc5471a3700541dc4d198e9e18d268bc6090acd344e2e98d0f959e18da685c0591f31341e21e81c309e931360ef8c4c9a0b0cb419588b299fb018c09c4cf99dee3c042c18ec899eb18ac291856099e703ec16c4cf18c5a126c1864ced89fe114238fc0f70e3d33ae02b8f3e99cf24b449a8393125d3386295803c99bb2a741968b2e8faf185c3eb864c87d70df41ff83ea87df07ac1f74cdb821e3e9a66cccd9124a07fc49a4cd983f607f44a34cbd85a6164416c45bb89ba32f22dcc5b901ba16ea66ac29f044d334e14680f50b9a43a2619c6190a2630cc3194cb3996618ca667c4df05e12d562fa85ef095519b6336864c8d9f430c3678b54999b0644072809e9997137c22e82f099932b3c2e74cc38c5212aa660c26d014132fe3be86de997b16443244cb782ba069c0ec402f805e075a419c32d106532d61a3881a99670fec3b44caf8dfe407c7a590230022418a654c52307c5320e30385fb094d15a66418dfe8acb15a42fd856498db18a46364ca78c2e19323e3c5970f8d32960d68fc6898b131464c4ca387fa0ed264fc58d06d9327602388e7073610fc3384c9b859a0dda646c07500e63232313c679013d0c4e0aa8dee8563189c18982b0993301e403983da992f048c23a472786f61c9a64ac07900ea11742534c919c1605746f24c8d991a32446ef807500e605546f24c9180ea32340398dea991b32340ad81611c91323672781571cd9322e10e87cf0291321e03a80731bce37b40aa8de08f57169c3d54c83845e38123ccc78f065a1e62408c32d1021320619687ee98f70ccc3c74c7780f201d40398e751c12056c7414c73846a08c474c4c6f8b2a0da2636c07900ee31ae29185668d43163c3504c679e8200941124c618cea1bfc8ba83b898bb04dc09884e10649050e15581428d5f032c06485c28d0f1024340c38307c102760f68224800f0ca4132800702e6001400b8680800f1abc35686cf0cfe1a1c003809c82f3133c0bc468185121a0262ac1ad020a0522628c38f0c19313e0128130989b0a4410e4c4780ca0ed423c83da9887065c09d4c398366052261ac333149d263e61a8c39112a048c4c74c39823e049c47c4c35917a251c0908a7698671dac39f8532985f1174316860c985717a41744c278a2a14ca3a8c4dd0a1517962bc85e5098614d42f085e90c663dd417445e58db21dc417485e50c65150627385410bce178c3a885848a83139c2a084d09847185c3184c1f8bce11ac29b4c1d8a460db260bc59d1033145440c858489a3139c2684c158b36146c2c24c118b2e02b41404c0f873e0eb401e409980460262606c2b30ba12fde7538eb50b063afa3efc2191d791f265fb87df0f9130267648e4304ca3b4a603c1fd0a713016262863c97ef0cbc5fb4c018a7e11ba5ffc08f006200840488137033d2fee271841697ef0cb43e24bf5898e0c925f3c08f01260b345f347b9811e02443dc47df86721f7a05ac62901692fc61a68f1e97db0254047841697bf07f45c0c5150a691fa62bf86328f7313740ce47b18d162e023d0c57b0a691e4e2588f668f171e2c3d88793024e1e823d8c121023e1fa23c5c78b0f62048c3dc4b8197022f7c3d94b8186622e02345c08f00620084048868b03312fa6399828297cf16441404be3804200cc10547758c6a19ae335877497bf0cb43d84bb789ce134a31dc04111ce434431d4b8186761f7a5bcc2a503d6089a5b6c29f169d2dae03080b283e307c40f9860c96ab022c144868c969f078c1134b3f8aa60ef258bc08d0852151a58ac2411d792c4e07c827101652bfe30e864e95ef390c0248e648efb1df43b44ae98a2a3c92572c5790a722b6e7918632947701d451d4ad988020ffc7124ad78e9e161a56ac5d1159f199c3b847258e4a0ee2558ce2d02be384a51dc07909451b460208401013d1a061328680890b12143684a0f80c604da340c09d0d02430a506c0ef083e25ba353c0510d4d266604982a701bd2626155822492ef04040828e1492df01b47e2491f80ce00f248cc529114f18ac3064785885e152c1df472d853e0b5a2a0c5410f0a1cb4277859d0b0a178432642db81f202ca16ac2db01920b52437c4e3015a0682435c86b0afe15ec54e486b955215f454d486981620a02433c2a106c52196523833913c9214610c8eae909b144c29a482989b20c9209dc10902f904d609d80230269209e2ce864e904b17e4324481d8c0e0db240cc5330bdb17b43a948178b1a177a404c4e70a051fde38d873f0a66179c23747d38c2219223e3c0ad08351f0e31684aa8f7f18b418547bb87521ed622e83448f5f11741db47898fee0cb441247878b3a16223bfc4e709a91dee09782f08ef3149c292803c8eef12bc237839108351dbe16391e08ecf131c2834763859a0dd23b0c2cd0bb51d66154825783ca095a3abc08d010e101a3aac08d01161d223a7c76d0ea5101e22184068e9b1cac3b686348e9314542c5474388ae135a3a0c08d0856151a39ec023040d003e0d28105099e003a39dc061016119e682286fa8cbf01b432f8f4d029101fe024806d01ca1ce403f87090cf11ce60c8809c8e6718441054731851a0dac346804f06a91cbe26e81a08e4f011c1df872599ea239a38fc05501611c5e0dc810f02f9) (ReplayFast.packedGroup 6 0x296a602c3351ed10c5618a8c04a0fb1294253843909e941ee0cd819d20ef017409b4f1d9e3a18d27bfc6191efe3052689c57f057e344a1e1c3c30ac141d61ef8410a0e715cc2d0902aa0e310d461d506f88c61832835c59d201d41a61ef839108211cae34986fa8e3b1cac38e90c4a0c30eb41ae505f83ea0e441b4505d886a0f8282cc523207d415e0b3819a8f27048c3c950358c5240d282acf2f209b0ab41125049896222b2823c3c907b50fde1fb86ef0735410e291835ca07f0f2479750398b1a32a281bc58d06d140d61e485668cd3186c33490c49eb33d6431a4f2188ae3c82819c443205f16742e748a78c22148c4534fe587ca1d325dbc457176d2b5e56b86329fc73f947f1502d971a128230fc61f0c9d0ec6271859301520ec2815c2bd201d409e2ce8f1e9e270b7430d82f29d1f3c3474784fd1e2540962738a86a043272419a8a60a03b0a7407c82d6a03715fc2bb8aa08df316743eb409181221be2506c08d1419406606e80cb05ad40562ce8ca69a6311742708d308a830f942a04cc99992308a809c45d1a61404622a8324a01f2b5436f500d8b4215cc2e74ed78b263b5a26bc16709ad402e1c183baa01318d43b9854309ce1402802c05d015d400614f85d89fc73f8c5314fff8c5614ac3064ffd89be02a41d7841a9ff7191c2eb4ff79e4618c2697cd2f1f793fd62c68c1c9f8b18a430645f18ea617c42ab4fb18b1a175a3b0c5910ec13d462c885d6997b175c65e85dc98033d442504adb95b6309a3a2cc010e8924ae4958fb11f8924ae199833b125524d619d89349fe30ce450d4fe586663f927f5c51503fe14d27f4c3930fed282e19c8a0a9fcf07f47924fe5867227e27f1c33513953f7e2f785f30ac125064de833d1281319e07d8c66925b0cec4964fdd867a24e27edc33d128d12a625487689faf144c30c90909fab439c2ef4fd3a1fe177a7e8c6251ec13f3e19989469f970ce44fa4fc78c520f24250492b867224aa7e2c925066a24f27e0c4cb1ec13efe7dd894098a30e346284fbd8a36169c2c24fb1866e3ec27ddc339125d24d619c89349f6f10dc06f4fb1867a26e27d6c2b304fd3eae2cc85d69f4b303c1b64fa18b3217627cfc3d500b60f6a7cec45719653e6e01c8d768ef7137c1d7877a95f30cb457c4f99806e00e412e80dd1aed3cc606c80db1e611dde25787770c6d3e5e1958a4a9f2b291c1958a589f270cb45884f8f865a2bc27c5c32d15f53e0e1998aef865a2bba7c0ca0f1f0e067a7bfc7530eda1fa27bdc12312453dd60918f6d85ba0ba27adc3a70f8d3d4e30b8f4e9ea3181c2b04f4f82461ca27a1c31f19ed3cfe30f834b0c9d3cee01c8027026d1dde271876b0e361dda659c51b0c3232ca79ac53f0e8907ce0f981e507c53cc612e803b1aed346630c8d1918291d3630b84af0e9a1342696c5731bde1e0e69687829e5f18a42b04f178c0e17ec2504ed7874e3072741c5eb08e1379e6f38daa9ceb0cec4ca4e49886e16fa705c76b0c6538163b586369b1f148c6c74dff9f521d742e74def8c3a16843264ded845e155a6f2cde51759363e311856092ff25fc6c74de786760ccc4c04de58b422e9a6f0c59d0b4e2ea26efc59d1ac1376e21b85d689a3115c2684dd788ca18326eac465029e1f0a6e9c7f70ed537462738cbe9b97019c105497b867625ea6e4c0f522bd371628a813f8afa04fa6e0c1210e5136f6013820a9b770b342ef45db886e176a6dcc66908e936de25784748bcb07fc2f24db585960a126d9cdb3065a0ccc5764db394860cac52a4db19dae18da3bec77d0c6935766ae8ccc8fb316743ec4dad80ce106a6d5c94d066e29826d4c3a707b12bfe2d08afe87630ec420d49799b520cec19989789b53251419b8a589b47048c09388929b43153c3eb4d9b8676264a6ccc5ed0a69365630b8f249b271dac3184cc592c233123a7c74f0f0d364652d8337128d25d66c8833b066625d26c8c941066e29526c7c94b066e297a6c6c1d11111362e18d83729b07293c198894c9af7042409c488d865a22326b9cce91ba613f46e34d6d8b4e2c826b3cd671ad30cec19689689acf291c6b1c331128935566b18965865a0cec4b24ce59aaa13e427f8ce49ac725041988a429ac3169c5504d5d86763efa4b0c33306760cb44b0497f86660cec4bf4d5b855216fa6acca490662251a662ccc51aaf0cdc195893a9aab338c27e8dcc9aa30c5c6be4ccd949a0cc44a54cc5927a0cc451f4cc1895e12c44624007851a001a355c1ab0d5532ee0778cec986715bc6194be98c862fa2630c0ef18c11f7e2bb87de828b03ac0a2465f836a197a025c04b1981319e14f8c668a8316742a04179836205e2617c613185d2cfe2178b3e8d7703a435d473980921ce2374c0e90dd119ce07986728ccb04f4332465b8082196a5fac4d917e90fae20f83ea997306f40be4cad809233323e3c4e30f8d050e0df81428e5b03ec3964cab86963db2385c10f0e1515ae044808d19762e3465c808b195a437c6558fd7198a18042fc856a9a9f060c01c8fc901b635dc0dd802c82ff06f40bf4d498a36162a6a3c43d0552037a2b5c5530ad61e226a1c4430a013506044808d0efe21b23e0c33b0f8134fe3ea8595110134f628a87a09a73131c2874d3783c608923d0c1ff0f4134d627285069a6312f41924d2f8ea634b63b686de9a57)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161c2aa807106424032193c32703c21a2486144ef8a2a130c27787a50a69203e2ce911906ea0acc80748019bfe16123facf4720591f7603391128fb7154c2a68ef08f571cfc38d853905ce11ca00ec37d00a600723d4c1b5221d1e7621686be8f2b108435f478f884e1c661bf83b8828b13ec0d58144829306d40a4461586f6155e23683988aa30ea42ca8c1c898b19d4473448b80ea321c2458e5102b6392a245c15702c239ba06ac4c500d2035424584b50e321e7403480d5091612d463d448b81ae034c27a855081ab1c6406a848b098a0ccc40045518c2a18b43148a3b110612f42a8448b898a212a06ac7190056007c317848b09ca03543ce862d147612f418c813719190356199862f0e3218b43ed806901aa034c1a583610f1e0c640e88e808437086c2ab448b8c5a01a438c87950c5e01dc015801f063231dc64681370c52122c0e88845097a1f7475c448b9d12122c74347958e321e743be834b0f2a18ac3d487ab0cd90bce1a0877c85bf0b7c17947dd8aa636823d6c3a9193d1c6638c80d701a612f43d6471981ae034c38c87ad89ea28ea38cc6290c5a189430a848b0fba220c2a8c801101e0b74034885f00f201dc015801f0f5a04dc438812309ce1e4c22b8e591cce154438c47dd8c5218b431280d501a601dc40d87db0fea0d8c3ee834d0636214240dc615095a01a431a86250c5a362c1968812901b12f464a47ef8cce3032189c15706251f4630485fb06191dd616e877505e901a6034887a8f4b420c0fa824704fd01a640688750c324344705873f101a21d48688069103621cc42687d10f4a13943c18cbf0b321d8465a883c8f4b203443a8619147612f442a87a510c63d3c3f7481b901a3ea403c80731b52213c43a88770a36169c2c283e510c52036406857d18da21ca406c07900ee15942cc8f1f06822bfc4068bf110352bfe03c807700ea18ac8958609062101a603480d701aa16fa43ec2b306e101a6034887b898a21f2034c87b228a21d430c87e90ed23c643b8866709921dac7d4857f1bde168457f81b7205632040348877201b168430c8c150a36161c806900f0852155c0ef9146a05715fc815514781ea1b3a8a2c07700f21592847c58d20070ea460e4d57855207c412e472582aa1c92386c0ad0e1932be26f908e81cf0ccc6ab404b81ce012a39cc0e50e71080e2ca820298c301b4801473183521cc2007c429001d10560368cae8827105432384128e4b069c887465782b631847a5865700320014392514380b23dba8a0c2cb058a037a482c905157144fe39f8538a27b407c1df4fd39fa6175a6dac0a51b6944ee06c80db0b7d44de0478095083144d60a7830ca1e343bc87845fd8bfa17fc08a513381ee02ca898c52507460db2003c0e7000d44be30485fb061544b62ae860c918f0d1c463512b8c56159a101c52704060f8a0f9c1f304b944a62db825ca24f06840ce8109141d449606d8c3b0059448e293911e94630ccc518506f8c5a41ba38ec71d09a12dc625a8b70a2430cac4db4dd78c52375a88fc58d07c51abe35785dca2270254889511d8186033c16950bba176067288ac0dd222944661a08f1e9f7303647dc511581960b4a35dc04d0d753e067988f991f01096e0f2825a8e7b00dc39e5113870600f2876c3bb0a4a0e0c1a84b1d867243b2545ca8b065a2c72888d0630022151a887c10120c544361668284a21712bc4694c9b8636326a153c2a704b944262c182509f5f00ec01b8f871f5e036c882cd77005943fe3018648a1fb0aac11350fb855e170a701c333148d05ee0bd819a8bb7176c61d4acd8c5643bc3064abd957a2b32639ce031bea31cc7494aed94aa0cb457650f38192031c1af50f18c5a375a877c2e121dd124624884870c1943b619689e49c0743b470150ef85c600f27c7c2ad044d3c7630b8f1c8cdb185c3364afb9f1e2962566cafb069a2b32565cacb0b4e2b226b6cd6d164543b611d822f1bf943a67068ed3046a3af2873c62d08ca0b8c30650e589c2117c01e812d076d3e4e7c98a7e97f702b45fd50e3895e2aba701ceab18e6380a870c065026d3e2e7c58333065629427c5cf8b14c52af61a58347157943560a887c28217042c086860ca193432475582391c051c36271870ca1a70c7c18450d18aee21d2867c0a5033943361968b3aa19308dc1208dfc8aa315441fd47838f06329a858c4dd0c911b8625386e1094142be1ed8f9f1e8142b626e850e8b17091c1ef858aa1530c7c18650a78a2a1612852c2a106c1408681089f6a147167456a8c22a1430e446195099a1322d2a84fc4dd235542760fe89bca13713943a85099866629ea84bd0450145425627083b6a1270a6c08190f0a12318a43068ce18a523382847c58f074a1042846d0170ac140461c890109fcf15e43c190149b17139c6c542678b3a099a7bbc5151fcd362e3b48f191eee0d046c5477d8c2e1df2845c4bd0f5d3f9e2be8fe6a1130f241ea50878b1e106a3aec333146d09ae855844a84cf15e4135875d0e7e3ea45c0826721053c8e79186368d9f0a2436750858c623c8e7918b809b331b2453d4a0b94162a0a511c339144509ae28a85d104c609ac6cc9082a0430ccc81049f793ee2982841c5150b0d42061998b6693ef0ce44fb507f8a3618842cd8fcb8432155a628c43718a235da34ac0790d2930166028f699f96) (ReplayFast.packedGroup 6 0xb3412f85c5111630a467e863b1832010c4738677090219cc7a38c449853097c0c3865b185208e4624417b82f630f6166827515eb183c7a1417b859a05ec0238391003a19142c885c508362bd46208c2504de222c5f488e70cee12043398c45189610f442883e1187921461ff88509897312c212905d089a0ffc61e4af5803a0b3412f860f1e86011c309888b11ce196c33881870322411467e870518e1222e3098161141e40320bdc60f02eb0c7c668401d8c1e0b3418f801d02f6041c7e586111a4e33dc01b82c7059a0d7c445401d81b605ec0838c93021232c40d686111a4e33dc7e5806b01fe00e401180370c260b1c44581c31b0204d465880890c8a18443098187033a09c40568d3b076a0f840ee8d6f1aea007426786ad02e9222e2f785f7061608941188d2082f700ac01880370c8a17bc2fb860f0bea0b3c16382cd063e40347338af5022a324c70580df02f606ec1858d6b044a222c1778d209c17399c7e582cd0c1e0c7c3088d2719ee35e40778e0a95eb399c30782cd063e18446938cf7201a043c65886110c26334457a8189131e07fc4444e679f960b343078e669c173f2c022841d00f600e401186110c2616442e2902b11ce19dc240844d07fa382a815c43b0bad35463078d50a01b183c18f8c629fef03bc22890f911cd3f2e01182cf059a3dea7bec60f062e2ff27bdcf411d353bc6855844c9d5b1084149915e9d37183c18f8bfc97d300ec0138be89ccf0c7c668816118c537ee4b7841500320ee26facdf51d423af46fcc2311c1937d66fc8239046637d26fcce93047e37f244bc8971322048c4a44df3a19243a2463c8c7119137c611982391bf115a62b48dfb1cce37c42b48dfb1cce37ca6fdc569047a08fc1198dfa9be308dc6f84e9188ba3f12744c4430a0920761d4881d17e939e61d490128d97023c04986ca9cef158c57f4e6f8bfe18242b04e678472090411f8e909cb316541404d178bfe345a728ce190a623892725c18b03a9382e1da83d89b8716748154cc18b260db260bc93d0f4226025f3cff7184d2eae20d841707220f7c60b47d38b2a1f4a5d1c28301f202c2234c61108d12e7e1c98c26919701f41bb488b8c2622bc465812711151f265f387c8920700cc0498021011e2fa43e44697951a07f44e0457183fe07ec50a446984ea0822048c5710122058c67440918122183c462832d11c102462b884ad0c1e184c04888b7198222ec2348ba31172139436f8cbf0ed61944458832309a502462b884ad0bde184c2fa8903173e07fc04888ff0d2e23ec1e484a109ca184c7f388fc8123184c0ff80910d2e23ea048c4ad01212e7e2b8846d08d22e7c481c571095a045c32286110c26263c47c8469095e242436f876b0ca22e8c272890320ae134a5d1c6450a0d2e7e30b87ab1c152e662568ce51732337a377cfd90ddd2e6627d84ff1b85189e074878f0802189a54ec0ef227101d632185d71faa01d42f785f51e8a037c21d84a0932f036c3218f448a1313c4284491d8ae62452430cb99096a23ea42fc4af0966242a42bc9970246253a03cc4af0966243a03ac5ef0bea01d403c84a68f1719142874571895a215c308860f0f1615c42be857b10be02447bd886a812317bc2f983c90ac217d4250843d094e070432185b71ca2024242fc60f123a048c55148598b6e17623c5c4ad10ae1844307878b153a048c48b478b895a215c25784b3095a2162048c075022e191430980df01221e2a42cc6450c22143c48448578c2217cc2f7860f0c26190c2fa885f10b22e9442b85770afe2e7c7258e591745217e2f985ef0c1e184c32185f50ae215f42bd8bab10be21845d783c91cb3129c2b084a1038210f42db80df1ca3177c07d83da9c97184430983c9173d185602886149bff18ac1884df78c423f2a6f7cebd1cf20bbc7744ad78a36166c2b98ad69b530acc27746f78c261bda3fbc7f71b25369e2ca82849b4316541f14d8ba1e200f2335c34d0c3615dc16f866b0dbd0b7e10c82de8ad3362c2b48df69b17362c11a82311d35362e74a823b1d59092e4e28a4b04962a7a653c4e7194d1e9627087a4996b01548994c9593ce07fc4db4c91a20a0e0c0164669895e19a2646c61715b5321e03283249903186c3f44c7b8b260da263bc4e105e12bd6322819a95932bd41a68ac898db06a4079916485530aa412e4b85970a3a84769822f1d792e165c2823d04663aaa5c2ce99046e3a4a57fcb8515fd30360fd81fd15392f3e5e78a3703f627525e7c1ff03fa26d25c2c5770afa15fc5e64aff95fe2f4c2ba8bce95ff15c42bd8bd8947701144734a09855e16fa501cc9102ca056c73b49ed8456089c17f81ec9153041483146fd89b21bf2441c04111cd21f619689ec90f7069c6d3814090ef0554710447f88fe1a0a43ac0590416081c2ca836c8d6703cc35941eb83d60a941124873820e20b40a948719a6e01640648f4090c7015c5c2485580ae04da326c38320b910c621884250a010bd6036806f05e916962c8827e89d71694275864c8d2f186434b4851883e1132427c6251ef9213609188a28ecf13643b343cb8a520f2c2b34845908a22a425788a4909728248248a18908b12d42598a02907b16842b98bf090373c7c807834110f91e9622f83248d13119425345558b3a185c28d86df1e3e1e0c815876b0ee206dc7d484c90cce)) (q (ReplayFast.packedGroup 6 0x70c7098e1512ee38bc1cd8c611c5a06343554c619ca2377459f83d11c4d0e6e59f8e2702ba3dea05dce2b1c1636247288ddd0176385c59f8e27007e386c03781a3052e1a8c23e8c611c26070471784fd1a0a171473681d907a20e6a736c0c701b20d941b582d91c3d318601f8e1b00de38ac70580bb03460a5c8119079167e389c177821d002e0f446308c8b82ba38b205dce2b1c1600fc70d8089017638540dc81bb1c26322c7114e51807e328e6518e1a9c1703cc70b4d898a9200fc70d80db01b238c42a685c31c65356e6ee8ca3847238c259fce2b0842328c70981b91c2a02240d1803f1c3601bc70b80f3037e388c14b9023203e070471780db01b234142e283bd167e15242e08e32994738ac70b80f3084200fc70d806f0346328c71181bb1c2a02247058d891c1638ac70b8ca31c46070c71784fd084203cc01f8e1b01b60a641488e331c3a0ef480f871308a217146ad4e0b807e311470d4ca39c56385c21080f3007e386c14b8c4519151a7e7998e32889f385c0ad8e12861f03c470b4105987a388a01fc03f1c26031c06c81051bba3d0401284850449041601f8e1301b238843d382fd1a6d00fe227803f1bba0c3c082444f818e0364112802503c63d043d38ddc807f113c0638221027a38c401f8e1f047a1a7c70c444f818e03642278226820b38c46ee80d9047e38647108d3705fa0be470981051c2d1e9e7058e18873738b406380d90736377470b8f4102ba00947098e210f4e386c17e82248f4f0e6c6ee80c71e82016470c82331c610e6e71681651c2d0c3e0ad8e1685db005470e83bf0a922de2082cddd01d603640828e330f4e08fc70c8d3716da0e6c17585491c4e0bb471781bd1c2a0c3c3528f4b0e0619d447380090ca638aa3d3cddd0c97090470f41059bba03ac71181051c2a06f421fc64b1c5d0e6e06c855f169d0bb6075842d0cae38aa082cddd020a078c1cd4105887e377461481050112068c06c82ec887f377414a828f1c3a387c86e839b847e386203fc2eb044900fe07d829f044e3d047098e171cda38c4013803f00b2016c72890431c420be47118e251c6238ac07d829f00fe0f44713842106f6328c37d843f07360ff41dd817480ff38ac70b8e310f6201dc71683d509fe05742af83c712121e9c71980df0a1a10942e381bd00fe38527bdc3d11c59322e0d9806d05de004c811905b20f2005c10e40138022004c6454f438a920f2471380711b1137262e58dc89cdb069c0d48e130606388a735ce310196031c06480c31c1637746768e67847a387a705c23f1c6137ae2e68e2a9a1338ac21084231a12389a6cfc15b02a6384a684c49b1c5d3416211910699ff38847f68e1899fb1c4c3879007222133b603980fb01bd337e0d4828d0a8d335e04582932045247e71082fd1c350e161c2891e99a7388417e8e1299470efc3c285490a9e38cc70d844f1f1d312e07a871310a217347184c458a9e38c2620c0fb1c3e08f471845b381ea1734228448585fa3882128c29504a212142d94c3d85f2388261bc2371c6130c65c68e28985310947154c2187fa0fca369ce3105870a3c2e580f5084201c411b823d1c42386c70c8fed1c2e388c0d482c30f0a0de400a837f19a6457c71484fd07fa3082161c6d3185208f470c8e211c2e08dc70d8fed1c4606a42e580f5051e0b0c12f842100e2407c811808b07de3872614c237047a388470d8e191fda385c1b58e228da7152c21086d3184b407c1de4c21a0ba38ba564c4211c552ad6718823300fa386251fc4b3096a2e5a4eec3f5065e0cd451f492f925e2b1c1a68af2925f0d2c1a38ab4838b2b241a58347156d057e7438deb02be39b20c1c1830389212e6848cff080a3092422c8451095229687787be8dbb18b42524417882e1b74497812312491b7608f81211379105e4528887024e227a1fac33306720cb44ee43499a0a233c19988b082eb05d473584031c5505d620283ff1c5101fe079806d02ba13fc22887130e1e1c54803854708fa0fd41a48cb6803b183c166831f19a205d400e8613059a01fc1758f7d10aa0b34307807f05d60c5c631825f184230c40ba8f7d0b2217146bc86dd1926105c0488d508dbb1ce434184810cfe11f40c880e50c1e0c5c0d381550d6635441e883d31ae235bc21086dc98430b3403f82eb02ea308203fc175059a3a6c03f8c29059a05d416782c70b223dec0128055044e0a0c89485d6985301644c2c611013501fe0ba82cd1d3601fc16782cd0b2218e420b860f063e40340488d7c882f19142468c29028e0f4c80684171b02142c6188d790342106c0c8840509fa2612614c60f063d2fa62108cec80ff2fa430782cd063e05d400e85ef0bee184c166825f061a3df46188c9300fe21546314be982ea17bc2fb82cd17d20c34610c1471ef92fa630782cd063d222e01280b082eb05d430782cd063e08fc6c244178c1e105a31dc60f063e30c220bc31f1add04e602e813884df0ffc428858302f71c4451383ec82eb0b1c166817501d6038c663903d184105d60bd801d0c22184c16382cd04be05d46848d9f19be40f41378067111631045f48ca30c7505d60bd801d0c260b3412f8c3d15ea05d466b8c371116196c0c3819119fa31a20bac26f17d21914308860f0c260b342c88067076a105c0ba861100ce082c0f1861304de2fa41da83fd003a) (q (ReplayFast.packedGroup 6 0x5740bc41df886e0a8c6764179834e0e6a0a4c4210d35050670b8421087a38bc27e8d88822338c4082864a821f056c66941059a52385c71580ff9c420bac17e82f91c26050471140bb808a1aac70b407f83562c5a00dc6b520ca1aaa009c0390176389c009841d084d004e182810f1c2630a403f8e1b0036388c00982a103bd004e03f8e1b00263884175801b1c4600fc61b844e802702ec713807f0026386a00dc0bb1c4e043c709807f1c360bbc009c0131c6608b4622810f1c260444036902320f2407c03f8e1b0176006c713401380fe386c05d8e27021e384c03681110aa608740098e2f007202347a38e2880ff01fc07f82a51c3a022c088829f1c3e0c3c0878e130556388c0d98f4281ff01fc1528e1d0116044414f8e1f061e043c70982ab1c4606cc07f80370cbd01fe05d8e27021e384c07f8037060615241de86ff1e9608941758c390209004e01b80131c360524155807f0026386c0878e13036a044407f830520b6022c86f8e1c8293388c05d8e2701fe043c709817902921a9438190070026386c0da806d02220c1482d8cd705d905e60098e1b05d6043c05d84e502f238540898037198608a2009c10f1c26004c177829d1c45004e05d8e27065238cc2a9810f1c2606d408880ff060a004c82d429d986e387c05d8e27065238cc2a9829d007e0bac3838e20853b043c70980ff053a0a8470e8e2305de1b540a44329845a385c61b8e1f060a043c70981b5022203fc4b7905b10ee0bac17789771c4508b601b808b055238720bcc22d1c36077c0bc8e33021e384c04480bb1c4e0444018803f05460c141948ced1bba385c715815b08423292194c1791c66043c70981ad011202ec713806d0222107421b91651c521c0c38c41798176389c0bc8329045a386c0878e130542388c1778305087d0ca618280bb1c4e0ca40bcc1791c3d0ca60878e13045a386c21f8e2105de388c194887a887f02ec713842f021e384c0d68111011201b48b287030d1a3ecc1168e1b0aa6006a194c0bb1c4e10bc1168e1b0aa6043c70981ad011201b408882eb060a087634691651f661c0c00dc01b043908b601b84c5045a0c3c66a8e1e845b059c262822d006e17f415282ab053e38747118e1f087e0ca22fec4c5060508b605d8e27021e00dc2178e33055a08b4171846502290ca60878e13011201b419487311c2d131605d8e271592043c05d8167098a0ab41828e13035a022403681110d463d2c3698c54898b17f473785610c0e0452227c7071c3d02ee1e480ba831b08dc70d40bb9c56043c7098c29089e38bc244810f017637745588e13022203fc5068c308177113c71784891c5a043c709811101fe0f3c3e78e171c6238940d384ff0176418c71986a5167e120470f818d18c1113e7058465021e384c036811101fe13940da8423089e37741e887cf1c2e38c471684a50a1a25bc67e867309f618943c4857310fd113e0878e13022203fc2279063098a25ba227c10f089d30a60d38e168f9f0f446458e168dab1f3c62644c59e96000c26246d3806e01fa32fd05b087f0bac11441df986e387a087c10f03be387c14f8e1b156a356a0efc17b021e032436a41798da638aa0a1c65f1c35043e0878e230286386c61b8e1f22063882087c10f1c2a03fc01b81df087e1ab4614843d086e05e47174c298286386c018865f84aa38c2213c4271aee38a212ac03f046e08e470f8ced1bb905e671481790652095221fc305021e38540d781431c3601bc04481111a121a8a0efc1df060b382c715425584ba38720efce33021e38540d781431c3601bc0888039006e097470e81df06520c1412a85831c523d1c21f43058112044481d8c2921d5050e2428142860700dc1134143806e0892088cf7b050e00dc1128f7b022238cc14d810482233dec14380ff006e33fc21d843d086e389c7178e29028608b417581111c2605247a6878e822300dc7bd8287028608b460d8c1902220c141818e231aae39420a1ccff0a9210dc714843d1c5e10ec7138f7b050e03fc01b803f04ba38741498e2306c6050c175865f1c2533fe7bd8287005600c401b803f01be097470e82931c4639ac67f4f7d8ab244b27bdce1b05223874143803704b91a7e6ee84f902f6387c7188e0b0d3e28ec70c823916da386a34fc4330846382c33b848108a217142e3869e82f737741208e3082eb1094714817518c2160c1be817a9cdb06ac6824e51852638720a0c1b302b60504329866f0e12446a329ce0b11cd05060d9806d1c16000c0048005008a050470c86a5200e2db438185490ca6389c2af8e33084a0a6c811437b9c4e0dec2a58e3086f7389c1bd8421077e407c38986730b8e38c26cece251c4e0dec2108071012a382c01f84351ca238cc70b83d900e603ec6768f3d1b3a0a8470d8e1d1c46154c0d4913d19ad394621a803f054633b41ec4d898b6638c20c6c4ff1c1638c42e6818c98c3382c7148175083e112a59fc43b007e0a8c3d88cec92ef0abc43dc03f0e0f0dbc1b046ab81d605944734415852a44221cdc415077102ee21281a700da382c27f85c719fa114201fc03f1c36356c59f8e271ef600fc70d8e2b0176108c71781c31c46070470982ef1c2e06f44bb8b3f1c4e107c7148e0b09fe0574383887b0d4a39b424085c5031b308422940bb9c56382c70b8e511bba02ec71181bf0376) (ReplayFast.packedGroup 6 0x94e3d385d704a62a9c27285990f9e143c42fc4ad0cd91f3e21e84dd0f9d2096272866c8f9f1e9c3fc87fb09e6177c164897e8f9b324432442538996094c3d385d7087a3f4a3d3c64723551cc685b89c68e4f1c9c5ec85a717b51c9e2ce85a117ad1c6631484a68e0f0e9c64f46ed8a463f1236ac4a7020e1b82369c57520fd05d6185830d055605d2352ce7f1ce6056c6fe469f857e3b4a34dc333113d1a5619689ee8cbf1084226447f809a0e6423f809e8caf0824105859121ed194e21e85be8c97433455445fd988e0f622f8c4210cad17560d381d48b5b16b48d58d068b5b1374683455d8baa19222a5c1630d4d14a630482e305c2303c64f44c5804e14b47af8c4e890b0e9c63d444f912e113c0908127117d113e47d811f14f10f5e6bb8412817b167484140b9896e1c842d68fd90d6a0ee405e80b903a905161f983d68037006c0a2443f82c61acc3e686a6884f017405843c38886173a1c7c38f07750efe39f86d7185614d21d7c3af1d8a3a941188e10875f37c4700823f1d2d0e6e2c88dba871b0e4c299438b875e333a1c2c52320c10e0629483c286f7178c2384351879231aa194c59705090c3e2c885de804f00e40138130860b0484091894486070c0c090812312990c0e4ca811f14f90bfe17c898d023e29ca17cc1210246250a17bca291432110c5004077812a01dc1568fb685df217c43042ed837a3e1a161c8ed11e212bc47a42a5865a234214ecfbd0a3617c212aca9f0ae62a9204ec0770139057e501815e845b16541a842178b3e04aa10acb1f065e28520bdc32d14e905e61a08f1c82bb17bc4124153865e291a0a1c07d0bbd05062cb8bfa822318242fd8308821f108c0db8546820b03e402f80b31e52284207fc07307a64392062c409201502ee0788178808b231c1a5834d119d00fe07986ec8027004c0ae80cb0192030c0a18e2b1592389c0a08ddd084a38cc2af81108027004c1168e1b187a05046ee8f8d0f4d004e0a08ddd194605ec70f803f1c4605046ee90cb1c3201140ae80131c26385c0ad8e2b0366038403581eb1c3a335c8328652807f08b470d8e2b02ba050401f80fc813b078c1c2403f828203fc6ee401382ba03840a08ddd00d6004c01f8e1701763f64684809d1b3e05940878e211c5a386c17d848f1c46389c0d482971a3d027604e822d1c3502762428153028237740628e1b020a18a404e40c582ba385c0628e27093638bc0d58e2b0846123c71684ff0282377428680bb01c201ac10b83c915be1e2410a8546842f057470b8e2b018a389c2478e2d093638bc05d80e10282377403585490d3e38a410b807e818b02ec7ec8e2b084231141de409d81763f640ae8153019205046ee8c1b183204142a4809d092e389c68483bc8177054c0a08ddd183630641168e1b020a18a405d8e2d090e07b41f8822d123d02ee0ae81411bba054c1168e1b020a18a43378e1701c203140618013183630640b280bb2272386471290cb03c60c041c2422d8282356a0a9ce1f054a004c01f848502a505760ae817b828205ea0aece1f02ba38c20c6c1eb21960a0a07fc0ff1c2d05760a08ddd02ba15240c6815d0f6200fc2a6854f1c66389c151869482bb05046ee815d00ee08e470d415d8f6205046ee8013007e306c60c8239047e057470d8e191c423cf486581e305fe107417b8305070a38941e38e270e4e043c70b418d820a386a0bac1ed044d05760a08ddd047208fc70d8b6d1c3105060c6854904aa05041168e1e828338ac12a818d0a9205d4713815d1c661ec4039803f08420a9415680df086e0504714871306fe44f212ac18d0a9205d4713815d1c6638c43d880730026306c60c80c901f6387c715842104aa386c2ae823d1c32388402c8d3703c60bdc01e8f7d070a0de41c68e25077e38a480f8c4a84ab38c406580c90f6209520c6ce310f62063470d829d0192032c12a429d82ea389c718818d1c36153c0ae8e330f62385c039803f053a0a9470f82a303be38ac06f8e29084210f41bf8e2f077e3cdc33942a5986e386a14ec1751c4e38c40c68e1b0a9e08b46f58e1e845b05d4713815d1c661ec470b8073007e0a8c0ef8e2b01be38a47058421087a0dfc71783bf09fa407c389844b15b2087602d8f40831b057471982ad1f1e2d3c0128e1918823d020bace3102ba38cc59f8e1f02ea08f470c4175843a38c40ae8e33167e387c0ba80c9169e063210ece3102ba38cc59f8e1f0abe06320bac15d1c662cfc70f843b1c621ec4039803f01be0ab40c6415d9c621ec4039801302ba15242a6854b1c36389c5bc8e1d1c56382c21285c702ea386402c81e3007a0de41c083891c4a09bc7144175988238c40ae85490a96389c715854d1c362de470e87b11c2e00fc1e783d11c4a38b427f817508663cf4733415d82ba38aa0bcc28f2045057610e8e2d02ba389c71882c31c3e171c7058e1707a638940a4837b203e38bc3898d9d02f108760ae8e271c62171c705842f1c2e2fa4612871282f32144714415d82ba0f1c0ae8e311c56171c70b84391c5e13f40bc8bc307a214320bcc59902ba38ac70b84391c5e13f40bc8fab0c8e16440d08a17067a26820bccffb0a15057671887b100e6004c0ae8e1f046e08f470d8e1900b2078c01e8381071621d20aec7b1007e03ec79e8ab51c35005621081a702ba05e400a8dfa82f3)))) (q (q (ReplayFast.packedGroup 6 0x330e303855b09553296247830c860f1174652831f060d32962af871902a2405a183cd07060d328e0a78130993308841c0845d0f62053c01e8ffb190d17fe2b285ff19e1321e64383b6860f18ac18483070936345a648c6172011322e3038497225531ee3d382f098c316d41e3856498b70e7401e4c4d8afa313262ac14f1599313e110912a8e630f2431587b109c2117425e908b0e323f1c3988151211931362bf90d71535007e096801e98970d6406f49a796c60cdc4d34c478c8e0c92622c463132d310619d8252987b3dac7894c398722215e25d8856986f02b4271819c95cb07d457240d78b3a035a0b8c4e302e12b961c88ae4986311744cb4c2b985630c420083ff1c7930c677584051c7d30ae7208ef508063bb2614c31b06ed309613f8283181f03e416c4b3f9e92372a385c70b03352b660dd819a803f007c56c4a99803e2a62566c01f167d2ad600f8ab48f4f007c3d34901803e2402452c01f114923de00f88f69343007c4d04731803e1cc2106c01f041914a600f85289333007c6704997803e42423eec01f0fb920ce00f8acc8ef3007c3bc4819803e265a3d2c01f0f49204e00f91129023007c872480d803e43ba3f7c01f181d1fae00f89988edf007c3b746bd803e1af2164c01f05911e6600f8f4481bf007c06f403d803e00f222fc01f08bd1d2e7d4874a8e8b179c1c644d78726147c2f085e30e8a14ca245c7710fde0dd20cfcfe91b2500ae259802a82e302b4386819f07be135a0b7c597015a0a0a06bc6671b52174206ac3e51031034e196825280d305bc0b8866080573fa4702401f9ec61e6461280d50056007c406813710221fac03480d701a6122a408cc2501aa20344098810891713d4273848a902720cc1968f53102530962608c9897c3056c0aa8be0984713642874c1b88420ee260cc5950ded0ca605683288a3b06ac0ea447988f2438212ac51d04a924d649a8fdb138524de49b833b139130061d38cc08227044c0cd434f89c20d3a548ca910b9d2fee33589d297d3149c0f183e28d2f12bc4de45718ae21a5a5edc6430bad2f662e385cd1db92f5e1ac8372970f0cb44f04b719d1a101471a407f89fa01fa34fc57f0d3d10be21783bc967f18b42538c830c06182c55a48718aee21c2594cb910af62e1a15dc2bb057e28a2050c41f0802112c85580a0962f131c26c834e95b3117c1784ab5a0de362a438cb33065a2a8204dc0591e8203245a7809b03c621c42ac887490e32b6443880591e82032455a8b4e95b301647a080c9169e026c0f1855b10e92b5e84b871095ab0ea41054ac9969a0ccc53e4ab583c633d41054ab181863d0204dd0df00fa342c02c809b0a7a3d0407b82808137016404d437b8e360dea553c61915ad2a9602f820a953f0cc4196894e8e0b10dc1f046798f2a19e43824a998126351a03fc41f01e601fc62d4a9187fe1612230c4611e363cfa494c33b067224a2543c05b0769226e181889b024e230a53dc4251b91172678785c91db129ce0df83731f7129b67c88198920316544808203181d297e0de84351f363e1a2ffc5ff0c12158a526c4370d0128660de8fc8942b110c2e94a0d895e3d9a501c4bd0269280630c85770c652406480836c822b053c08a49018ef208141b448f784063e92452c0cf21de18b47f088a485ff0bfc47b81271171215e22e8828823f240442b8121023e29fa480c901113a049c462427d85b209f24f7c5a10785277672983131ce1271e3048174934318241718fa4932b12cc5b8498d979212c45d7497796520cac5b14971852e0a4c753496f96ce0ccc54d494b9b06250e196833b12e1247e30485ff0c0a182c0f890df0552158a350c6130d411cde0d28736802b03cc00a48fb81e62fa2476c6131d2106be26390ac800f06bc00348c1846a2c52454c27120390e06314838083bf02540ef488384be27723fdc08f234d1bc62c786f08f53038c44145a5859a16921e5c629079505660ac87a88f7712f43dd47f98b224432039c07322851fde26d91aa8f9f0b847ff47a780c63dba39bc0e51c9506b60d688a8820b09d408243a389b6143a106c063007a04c4507820d07461e92398c12f025a3382310c4db0b260e9c208451f872612bc3fb4501896a36c47bc44d39ba618da129c2530f4d132e2c886f684ab144c28f83f684a7094c548825509961fe455344cb84aa12b47e842558e62132c7b18aa709a61fec12a44d39ec62a9c39b894b0996308c3b5871b0ca22a1c27182531522139c2698d9885bf188416f44cb94da1f3c1298a910e622a9422184cb0ee6150c812850089971cc426547378e6223043e787370eda132e2658c229183094c54888c10396409428148cf85a2205a43bc1e50551195e2c882cd0cae4432430c6231b1e31ac65482ad1a6d1fee43b8aa48e630e6c39847f9896a2302312c52318d618942b0465383a212c42814625855a194a129c253154e3f041298625154d0d1e56a863284a7094c552857f10c213943fc87fb197e0d04526834714be0dd419789c7119e13cc8a048cf89e22182269c4571ece134c463c11720ad225e26c8d3890ff18a41e48c0090f70f24314845d094121de2bc8ed715312186260850709ba33323e7cf63154d1e9e8608a5e899715fc55242538982132c1298507150e13744a584d914f62a9c30b8dc11181132e12984cb0a19) (q (ReplayFast.packedGroup 6 0x81c0f183518c520d424bbc02f0afa0cec51b4961879242ba47cc3391fb923de3b7878091db166465347198e3218d2453ca3d065a2aea44bc613186121ee4ed832f15750d8e89d83628ff724dc3fd833d129921c619e83391275218e196833913cd0e861d08cc090bf03e4213446f96f211ba42cc5771751209602f80630341204619d89ae8ff70ce449b47cd8b3a3bf23c0c9c5065e292a3b7c339065a27a203cc079173a12d447f473194de094c1f28a888e330ce443e463593920cbc5274625865a2c3a2ffc6350ed61c6c36b8e8305d1043608690e08ab7288c550445586ba0da43038c468133165447b402f805e026422a44a181b2121e06382d688df11bc11344558afe21c21c7c57f1295026604c802f0a4618ac3d883c918d608841c787ef0c4a37521c7c38f06b9104626090468767008c1d98455226218443d8836d0c0e18042fd8c7a861704b463b409d897a128425240739fa6175c21d90ae805f027431780990ab617fc3d885290b1a18b4017831f0616053c48091150bbd00be06583c5215e18b42c6839b102e175c39e8a1316da01f421b8411005e121c03945ff813216342ff80db01961ec41e287991ba90f1e07e862f078d1abe1138f8f200101ce30887b11e9201cc336c7ef07b117fe2c687b106d2448c3f7455b813202742ac44118f6214a42c6841106160dbc40b45598b1a3f4a250c1c320f911be14f827e813b02642c68c1d0c5640e423187b10a5218bc237831f02660272237c0990736163460e83ad2072081c5f4862b06a100be017881688c70f3c04d8c6a815f02bc50886ae882718b422e830688231ec42088c9f00ce20342098310882316343048410879718241e544558f620da41f183b30ef1104e2c68be91f1e1d8410344118a4e0c447c78b6d0bb10f2e2fd830a878f0c7c09a8e630aee113a1afc3d71bb6104a185c30d06be0c2a1dac29f13d90d7e5f490fc813b148c31586110f62229c873809d191642a2180c32b06662922168c4bd1d0d0b2648484af11f109661ce881083071ec42c8876f0bbd02660c18099042b15f42bb897683a715dc5b14183813231341cd8182834712f41e290ae830715f42bb8ff1152d03f62bb82ee8133026407e899682f30fcc01640fd912e026662680990b1e05e407e839b1faa177c2eb825905a216642da818306b220b40d181351e56138c79d91050aba17dc0a88dff0abe0c0438c84e510bd068e2c785d70b6a177c168818306b2068c1cd83fd0b8a137c10a841b082231640cb86f7171a05ac0ed81d3031e15ac12480711d59085626f86130f99026607e835f105a0f2410a83d901320b221afc0fd079208541648023013237541ec84f501963d02164d0e110aa0f6210ac3c9097a1cc422e904710c61c620c1c7b10592216406f40fd82f2313407e858f1faa177c16887b10bae16d406f8151079218ac0c18f2b09c6066c0de84aa830705e462680fd0b1e177c16885d70b6a3f543d880df06b20f2485784ad0b3220940a88dd5030503f66268179042a0ed407e839b06be0f721dac4c104290d7e0a3835e842b03f484480fd189a05e41cd83c907b2051c25683c70342191c2eb85990cda15f450584e7042903f62ac899701f90d7e39783c68447031c06584f481fb03f462681790736088c27a80c7037a2dac2ad422381fa31340bc839b0f62032c06d8b6b0f32191c0d083c681fb156431583c901fa411c2508463150d03f62ac83c9189a18ac0bc82230f620f4c1af83cb0aca44ac1da85b70c0e018486a80fc86bf15641e4862b189a05e411183010c0e15842cc8455073612b41c886170afa18d4336876b14161c6c273846f172d0c06315835f0f62435416483008ab706641e340fd859203f406f45598ab20d1622e83448ab31ec41ce83ab101a0edc62684bd0ab6225c68390bd0ab1156e1d2864d0f620e741d5880d005a15661e488ed0ab6320a1e3c57d12690ede25e887a868b12f41a243078c26183432083b682f318bc626817908ba12f418f8fc7078e225c18343c788ba12f47e383c90e3232642ff438f81360f621c0c0e712c10c063c085dc844716d41e38223071e1582111c5b51f8505e662683810ff605e427283c90446182c1808e6f0e32166442f422387921fec0bc89970c5631342ac8561044618ac317831f1a0e0c2a111c2230f62054424a848d01be1e0407d90468ab305e43fd8c4d0ab212b42ad84e50c5618bc18f82f306151fee0bc862b0c5e0f248958d172152156e1e487b1029e12347cf89988ab3156c2ac83db1f3e3d542ee47bfa082094a0bccc4d02f20e0606e80cb0b6a32f20bcc3c90c562b340bc835f8c160c042554179959a088462683810ab21664317831f07921fec256835f090e05e43df4cc3828e0a0a1afc2212252088c2e287b121aa0d7c06f80e10f0233b40998f7d1ad636046b88d791a7633440db807101160a4c68247818f023df455ac6430bbd1fee1e487b11f8e17d43018ab487032b341108223189a0f246ea862b0f620e04797803d0c0e330c86a80df010217741ec87fb0ede4384536892a959b0f2468b912b1e2e12b4317831f0c561594184859902f12ad67cf8ab492c325842be8a5a932f1ec41e484c107b60f543c58f9f07462a1c04c8f4100760f2c2318381019203ec566904b0602265a667c27f154a0a02666c01d1f71) (ReplayFast.packedGroup 6 0xc744978515182e26dc44747df8fbe007c2e4c0a306660fd42e484610146186c318876b1f522b244b7819f124e29ba472c8e311d234f445947df81461f7c051861b0c621dac39f897d1f52226c4938980913725645a347df8c5e0c743ef488f96be2d6469e8a588fbf12f477d40e7911e0cec459401f8c5e0c740518efb0982007c05180e7125618bc18e8e8b149207143ef83330d351f7e317831d1a4a1f7c48f470b825e04b43bc401f87ea028c073862f063a007c5248333038a34943ef8f96803f18bc073868b003e028c18e8a490e16138c05180e70c5e0c7448080390776071477b8d251136186c3ef8a5d11ca3d3c5a9470b863a24041ad81c51a4a37bc083870a803f13840c189010752080c102801e949340e489182291df640dc7508ebd07a637e2511c7c71026050249ec3331b21039e073893d14460cac5244a23866624f2073c93d1446039a53dc69b1d15288e1fa893d14460ccc051861b0c621dac7d489270656290c0cf8a409447028c30d863113db1dac39f8c27134f0e446984977866e2222277cfa109dd24f6051861b0c621dac39f862f063a269c4978b8112ee04d40ff893d116629540908e6492ef028c30d86310ed61cfc4be892f170216444bb81ff127a22cc52c89b783960b424d3c0a30c5e0c74180861b0c621dac39f897d1f5214545c08c2703ea0e442c58981098235446bf85ba9303309c1c885150c3634c409f8a5914a6147c52a497d9ed22e044bdc1ff03fa26e24bbc6fd097635fa47fc3371359226e59e83e516890c0e44d830311fd25864c0833b14c10f1e1e38f3e92bf23a47a78b5692b3028c30d86310ed61c6c4718a5b02463d9c5a8493b8b360f0a2e4c61b0c621dac39f84e120260e441998c270b9124be4bd8a5a924f421428a8be703ea0e442c5491f94ba0cec4be421b8a3616ac10d47758c361dd226bc4af09ad23e62fb891e864f03cc19345f181d617c2438c32f10e1043623b810c910706ec7e44819819620621d0c5250741216631f828b850a0a2c141429d8c82015402b81a084df107c13740ff8b4e0a7202dc05b01fd1b0e1478a7a8aef03c466f403f835600fa193c4210d850a4e14983268aab15dc2aa481981a22062370c32b1161162e0b7858b0e191a6e19b8d8d1289172651b8a9b08c2296a1d9cae904a50cd619a869a87471b7c06b8770871f18a41e4845d097a1b82112c3c90c52117436a87b48147028c44185c90406165447c838f20360ecc2bf82250c3621641d18123096617fc82f892687671ec41d484e122620ecc00f803c924f15fc11288590746186c2598db891f300bc2e481c5110518963128a7c8b93028c2bf871882272f642e4410b8c8e18fc306810b0225222e44589bd065e290a445c339170d220e0518c4c90d323a419988c28ebb1d745634171872205c23d6c7ad15f229823d6c32b18690c061808af30efb0cb452d44618b3a1182226c351209a41621e3cd6104a50b6e13a82da871f028c1c743a38aee246a1c0c9b7124a0cbc49d436186763eea187c33b11f2249a112c02f04490b3e19d895e858f18bc4354299866e2562112c57715cd085626c8996838b0f24101852320aa0d42051c0a3038a0c2c1d141c5805e0894441839b014616442e281c50752080c0c182290bbe0b1c03e903d07ba12b41ad8298838b220c1cd838083070ea481b40a3838a220c0c18f5b042a07140c188831eb602b41fe802f07360d6c497818704be171431783171dca38ec07480a30d061204226842107923b820e2c183030e220c12f85c5005e18bc3d8839b062e08941d186111202080c01c822907760b3c06e80db083a0d8401685bb061e0f1c81e81c51dca3b8c71d840101d22b5c22643c7805e037406d8361206e03f40e28ee71d5e3a741e982311c0d0e8e1128883042b0e6c10a42cf934e08960178883044a080c18783f106a10896441830f059e258444183a30b320e6c11243a39ea2220a112c92f1e39074e54684af14ed060e44181d3018e032c0c141d383a6220c1cd82250efa12b41d183c68efb00bc43480dd044a08ac441859103a6036c1cd83610b8a1df424285df207a0a623bec88307361eb4112c1d311060e6c76b838083a700bc43480db110616443d88225111600bc441886907361ec40e98901004602c406e82250456036c1b085c5053318bc0178317038a3c743be8e811c763abc77280f3010e01bc14c8e6c861f0c3c44141d3805e220c2c88869044a036c3d881d3111712b407e87990a19074e4418869005e08941cd81d3110616442eb859908c225da112c0dd0b2216d463085dd044a222c0c649a7910616447e941c5805e15dc0e2497792ee27b2434c8830b2200bc3d889a71202008c7e9820306a23b5c0f583f110d1269e441839b005e18bc18d8135125e0d6c730857d131d1eb62bb857d134d129625283cd09550c2e2c687b109c21eb41d483b30c0e0c2c3bc4a1386720cbc52442f38ea242b427284ad0c5e0c6c179837283a715f40e940af80be02ba164ca3f0591220e441857711ed282e27089969387270c197832d1369270e4e683391455265e31483c9097a117436a908a9107265c4414565a1961592441c57d10c7218c524832f13850fd61fa8883224226e2497c02f0afa24ba4f6c02f0afa25624b0c4ad12c126de19e8331136d265e7fa9039075a))) (q (ReplayFast.packedGroup 6 0x109c064825c8b0f1ca42c38ad31bee2e9a280c4e70a0122be33589ce84fb07bc3bc80cf044d024e049808f0186033c13e4035806600d42964281828e01f4140489d920e0f9447a42bd921a242c48784a911990aee15d8b6f05760af2380cf490e01226e5e28575179121a64348b2090ff2e942bd8bae90d312a459142db80be0b6a40ec4b522151ff65cd844316e9146e28d87fc900312cc46b47ff93221b4c4a947fd8b360f9422188008fc32ae45598aad12762ada15ec2bd13f11f7659d857b165d1d2e60a874b0da512a664084a90da50aae694822b05560dd23e6c2bd068d1e4e5d284b117811d7683a8d188b07438c55941c98392160c0e889a48b0723ac0e48982839b073444e43138b060c4c6f14745834202cc0638f868e5337846f245c18192032c2e046ad974609fa0e4c1cb03922d8234fc56d1245073648881cd11d51a6e514833d136519a65bf84af16ed19561318ea88ca7263449145c9892e0c32134c26905ed05de0d281a702da3e440bb43639e160d8c766458393ba05840ad8e4c8acb375c622803c86270c4c6f445339df23bbc2028e4287e30fc44c4837486c7160c78a42af855e0d8a282c0430082004a274c0eb03b1044e0898f151db6172c78644d981ba413a243cef31d7e153c780446186ee0dcc43382a1090d111639f8fa9184e41a485343f9923226644194329865230443e3814103ca3e643ee43c78bce11ca1a9c7450f550cde22183c31d12350c2e98431051e06ac7e641719ece431408b81708533024c04782828437146c2d38df683270cb4575417395de295a073c5150a6640441fd40bb87f202ea06ac1931d1101161a687d8803f011432a8045003e12cc07380d516960cdc4c940d581ce007c25a804501aa05cc42b839109b2085473c88ff18660cdc4d441739882268a06ac04516ba085426c885716d239e41c880d481cf011400f84b32132007c25a804504a60ccc00f84ad09c211741928391008a2d7410a8e7916d203566198b64808b035402280e681ab011400f84b302e60354560833712a503560b9801f096a011406a829905aa086a14cc2d5158903560b9801f096a011405180d50436215c1c8861715b60a6210dc33712ad03565628ac710ae1b2410a8391157e2b2c06a8ac282e7007c2598045014605cc10d80451461086e2708e79003e13840518045096a086c42b8391191a1d7219fc391022e0d3a10dcadd132e404c8508ade82e72b04698861707220ea456d8ac6808b01141fa411b87260352022c11b02e6011208dc173003e12cc4ba821b02e6046c19f859510390cfe30d80a30c661dac39f88570722309c49e411b8436046c16ac4d91cf1046e10d81730146186c08d892e8437007c25a897902e7186c00f84ad014605cc31987691e32086c16a8cab1e7e13942cc85a710fe22fa16ac33302e50b4645b84af1175086e0b9801f0966086c19583331485086e2708e7909c2007c0518173035e12d430d86330ed61cfc256845d064a0e441998c27151905ce1a4801f09662bb40d7801f096a2bea08dcc3915b5043e19c8252803f007c3df40e791920ccc457401f81ce007c199832b1455039e00f8a2d065a2aaa022c69b01cd007e00f892b008a172400f82d10146165430d86310ee2199c264862f063a0afc36983370ba216640878c1d19523bec34f83cd0ac9043e1998948808b007c49585c9003e0b44051861b0c621dc426486d3038a247a00fc10f003e028c02287d8803f043c00f8868821f043c230801f2042043c168801f0146186c31887691e320ccc0e283c6821f226c00f80a30c5e0c7408782d513ee046c4dc82bd1da5046e30d833913e23d3c4f9410f8146046c0b9825f030e186c31887691e321dc433387e30fc21f642ce90a3202a0d341a985cf0582043c19f41738236007c530411b8c5e007c168811b11360c7447284c1038a16e43e6411b91361e4c47480a3003e0b441fa811b0c3618c43b8866709920afc3698d130ba216647ad9059151e110c535411b830e186c31887730a861dc4264876b0ca229f454987ff0ffa0744329832b0a0a108c54486690e5213a41c8811b0f8e29bc2228f2102e607143568aa104361a8a474c79305a2007c05183f50c3618c43b884c914c21b4c0e28a5c8f270ccc474889b05a2028c1fa861b0c621dc4264876b0e361b4c0e28b4916b61e4c5a948e9803e226c19988e58c36257c5a6489b85a21f7e2708e788b93007c3d642d18b921f7c16888e911350b463ef85c905a2007c05188e511d30cdc7e748e58c3618c43b884c9042a2d9c3698b628fbf172400f80a30c36239434d87de91cb172400f88e5066611846d548e591d2028c30d86310ed61cfc5c085c905a2007c0ff85150c5e0c7460b813514aa04842608e628fbf18c43b5873f11c9172600f85c90fbd23a6051861b0c620b443b5873f111f30e461347df85a2007c051861b0c621dc426487df16ce1b4c5b1821511351f7e05182d10c3618c43b5873f184e0e445c081f50a2a13747d4897d0b1607fc5298fe920262952168c0a3003e1f7c30d86310ed61cfc16888e50d370ccc4bb42d18c5e028c18e801f0fbe186c318876b0e7e0b4434d833314f51a6e09a8961125e223c28a8c171a7a072c52a81211c9d0b46051801f0fbe23a4317831d06661a6c16848e98c5e186c318876b0e7e) (q (ReplayFast.packedGroup 6 0x16841a3446b8c5a163488f88cf206e448c357860916d60c44536814f21c101ce03981f688b71ca42e8862488b3181c30089c688ab1684780443189ca32fa1e5c2f507960b340518d5d101e252a1e5c04505ea165413f837506ae07ca1cac02d06de04ca1c0c33911410b3e167825283ef343c0fb430f8ff6094a17ac92907010b7686f8da104060a9c08842ada1da00b2117c7710cce07de117871881ab0f2c1f1407385de186403c862f108a16843e6404580e61f7c02282dd055a16540fb80a301aa160c654832d08a9035602280a303ee0b7448288a700e6007c1b281870c6e035417a8771065a0e4433390430fc10bd631b876b0ee21dcc38d86670a8603541968aaf100a2ab45598807123d035651780d514690b7600f839b055b01144e141f780e6184426e81f7055a007c02280a310f60b7419c80fe85bb203c4ec42bd96662c6c59285a7194d08be117832d06722c743b789eb1276277a117c25302a6206c49d878083ef1654187864881ff203c129404580e61f7c02240bb861e3062022c0bb0ba601cc2df85950c22011418790b1014632a430d87e90ee2199c3b58fa90e520d1c2e782b30ffa09fc254824716e63c9c5c940bb8b7e165465480730b7e1654308830f216202ec25784b30ba60af2022c5d3017612b42df859500e6011416e861b014642b43348ca903ee2eb45ca8ba907ca03fa0fbc4af178e2ed47ce8bc2817716fc117822d0a46144439880a30c3618c43b884c90ed63ea42ca85d30176161c39482471f5a0d1a05dc0a30c3618c43b5804505ba16fc117822d0a221d9429186110b2a01cc18787312162115c43e80bb16fa12a45bd40bb88b6116430d82dd014618c43b48f6b05ea1dcc2a187710cce1dac38d85af0dae18bc369839508d60ba40fb8e89142a0f0c6a18757035610c405d487d976612a45d846d388ea0b9c18d8e9e845f0e443988073003e16fc2ca8611008a43b4051861b061e42c41b285d3030e32a410185b904521b4c39483471d4a08bc76246d38c3618c43b884c90ed61c6c64b8475218a21f45bd86d316f921f630d82dd0c621da47b582f50ee6150c3b8866705ce3a8c74a808d04320cdc5d847318b7e01142e980a30c3618c43b5859505ba21f41c8822d0a22148c3b280a30c3618c43b884c911d2115c39848e99776086c5dc487d8b2a028c30d86310ed61c6c3b884c90e6243145dd821b19522ee2398c0a30c3618c43b884c9175a086c6548ba88b7f011419c804501461cc400f832d0b7e27aa398c5d310fa01122e9c1830ba60e6c00f45d3a072011405185d305ba0ce4196876f13c63e744f045d3808a0b3e19c90b4855b0aac0394045808a1f7c039404580e6186c15682cf118e094c05186330ee2132433385d314ce29bc5328a41095e01122e9c59504a6028c65485d3206623d2268c73109a22a22463c5950c2242c4187c6011b410b3e156861b01460c3c12982cf0c661dc438c86671b8640cc4e0430f855a01cc051830e903726ec1978a408fff26fc1978a44861f0c3c28dc4ad21590c3e00f82530c360b3c3fd86330ed6194438d84dd0a360c3a3fdc80f14f9146e79088c71ecd0c3e4078a88859f26ec6e18a6e855b007c1cd90390146094c36f87710f02132410d42ab8b1a18448588601223d054e0a989c081ab185c3188acf206501ce06a9039224608a400f862f00e60b343fc871f121901ce155830f00e60aae00f80d5119e40dc39d87f9070101ce06a8073003e0aac06a80a30c3618c43b5871b206e0e6c1c8851a80e7007c25690390b1a233c03940d581aa0b3c15580d5055a39d453e42ad81aa0ab4129861b01461fec2ca8ca90e622a8407fc21901fd1fee06a87fa855b035419d89b1129a0b7405187fb0b2a267422b8cb3195226ba06ac0d5055a0cec51782530676249c51983e50a0e3dfc51c42ad92ba24e44a8830f12aa0f942838f7f12b5035606a833b05561ffc051861b05591ffe06a861b06761ffc4cd8f4f11311ffe051801f0b7f18bc2ce831b10350ab631987710992264c7df85070ffd0356051861b0c661dc43338253055a035449f90331289035612980a30c3618cc49582ad09521dc4333833d01aa0e448218a8f206629aa06ac253095216fc06a89bb038a29aa2dfc25311d207142e940d58ee6150c3b5871b095e03546db42ad84a60ab425485bf208625222dfc3312086292a283c59519510ab6129861b09520ab44a48ca90b2a370c49242ad84a6028c319876b1f520cf41d6892d1952191c260835120b20ab428385be925b29ac4e285950d5a091c2ce8f27150924ae155825306c212a42ca8ca914f10b3e1678a3c924f0cf44da491f992e0cda487c32d15f9146e1b0833b0672146a483c8b10662222228dd0c51261115651a8a3d145e28e4129851b14650aae1d482ab095a1152155c3a918de0aaa47ac21b1541174e54984a9151d0aae05189070752060c47a9043003e18bc2e9831b05562e1247ac30f1fba26d22e9c2b30c3618c43b8866711ea243c19c89370ba6110c496490f84a61fec2548780921b0c6c63949078752131c22a48e991d2251247fc88709660d861b08940910f23fc19d8339110d23fe44f833d111123d6474893306722512474c33d06762702472c33d067626ea283c43d0a0d087e5bc821f18492336316860d094e0bec01648c98d5a) (ReplayFast.packedGroup 6 0x224034409d88ba0272137c4dd0335068e06581a283f303cc73641d386fa09ba0d7c2e11341016e1ce805a820b11a4082419f876a0c4209fc19d20a6068207fc0a301fe01cc0fc819f035e074c09f421f8dbe1dc4333876b0e7e0a942219033065a07fc29c83bf0722045c1a784ad19222c620e9c6df0ed61cfc0e982ee827f435c09f86df0ee2199c196836083a71b7c3b5873f03fe269c29c413f865a2c0208cc6171b8a1b7c3b5873f05ba087c3b48f190ee2199c30b88fd03a6217442d87fd03fe04fc25a8a1509d60f0c7ac8539077e145c28c828f058213b41cb81190cc106be0fc81af0dbe1dac39f80ff05fe11d416e846a88eb0cb40ff8b8116190bfe0cf80ff00e60cb4596880f16550bbe23582a58dbe1dac30b82dd065a3714586421f9fd62e6a0cfc19f0ff2051c2d282cd21be15a20fcc21f03f21b7c3b5873f01fe0a9419d82ef05fe34f44c542ff86761b7c3b5873f1a7a22644d184b5088632444cd42a5843e07e436f87710cce03fc039833b05fe261a10fc1f901fe067c2c882cd0dbe1da478c833b065a359c22d896683f303fc03981f9054a087c187446b865a07fc1e5cb811609087e36f821f0ed50bbe30b8dc513610b7639f82ee854b0c3c152832d0676258a152c6df0ed61cfc4a589650f420e4c16e41f981fe067c1e5846b03f2185c152890f0966048c0ff85fe88d70f2c0cf80ff03f225940158431867622321e5c0ff00e60c3e196833b12d505f6011817c83f3164416685a50ff21bf486f871f03ef1b040e341d3978e2e3c26b8bac81ff028c0e9819f04be07dc1e580ff04a607e44f686de83f31b7c3b5873f17021da478c87710cce3ea430b84310fca299c53781f909d63f9c05e859d104e41ac0db85cf0642451a07fc3cb03a61b7c3b5873f01fe0c3c447825281ff0f2c07f8a6e861f1b7c3b5873f04a62e7c18743cb833e0f2c0e9445b9f42329a22cca4b06622522218cb9f086240cc53a4455859a13ba218ca9309ae29f20fbc6df0ee2199c3b5873f0796094c28a8c2703ee3ea44a5859d15210f2e16685910dbe1dc4277825283ef24fc1988a4083a7028c0cf81d3079601cc5348253101e2a6c2c882cd0ff2132c0a38a830bb60f940eb41d380e629a436f876b0e3629dc0fb8a8d03a62a0c3a68c9107fe43120fbc3cb00e607dc07f8a9a879701cc6ac4361963e40cc59542ff933e26ac81989a8857b40cc12941f789ba1ee42c887630a1636d435e8760833f0bfc0fb819f005e0ce436f876b0e7e0cb40ff8b8113d5087e39f81ff077e14e408b821e833f067c0fb82ff06a600bc1b082bd09c2094c36f876b0e7e309c1c89012857b00bc4e082bd113d0d860d782f4833f0bfc0fb802f033e0ce436f876b0e7e07fc5c083bf0a72281c1c9884c833f067c1a9c02f0dbe1dac39f8bdf04a5067e0178617137626f40cf84b3113d0bfe0398f7300e6284a0fbc0a303ed08b62be857f143907de0fb822d14160bd217cc1ff13910af64928501137d08b6039822d0c2e218c15e80730dbe1dac39f86170c5e0c6c17c89fb1376228c0ff8123077d0be617c89bd03fe3a8217cc51f072615c429c42ef87260d4a16ec5e70f5508b60fb821504590af619c82ac845b01cc179822c85570e4c29c422d8dbe1dac39f861705563d9411688e506c223fc0cf42ab8dbe1dac39f89350672301c19e8361072624fa116ccd919ce14e20fbc0a30c2e1b7c3b884c900e607dc155822d055b3ddc12942ab8dbe1dac39f81ff1fae2e04235422d938a08b44da41f78dbe1dc426482ab067207dc50d42ab952e28dc116c21b04a5087e1c88b1683ef275433589e682eb15c40fe81ff0d2d044618d8370821b0dcc1a084308177345469982311825024e0ff825280e701cc28383ca80e70bfc1e580bb055601cc049810d014618bc2dc807905de0c7c22a409385560f2c2ca810d00e60114051862f012608b410f86090bf6149c18f81f706120acc0884093879601cc31782ab008a18441d680931b4205d43bc42ab87961b2c480911f00e60114308862f02eb17ec17c414b829e05d2086c2ff09ba39e403980450c2218bc1e58595021a08b4293831f05590446153827e821b0bfc1e580730c5e0aac26e8045075a2ffc6d087791b4217ec2ca8611063e0af410f82dd0222052c086421f843e11ba050c0e901410aae15582fe879701cc1fa43858656294a1a3c05d11910bfe0398cc485f3053c15ec31f08b10ab6237862d08b204440df82a7021b431c13f410b88ea431417c82ff112101ce02283cb00e6148c821838519523684323863f073e0ea431585230c222ffc419880d021a042c3a2819a80e701cc1d48d31079507ce303870b18ed01ce1e580a300e60e6c0f982b3118e0d1c1e58073073607cc46382b3014607de31b87710cce0ab20f9c073008a07dc1ab859503e609fa0fbc3cb00e616540fb8375059a0acc051834706ea01cc2ca80a3079607dc16686370ee2199c15982ad855a174415e832d233e28546b642bda0d6094a156c6370ed23c643b886670ed6194422d90bf057a0cb42688a9283ef184415690b080e70f2c02280a303ee14441b7868b00e616344679037224603545b587ef020e29b2288c3cb0146205c039443188621d42039d09f00e511ae19c8a2083ef0dd415983cb008a028c235909f03ee0d1e30b82ef00f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c34bc44b07fa1a0234ad01f085d08fe73f8ebf010e3adc0fc85c71d7900ee0408eb31d7600ec75d8eb5011a39fc07c8eab00e23adc11f8ea7051207e4154c5cd1d7908fe07c80f7019231cc1398256814f1c1475f403b81f23aac75b84230d2a39fc0388eb708461c4c387901f0076346c01f403b81f23aac065828f05123afc75380a707c200ec15440a781f23aac1448ea7051e3afc07b80a70eb231ca040cebb010208fc5c68eb487d7062c73d423f9d6e108c35087130e2241945139045047e3aac07c80fb1c6e39fc6fe80410f521aac34b423f9d6e0a341448eaf047e38dc1f58eb111821ab61e78dfc87d70fac35d84cf030e220c73d423f9d4e03dc6fe8ebd047e3a4c1398f568d433adc070844b080238dc07c86951d55020675b8ebb0846020471b80f701f23aac24f8dfd1cfe3adc070800302ca1a5e352848f1d71000e03587130e1e419401f800311cd127e34a8eb681033adc75d842301c2021c0408e7300da06d424f4081810239fa34ac5b31d79020675d81ab010e3adc21180e10102127e2a3870f0896052e1fe84010d0902060618d211a4601ac6fe80fb07a20f3c0408eb90a1a1e8c0b18b8521120f0424f84971cae3d240a588728cd319a472b468587e63ad2334c187031604ee09d8e7a8cc3123435240ed8e1e1ac407684ff03b20afc65d465d98fe31f43244657815a2eaa227c303023e113c5538fb48c3718042ca83a706d905de0bb81808ba73cc47c3453f8ba62cd2231c1cb08c50f1e29b853f078d182e57f8f008ba70cb455145bf931e08b408f45b7803e2af218cc62f005e003c18c45ab8b560fb22dac7791981157635a9007035914e62be811f060600bc8074509841211dc68a4505904a081a23bc477181a07fc4e5449d81463c7a23bcc0d143d118e258850888bf0f34430442b83ea03fa16fc34d05bd0bc60518d948587028c835427b8a0a239a0cfc5fb0c12067c8974251834206740848854844725ec52d81fb13e9088611184a28337118c60e412f845a18ac02d40a580ce0184145405b814a164402d84e10c2604bc31b876b0e7e066c1c890ff05e1066e29c8c27012504be27084ad0f5d0296110852f041203fc1fa405b825a04bc110822d0c2614bc3178d3108ee029418f805b217a1f3c10588130b8a08b42a48ea1033623e4161419b9e023bdc2158ec919f20774129833904a1016e317852f045a08846988477014a0c7c309812f09c2361c3e7855d041609ec0978f410186016a052c12d025e184c0cd85b70b6a02920cdc12d0c2603fc5f190bd033509ee7068ea104763b4a052c0ff17c608240cd827b0cae44140528c4a844305d4110877b0b1e1a840b48f550bbd08862c784e10c26180c3058ffd17da08b422f8221195e314432e4499879218a436a4495892a12747a444938932124c7a44149880a3ce40a44587883e0ffc342458381b2031c16c442d9d6610b475d457d8606168422743099e82026c7c283088a4b2bfc0b4451b875a0e7c28d87ee83e70ea40f9836c8a3f184430386010a4a052e316880d029600f228dc14f09162294113450990121cd47b3448b8c5a122a106c50901bd04561718114830718440c1845d0f7612f47c4873d1e92083228cc59920b1145e3e3814107220f7c38e44ef83fe427217cc1ff138907f60fe82f8896707f40ff889e89170b8c89a4259897a09641f8c12f075631da1d9ca9f14a20cec4b9436386c6272c1978a5086c70ce434a43618e4e391c76782651dbd0cfe0f886ac85e7309c12942d19bbe094a08ac46502290b0e15390df0611096612c87a4845b003c00f40a989c602a46d641bf90d60ce4116411996620cbc510400f8146003c36481188227044c1b18e8f178d066e13d87a6801f0d8408c800f10de02b4271819d0212165c870841a82eb163c7ae400f801e0b3c38c81750682409a0bac19b001e1c6416781bf02ea1dac36f41758a5e1cfc0ba8b80837f18dc2ce848a801f0d8408c862f07fa138c2c7818706360dcc1bb8fa309b2219c56c81c3037606fc79d882d1aee41ec09980370c920fc46688d3b1b0232c46498bfd1aea348414880eb001d087e16884b3096a29d20cdc2f306c1046607f81f506c2066c256821f023236542f086330ed60efc19f913e8233087c0cd84ef0766046416143b38336146c1b0421f876603fa0cdc0ff03ea13bc0cd86370ed61cfc5c08517065a2c141b08b23043e2cda13dc03b1b79066e28b852f01fe0d8426e8825041607d426886370ed60efc08b872f033609ec7d786f70c5e0d8407f852f09a2137418d912704ea0dda28bc0ff072f07d41cb42c38c5e26541614511903a200458445078ee6150c3b886670ed616bc3ab83368a0343d466d819a89df18bc2978c9b09a3082407f44758c5e14bc4354361803e028c17a86df0ee20d842cb8d5d01ae252c1b084738b2e1152235c94d151229f454984af086328345db818910110d86051843106c211ac30d834f03ea3c9419d8515131511ae19d8950886315f42184469868230f21b0c0a306c20cec218c34f076707d430b83b2872f3c8c12943618c2e0d3c0fa80a30dbe3c943b585150e7e1b5c129895d0a723db416e8391022e0d144c94347868e0a2a1a7c0ff19890c3e1c9847285ff350c5c142ef8862241a160c8bd06762252152c30f1ab1054e58e815280d3) (ReplayFast.packedGroup 6 0xb6c755407f9d6e020475984211cfe000c27b8149030e03cc01d807e81031ab40268e371cfe065c73d81a5000613dc0a481871d6e03cc0ea86b520ca00ec6908d2314763a4c20790b080f70ff420480e10895006e07181490f52006c33a8ebb08fa1472026c07b009a3ac40c380031bfa13dc75b8ebd008301040718149002a1ea41fe84010cee3ad42408681149a107475f85c708a101ee73f8eb700060134758807b0076061c27b8149079e3acc210807f800a18e47394005834e175400286b0809b013403dc0e51cfd013603d8e73030e0a2402681490076005431c8dfc80f701340c3807f0dfe19fc03d809f1d660ff4201868480ff061c00184f7029211f42ea8e7e80f71e5475b40158f52038c3734009850e037a001ceb7000602042d88eb8800701ec75880811d723adc0a4803b1cfe03cc00183cf0c723acc75e8e73084200540d38287000a1ac43878cb711f616cc1b285c519e63aaa002cfd90e120ee400c906280073adc73f80031d7601ec758806501023ae46fe8005001201fc71b400981e6052401d808f200a109c1fe84091d6a023420f844b0e261c448328a270d5628ec0048e9307da28441398bf71d561af40768eae800b37f475b8e7f00063aec03d8eb101023ae40a48187003638dc0cb8e7b034a1acc002855d1ce5006e079814900821ea43389045013e1b441fe823e800b000c75d808109360f6a001c47f000639cc083807b093d000e00181871d6e020475c8149036a0ad46fe82790e12418c73f800500350ad6040813d09ca01ec15a8eb08007000c73f42b5879e128a13cc1491d7a03bc21184f90e1e1c84228857f0971000e04084e500f63ac4032847f0292000c7398d7b094639ec1e78279035901fe23f81491af60fac449400383563adc079842301023ae427c807b1d62052401d86391bfa01ac0018673089617141fe873b1c6e021c02087a900fe19bc1b282b9007d000e0d580f302921c4c38a800320ca11f43d48a3b09d238dc15a8e9314223aaa03dc07b098e37f203dc081072201ec1ee42d99bfa052401d8d2320ca194a040ceb7007616ac04082d888f300ec1fe8405084e38da040c14908f23ac454e867508fa39fc07981870dd238dc0cb8e7b034a075427e80811d7511e673f865f08f239ca32fc3cd1d660f4c2f88dfc8ca71ea471b8df30c7b37d4207810484f337f40a4803b1a463d2c33a87a91c6e37cc6fa900504f204122b7c64d1d750b6623f813485730a1c15c82d91d5511fe25e863d0d92194c1d48ebd1d723adc0a4847f208e39fc27f8909121615bc488447f897a1b2423f86539d723adc0a48eb107aa0fcc75a83ff11e216c627f8e7e8b571a3c6fe45778aee247448b45778ade1a7a263c03b0d1d127e8708eb08913131c09a4149829239fa23fc03b043911e608384788143097c050407980f218f4329445380f2194a216c0e91de2027a135c7171cf5052601d826b1bfa052473981550d1e395a154c03b1e81058e202847e82933af40a4826b1bfa058c1548eb682c709ac6fe803b1d72058c31c8e56855303cc0dc848f07a612347598eb11d7610b43ca84fd203e1c4c2d9867308963aac2e383ff1d7e077c75a414984d637f41548e5702c63ae41e98eb11cf6395c0c4848d1d760f4475b842d01e613f40a481471c6d0aa61358dfd007618e2135c07b02ca1a9475c848f04d50a262028eb684d70a2403d81651d7219840b08e570d4a041c1358e37097a41da135ce7b085a3acc0c5826a851301ec0b28eb90cc210b40b08e570d4a06e46218e370512061c38b42899d6609ae08384791d621afc37d90450d763ada0a4c40504d61aea09dc3d11d6503de20083831d69020624480811d6501fe27f816520ce1aaa01dc03b00fd03b60b2806b035215dc076403b807639fa070c41f1d69012e6908d230c9100ee0708dfd0082012c75c803b1d6e1aac338904501ee3ac4144814881ef03846fe804b1d7201043558671208a3adc06384050d7632b433440e1818e03dc71b8e7f01c2061c0c8818b0276395a070c0f71c6e3adc24f8eb1080a012c75c8e7f09fe03ec75580e10d761a0c24082a908a5127e24f85a3879e3aca24fc0f71c6e012c75c803b1d6e127c75882891d6e108473f804b1d720c9c3898711203e41142d180090771168e07b8e37029239fa24fce7f01ee38dc75b8405064e1c4c07cd01f0f29012e75b80e100963acc07c8e37093e03ec7558e7f0b463ac4202804d1d7a173432f8711208a05222d1c3d3093f012c759803b1cfe37f40408eb685130ff4200823f8c9a3ad20a4c0e1018e32b4334809e81f303dc07c8dfd162a3aaa040c48d0be239ca03fce3701ee03e46f9404b891200ee75b8ebb007613f473f403b9d760204759803b1c6e39fc04380711d6e108c07081ab009607e481181491bfa03ec1548eaa809701fc75b84230b4637f407d8eab05123a9c24f87130e22407c822804b0f1e3ad2025ceb7047e012c43b8e92847f0ff4202823e8b4701fc75b842301c20524389844b07fa10042028eb5047f29347584149808201ec75b901f20ca1ea435586a502c23ae472b81070f2a11e4758407f80e23adc21180e11d7e39fc0a48eb506fe1004225807f0e261c4434a8a270b55052675f8e7f00e23adc11f81490ce61c4c2d8869482933adc21180e10196168c0a48eb10d2a)) (q (ReplayFast.packedGroup 6 0xdf40018e5708da01440a4902321d61d042cf86f320761ac41cc83fd080638dc02a871f196a061c12f80810d4e3aac00b8b13082a3a9a00dc06b01d63fcc023401980223ae475d80091d6a000c72b814900763adc04180f309fe38dc04786bd1d7e00646fe804300821aac7fb8eb10cde19dc2e580610d8e1204755807b01662c4c16d825f1d4e3a4c0ee84148033004475c8eb700763aec0418e37011e1af475f80f300323acc0048eb506fe3af42e38785203e1c4c47d40198076023c35e8ebf0386002475a843901be1fac1508ea71d56172c0e9803e80233aec0088eb300123ad40018e57091a1e3c00c8e728023002475a8149079a3ac41be8eb701e60ffc1e88dfd1d7a2a7464e8677090215ec42840098006395c73f8009009238da004c0111cfe000c72b814900763adc0798c3b01b610d475d8009035613f40ea8187031202c40be8e7a80333d34392400980323ac400481490d6a419454e8dfd0276006475880f90d6900660018e57018a006471b40098036012c004803f879e3ac2004c05d030e002473d803f1d7606c40018e5702063ae475b843f1cfd017604b8e370036015401f8ebb001239ec75c80031cae052401d80b108123adc75884f908da12dc0018e570206052439186930d4e062473f404b812e38dc00d80551d72000c72b803b1d66012c05883fd08123adc75887950dde1852025c03f1d763ae475980031cae002473d8103012e38dc0a4818700ba0314758401b807e3aec1ef801b1d6d00fe83880971c6e0046206840b009500260048ebb0022061c65c80391e8d004675b8eb9012e38dc0048ebb086a1a1c75880031cae05247c88e7302021a9c3488fd90f2a2e3475940099d6e025c71b8eb907be000c72b814909f2028473f81ab013e03cc0ea86b50d621ae4803848102b239cc0dc80091d621024339807907c1002607984f9029206ac0ea86b909021ad42cf86b1012a0f7c0018e570076152c339800b002201e4004803e81433adc04b8e37030e0f7c00d871f081640c42cb804a803737f4077801a813f13ec0018e5702920de41c183891d623acc23680b8812f000c72b8019832a0062041c0031cae01260c8801880373ae475a80031cae37f402181491d6e13e421188e71fee19bc33b8fd90902112c1fe80790092006a03ccfd91d6a10cc21b8eb31d7e168421740499d723adc27c8dfd084605240018e570086239c33b84810d2d006e758879d07e63aca00cc0791bfa00640018e571d6e01240a4801507fa100475a838320ba006a03cc0190006395c03c81011ce6040c73d81b901c23adc024803b1d7a0f4c73f8eb909fe020c2e385cd1d7e3aac0ef82a31d6a028416b40839d6e00640018e57079e3acc21083d31d7239fc02480e301ee10b203cc08300f20f6c0018e570092052404b807901da37f203cc019079e3adc00c80831d72025c0018e570092052404f83fd00f204ac34c84830c9a3aec27c84b680f33adc0708083012e00641c1809f07fa01e475e80e50b8e029a072ceb71d66108407480031cae01240a484510e261adc388407988ce3ae427b844300f1027e75b8eb301063ae407480031cae012404f868309020c9c73f4097803205240018e5700923adc75a8401002a37f431385a2810703946fe8eb701d2000c72b8049012e052413d80830cb503961e980199d6e3ac40a486e91bfa000c72b80191d7204ec35d80f90cf9006635d867d0b3e03a423686a70032058a070ceb701d2000c72b80490292038475c80e51d6211b435d81630cfa006410b40e58b8a3adc0018e570092039475a8401083e10b2072c0e50d5a000c72b8049029203b6610801481cb03842e28eb70006395c0248eb3084210b41fe84011d6a0e0c82e8eb71d66108475c85c5029200ec75d84f91fee08746fe40e38842000c72b8049085a100475a83fd01d2052427f88fb0e2a11f40ea81ab20ba3aea070c0e10276171475b80031cae012421080e31d62101421640e387a603862e28eb70006395c02481491bfa1ba475887a9002a19dc1fe840109023ad42b786731cfd006e75d8e7f0006395c0c884fd0035020e338869302510206078869c80bb1e7439586a6809b000c72b8149038206f47398e7f1cf606242ea4041953a43e42c340038006013402e80411d62020473981071d6e11e46118ceb1bfa038407140819d6e131c6fe8081021239ec0208eb102922a7433787090359020602680811cf6020c6fe80570261020e73f80411d62017475c804d000613dc0a480470cea11f439b80831c6d038e09c8e368103020402e850d00050206020805d009a000c0bf88290269011e02386aa8083010402e84c707b501063568eb7010238dc020814b01c305243d48677090219d423e80e3009a000c27b844b08463aec65c8e7b0e6e39fa040c04d02923adc1e78dfd01de0204389906514763a4c5088df28083010403fc07f1c6d02060268eb70076109c00184f701de01ea03fc03b1a460f3c75e863d219101060848e7b000613dc1e78dfd1d7a3adc020818b1cfd01760018489009b000c27b8149030e013471b805d032e39fc73d81a500fe3ac475b80f303aa1ad48328a9d055237f203fc04d1c6e39fc0cb8e7b034a02240c3800309ee052475b80f303aa1ad435c906509020204759807108421aa403f8dfd147601ec22882b71d26) (q (ReplayFast.packedGroup 6 0x4e0df8fe2800f004c00380031ec60d44017853f0a9e15343d88009026618b400c86111be608e47048e0f078a005428d8f330a5232941ee40158c5a079c2e48f488027001c00c80091be643740098007001237cc706813306a200643d8800300de122c31686111d92022c14880170b8a16344808183141e04147458e651df2390c57b8161032207e400a8eff0a66125428d401780260024099862d0032184400b81e903ce3d24248849707b5005e3d8800709160d4400c8017040a147c04c4017800e0d443d8851b1dde004c00180091be60064103901900c63ccc3dd8e651e021ca42368efb091e011c47b4013800e000c0048e0d046a0d4400c87b1091618b47b187d1061a026429482e1035e081c32380630a0a39e429c8e64800f1ec430880070a4600640f1844d001204cc87383c90cd9001e00c8d25169e033c0f1851b0ebe2db4003836d0b2a0dc41fa4007803234945a780cf01b2078c3af8b7916da3d8c29d912f0a3e053c02f8063040a1eec00d8007005e14fc2ba80171552248c5148123002639741328e5e800f390c7748ed31d9239946048417030e001c7c38e7c80373e3c2ec40198012006c81b911f207216341d68019006237d406a814f04f900c600d911f0a4e40e400480310ad23e3c2ee40319ec61214039801b207214fc88f86010c0e002430883b50062033c06888850b86169c1d740318036447c81b83ad0ef23d8c00d9039223e181c3008611076a182400c85fb029e440418840198012006c88f8527207208a400c8df4803712140398f6306c63d8c24280730012080c6d085950a4611bc005c7270b720eba004c7b1003600e41d683d3079e002c7b18611043a03ec18d831f00620024323850f06ea3e9c1104039801612146378f6300e60d8a00dc01b001612140398f630072010c1ae904318de149c7c78cd521fa0dc401d40438072051c00d800b090a01cc7b183ad07a6087407d8da707de010c32383770a1e0aec7688e991d8e09a471c404387c632a45f4851f045100e60a3800b090a01cc7b1800300723d0410e83690c8e39e402b8251023e39541198e64807303ec5c2401b801640dc1d680391e81002e02c8ab10016016400d88cf1e81006e005801b007303ec40b401b8016006c02c8779013200e4366881680733ec400540118c32028c11786328017006c02c8f4101861de4021836d0c8e39e431f80990192095c2da809b06a2032c2de807d028e3d8c308804d00920f5428783c107e600f424982510016028c47f801080171c9c01c800b1e210126026801b00b23d04061877900860db43238e790132032412b85b501360d4406585bd00fa051c7b183d10982283c0d0804b0e4e00e40248f1080731c9c17b83610072226c0288b710886072c491404b8146012c02a80a306da191c0d0857d1cd2154c72d40559e063c247238edf1d9e098c33c404d803601647a080c30ef2026404d835111ed010e00d80591e82030c3bc8099075243847a080c7028e3e1c0cc82f48037026c1a880591ec6184400d83cf07a6010c018805500ba3d0418e85c10099017602c83cf07a600c400f853e80ab184402c801b079e0f4c0188f6300fa30a2028c575136500c6018803718a90136023800280973b0478885531e090126761854f1e0d011e3ed84868087006c29e8142807315d45c8401b8136006c245803906a201647b181471e82032c1eb83e100fa026c1bb8041828e007c01fc53f000630ac10c8ad080771c9c15d8ed4803700e4018809b00b20064316814f101a0c440a3807d006e0a9c72c873c80333d8c18d40178aea2eba008c50d0225002e051853f0aea1a6a004c36907c60eb410e80c30ef1001649f832d12c5000e73f80051d6e13f407980091d6a10a40018e570292002c75980111d6201441be83ff0082112c6fe871307a21bcc2ab8eb88023002c759808300fd002e0418e37000a3adc27e80f30356002475a814900760dfc0088eb100163ae460d86ff203e11f438980470d6500460048eb506fe001475b84fd01e610a41ff844b0e26407c60d400b810638dc0028eb709fa03cc0d5814900760f4c16c86b50e26011c0ea400580123ad4002841f1d6d001600b8ebf00323abc0d480111d723aec0048eb5011a000c72b803b000a37f402180eb0d56012433a897108fa2a6402a804c800b000c72b8ebb002e3afc01d80191d5e006c005804b12e22a640de8e7b0312040c0e08e730352004475c81491d6e13fc21f80050b463ac2005c0111d72002475a80031cae01b400580711ce63acc75b83cf1d6211b41ff803e80973aec00b8ebf087a006475781a900223ae40048eb5011a000c72b81490076151c35880831c6e023c02581891cf606f406f82a31d560dac0ec805589fe3ada025c1a900123ad404685470d6205243598eb6802f005c0418e36809301ac024401780323abc14d81a900223ae40048eb5011a000c72b80171bfa01ac02180eb00933fcc3554017802e3ac400c8eaf0536004475c83cf1d6601c475b81a900123ad40468149007603cc27f8c6d0d521204023c18700f61cea00bc0111d72002475a80031cae11b400b806d001639cc01f83ff1d6d00fe0048eb506fa000c72b805102920e6437a824d0256061c0c4826a802f004475c80191d5e005c00dc0f31d6d005e0048eb5011a06a414d801b1bfa) (ReplayFast.packedGroup 6 0x1fe2bb891b122615e429f407b88ba1b5201cc25301462e02018cf63000f2384051800711b2238401c88df001202c401888dc8073238403d87691e321dc4333876b1f5200e4468879711aa23741f286170b3a405441385850f0e173c2e881b70a42098c22384410d9d01ee36f88e08073001c46c88e111ba028c01880b11dae188446d83df1a5d001e17788e10146001c36f876b0e7e1da430b807b11a20b7446984e111ba020c01c82e5016212ec073407b91c2028c003833911421b7c3b586c9015a165c003873f11a607fc1df8c1f022e1ddc39780b0807300c47b188e0806301fc07580a30dbe1da478c8007065a00c41a488d511da1d82018c0a301da001c36f87710cce03bc161903305660cb403d803111e60ca4160403181da03bc05186df0ee2199c3b48f190586185c2ce864f06ce40542e784f90072001c196807b045a035c2cb803081df03b400386171b8a245201cc0a311c61e6c01c40ed800e03b419688de81db001c05186df0ed23c643b886670b3a40cc1968ca7067601ec4488f5b11dd03ae02e88a081d30afc16140e5869a187a040c1a90101038e090846281c314ac62740df80562aa2028cd4f0c823ebc2828275217606ec85c820b00a2449204ec8570139036651f879281ab12f411240cf805e1b7a063c32d0131030e04c832d016102660a98f9501320e6c54940b38682044204cc2531f2a02cc0678099151a054c7ca862f0146030c2cb83a2813302cc7ca80c705622a5404c8152818f02cc7ca80c7019f0ac454a40b3819e2a340598a95146a12a454781c502a502ce0a980cf151a16540598623183a117c7b040b3951e035453380b3146903560a980cf151a165451a85c50406035460e8a8f0452166c10c85750b723b1206ac0cf074e2a32059c0b30e95033e7ca800f1ec62a5200cc71b0ca20062064c655048502660588d63005e18ac29185950c221fc47ad8073033602640b490e6818f2a3c2aa82528187094c28a8a9508560bc205cc45d04b102ce1f28a808163291c0618b1f0166235c59180b1164a2acc0ff8d3d01721d1c00b85451ee9030e0228f63164d01160588b250166011452340b9814e213c59340a7814e02ce05080b19c062bc41cd8864814302c45938a4705620282058ca470142359c0588b25148e13848458e79022e179458f40b1802e00bc52388d70a22048c31b81531ad21dac38d837b192e17fc1c881f50f8e03fa022c62f11ae2acc5938c810ed61b5c19c89e50b2a02c4590833b12d23d6c02281f51eda048c80180168163028405980b1164902ce5938ab30432054c50082cd0ed211a408840b1956615247b18869164d029e523800f01430ccc578409f8b4215cc80740979bbe174204ac58d03e5020e5c0905080ff0ce4003407b8702001a03cc333000d00e630b86310ed23c64275876b1f521cfc5c08039017a4054851882704ce11240ee832109da1b3a02ec32d000d00c601786370ed61cfc00dc42b1701001e0038031118a006c03c88bc8063213c003c07b1ec6001c25688c5043e42b448340079ec6001c46188c50afe231430b8031116a001c461878d0c62017444f8887066a0cf402f85070fae426c45d405d918a185c00388c30c621dc4333876b0e3600c445a88b70b2a094c37c90330aaa139445d88bf0ea230741c8810a80633d8c1fe80071186231400d805d1179001e7b18031118a006c45e801f063e001a018c39b006101ee45e801b1ec6231200dc01b0c5e094c28a80a300fe230c03d86df05e21dc40fa847301fd01fe2bc862f04a6006c28a807b05e207d41d1859701fd01ee4628617055a227a03cc7df120d017e2ce825280bb22d42c98ed7074e22fc02f805d0eba094a02ec8b500ba3b5c45f861900be18c43b58fa90e3614bc31787910f1a137c27188b9116e222422b8f67218a049408e82550eca1714129844f182a0fa40f083f680bf3b5c45f84ad0d92087c26d8d351a5901762b98579117e3b5c45e4057a1b60c6a026c89d1241002600484c10a19002627880090ab213cc2c687990bbe03ec20840098b1a175c00484110099015645683391189014630d87d2809b033c06885c280971844376404988ee33da00ac4b30029011e27185970cad010e1e48629071e12f4344402b8c6a00ac021859920b20b42021c0a30dbe1da478c876b0ca2293c544804314fa1e0c5f88ca709ca28f4549804907be2e3402387431baa13740b3907a809300ac2ca8611093a0d0401690b1008f253430b804314fa2a246e088c280570b1c0238a931536010c53e88c300561fdc5374047808e028c0218a7d095e2a6c31b876b1f521cfc26b8a6f04a614545c08c2703ea0e446f3858b2041011e0218a7d095e13dc54d800f005e135c31b8a6f0ed61dcc38d86511f52150c02380490722094c28a87190b1611aa024c04314fa12bc54d800f005e134a023c04314fa12bc54d800f005e0e5a021c94b00861f7c54d4043808e003c01780431526230c25a86370ed61cfc698839105e5011e0218a9314c2230c0e884b508ea18dc3b985430a06139469883b7072230cc550404385aa2a6c42b83910c2e00ee12980a315b500e62ce8cc88063227c19788b080371b84459401988ae05c200bc17b1611004e009801704120c7c7504017a042088c15f8fe300264084602906b0125005645581fb1179)))) (q (q (ReplayFast.packedGroup 6 0x1fc22980fd01b215b429f4033823e00bc2df402780aa01e41cd88ea804700cc011802706ca007c03180428067010c011802706ca007c0308023004e0d9400f8065004e0d9401f804d0f1202340458041006616642c440338046009c1b2801f207233d401990dd0bb90136046808b1a9100ce01180a3011a022c5c68eca804f008c01380330c2e008a019c6330146008a013c027009a1dac7d48033008101363b5865101120234026832d004618bc06f80090ed60cb404c8651011202343bf87ec809b20c400480b10efe2052013c04d00ba1dac0428023001e2204011800f00f6097c3b580851a7e094c3088027010e42c43e040878ed616bc046808710f2101c3e08f5b10a501ee3b5807b010b3ea4695407b821e1f52019c7550085009e019802680bb01943b5865100f6017443c407b8ca23502032c023011a022c3a780ce809b0134424808d011601943b58fa90f0e211a032c023019e007c011404d8046007c02680091086008c42380638eaa01863a9876d019d0136030804d108607fc3f1404d83ea01343db802300e61f8c7ad81fb0f95018641f8023108e028c031884300c21dac328858d009a1edc0428089011a07cc41c874310750186030879e80c72e042f6875480c3008c25a8f2d0c6e00bc405405d81120234436874309aa21742728766809b0cec3f1404381a620aa020c821065a1fca01fc849065620c2019c08d010e022c2b5803f185a00cc61f403f8ad63ebc056803f054e097401680dd187500fe2b58f91011a022c6478d450cca297c6a540339f32174a013cd4f0ad5008e7b18803065a20d2010c22d06720d4a005c00b00420edc10a838f008605340d184f4804300847b1800b004e00cc00783b2804300842658f630016009c019800f00460ea439385b90636182a019c0270736008c1d484bd08ba00cc84a82a4806716e40138f6300460ea401086c90016184c23d803306362bfc780872704ee03fa01ad0f7050900ce0138f63001630a2013cf631f16002c00f4023806a0d140118063097a34c4364800b08ba009c62e810700660fcc06b4033862a0c7442b8d31097a1b2401980d51a4a0c5418e86c9008100d625e8fd10046002c18d88cb07b900ce0af831d003e01340808e848047002c01f83150016035480986470d920d14698803510be0a0c127803f097a009c01983f320ba0f840a28023094500ce42f834f006500fe01a8345097a0b2c34783dc806b404c3238d310d92002c06a84bd04fe0a14127871f1fa22432019c317007d008e0658638804312f400586c90c82404c805802d06b63f4426c85f908ba181430083071f12126403d90fb079e1d84292400b88ba18b4030804b00161b2425e8021073a008c3008307077600b43168033094a129c21c81c301a21962019c0670c5a053c06682fb0611008e005861300c2012c010862d08ba2cfa010d013068a34c43208063185e131425e845d194602d2005c04b00c218b422e86130042002c019808f006a2164306400b8042008c698839d08ba0fc402e812d001601943168613007a02745bc81ed063e18fc6618132813b002c03280610c5a42a40118d310016019403081510c5a0c7c86990f3218e0874639402380ba12f422e809d064a321c011409d80ba1b24316845d0c26191c32080a480bb12f4364804b00c218b422e8613211601741a28413212a191c32083ab02060a6444b80aa801712f4364804b00c218b422e861300420274617800b2116017484a86470155002e22e862d013a00840258061185e00d426280b903de12f40058311094e1b741ac83c501a342b427a400b8c260274316806108ba00840258c2f006a131405c81f10b4a07bc27080651f22433c31c86c901fe002a04ec4bd0d920184316845d0c7e18043208299060e0c94643900b004600b40968db506b20d5c106907d0c720332010c4bd0d920184316845d0c2602d41e483b7029e0084300830720e22334016809d1f0a18e2010c4bd08ba02d40a786c900c218b430989190f9e03e401080b907f2321c32380a4804312f422e80b502a2053c1db802101a204c484f84f481f3422c1a2864707560a6401e40cd813a0e0c3fa40a5814a0d1a04ec1331f4e00b2025c061020a30bc22e804b00ca18b430987bb075212f45fa8d3102121b8c83e809d019a067c1ba80f882130ea469887bb0d9201840828c2f0a4e16541a341058c8239e2011c023026102ae2968701014b009419f4065897e18b47b0406180ca018417182e1097a0d1469881110261019603082e305c2019426f8597226e02ac665803d02620e24386406580c20b8c170845d0156332c0988109186d018603082e105c6316c1d482e105c6018434581310216422a030c2e1015601940338061014a044432384bf03420412055c45d0b2e02ac1c580630515044622e8c870c8e138405287b507ce0d1a085c64704160a62084c2e305da43547c34105869e0eca02ec39d0689001e02e80068207008c08a862d08ca053c50c84a48047008c01b810315aa04d2081ca03026a0e941a78fd1076504060e481cc81f3148c2938205063e147a070c3ad073e203430883c90a4603842b240f7801e0b22079cc6318ca1922078c1e3154903be09a80ed828e0942075c38d0bce0c3a073c1ff07260ba436c86db09860f1a06bd05d0945020e19d832d12d9) (q (ReplayFast.packedGroup 6 0x3bc3218013006e0a1400186110c1e015a001c599006613943c180030c1e0092019c0330c26009c32280ec806f051c0134033809200dc01380130c8a190c01f84ad07a2177c5aa813d0066317c6298c7918e2197427e82370b9a00bc04c877515c100ce308860f0c2600cc6b980171b46026201fc003009200dc3098599002600fc02080671abe338c6e68dbf01ea108c672801701320c1409387bd01023c72033c61308da2e6400b4041809231d432286110c26190c16483190cb900fe01f8041012231a2020c0270bde17d41a1403f802618443218d5f1b7e33942ef8dcf0b9a0c645df40378c8a142a001c0270026000c01b83d1156a36140098d53004e18442f985ef0c1e2bfc2b3823d013633da01bcd7d1b0a009c00986110c1e184c2fa804110aa041c05a8ab5007d000e6c280131aa635e401b80270c22183c2e6878b07a635bc11b8003013633dc29880a317a501263098134804f009c01bc0131569009e0138013006e34740248d64806f009c01b8241046a34ca01bc02717e60124609402780261844307803715fe2de46098d650126004c308864303c6009a01bc09700ee01d4308855f1826371c6ec806b0476361468a806701e23fb401b8da51892365c03c8ca0812f01d404b8c1280f310140d98078812f01dc03a83d900ce024e11d8d1480ef01d40098d6480eb01d430780130636436418f4075802601d46a9406780ce261203ac2411816004c32286110c8608f45f781e3130a03c4104806708362f746678c0303d61014017801c80cb18442f985ef0c1e158457f4049802608e411b8bf8806f004c308864303c60bf40f58027999e0822012c02f06350076308860f1651005638180648027004c01b802480270054307801305fa00746748ca1000e1914321815b02aa304c859865c803b005400982fd0c22183c0178007004e00741048477198e32240ad815517de42cc62b40278c1e0054308802f10d60cb43ee4013804a005400986450c2217cc30786130c8636140178027003a0b2c435887f079240fc003812301e604d479d8bd700ee050407785fc804f184430782090091005630880750412009c250860f063633dc00a8093004a17cc396903480eb00942f9807518ce40d203ac07501b6183c18d800701272ff466886450c8605840ad80f30182324a03ac01305960b14481860f0636001c5fe837319a21bac0ad8c92806f17cc81a40278c220074104860f004e361467b80a308ed009e307831a802700dc0098027003a190c01285f30542303c0c69034806f004c30783170b6e35aa013c0270c1e0c5c308820919ee088c5e790a5069635aa009c013004f33342c140138bde17dc307801305420a7c86940138026007488a911d19da184410486450c1e00da009c0250c22183c0098c0f19e6097c2a4860f0c260f2418f8e9b0c7633446bc8d71084219e42f883bd1ade324c37d814f208a438439c900c804b0094308860f15fe009c012807480f71844307850880eb183c2dc87271bb1009e0128611014616e46ec802721ba345403a807b0b4e024a03dc5a700f501d605185b91bb2184403a8097179501d605190dd1a2a091c30985b91bb21ca415986450c8608b4067876b0e7e3ea40498c27173e1d241c880a707be22a420c4027804a184c05185b91bb21ca415986111a9a009c03a825317962f5419c86170dbe28843b582dd06762e244d6816f15ca1f1a03ac61100ea025e2ce8bcc80eb184c39480a30c1e08b4067876b0ee21cfc3338b9f014e02ac03a809701bd02ae0518581045a033c3b5873f0a6a07d461383911f52162c81483390495029e1618b8a80eb167440840278b4e184403d802708ae01d203dc5a117a101d61298619014608b428980cf0ed20fec1728f24804f16845dd40258f62009c321802500ea01ec7ea8cec80f720640538b5480eb184c01380fb0c72007432286110c1e190c104807507a6051c7ea908705a6134423b81a11a2a00cc62b4075804a009c07d807480af11dc62b4025804e1914308860f0c26190c012882d028e03cc12880331b09009600e807b1f7200942f785f70c1e015a03dc60f02a20c6c5394027804e01ea053c43b17b501ee307801d0c8a1844104803795ea3a6c18f8015044633440ad816503a2324c6be8571091a142a013c60f0c22007410480250b8a17bc2fb8037014e14fc013847717de33bc67b806b06de331c1888cfb02ca0a5c686848d091e3444681807b0a9e371a053c01d004a00dc00e8611005e082401280ba806f183c308820906362ff467b82310005009600e80a716da0a7c30886130456089c0128037026e02ac5f78bfd002a0bf45f28be117d502ae00e80b9005e02aa05cc01d0c22183c23b802719ee315c0b0815705fa3212055c6111b0a345417e83130029029e33d8cd4814b12c428b409da10200aa047c301011e031c053408f860200bc6d984d7010b02141998192811b2bf41968a6481172c041968a68810f021c001408987363312030c0f508460182043c8f70432270a040c1a9051a020423e8062810b0e14520407f81c23072011c023066d01ee01181f880f3008c361406580464592031c0230d450186011868c80bb008c3314041808235f202ac39303fe039c2f485eb0a6e3cd4187404380861ffa026cf831489010e196833913c501060488c62807f) (ReplayFast.packedGroup 6 0x2400183f50f5a33147ad801f019e1dc433380a3001a02641299033010900367ad801f019e1dc433380a3065a0ccc0228aeb20664102004c003213e002400a800d1ab900564a1802a801b005484f8cc48007005c00182a480031b7c3b886c500060cec19883550dca445c2d4806300de01ac000800d0402091200bc003002e094c1968b2a802f005c00c909f01461b7c3b88667000600941968b2d00420282012c6df0ee2199c001862f01be0264010d0330049006601080a30c5e006418d810c8033000c431800301461b7c3b985430ed6005c0138bd1177a0074273801900162e8200cc003095e006417f4027803a028c36f87691e32185c0108003002e18bc0138bbf0586209c15980b2804f000c05186df0ed23c6400b8ca70b3a2cb40018bbf15c60d346e8801c8043005c0108003013a03a486040218c2e005c00f80cf0ed23c643b8866705d6000c0518b6510822d9c161902f104e405415b81b700c2013c0108354802f427c00b40218656000c3be4017805e005c0108027019d005e00f801701ee007c7b880278ed23c6401380c2805f000c431402180060c0200dc01d095e3dc43b985430ed6194438d8430801f3f9400e40038006002c00740178052132a001c22d0042005c0018085019e1dac39f802f071a178401c4003802e033c3b5871b0e7e00bc00180eb07260e3415585e105ce00ea001c02101fe008401780cf0ed61cfc00181f50795000e00b8003019e1da478c876b1f52008400d8617007201241958b43104e0c8405e404986562d0201cc0cf0ed600bc1c982dd0075006e06980cf0ed61cfc01780210035005e00b80210119005e01c8003019e1dc4333802f0c4a427c00b82bd019e1dc4333802f0006189401c909f002e0cb4021d033161900e60178021019e1dac39f834f03ea2e046cd8038800700bc067876b0e7e000c0fa804300420124155802f019e1dac39f8b8100720ccc5a04049808600bc067876b0e7e000c0fa8b812131000e0078021069e010c2c8862f0092000c18f8133028e0a747aa828480930084021852f011d010e1cd800e805b2c0c1968a6a8043003c0168021045a033c3b5802f00860efc08b886e808707fc010402d8d9200b4116802f001e165c021830307463ed2021c021045a033c3b5802f03fe0efa016c00f0736008411680cf0ed61cfc0178feb12fd00662578018804308b40678771005e003c2cb8253004211541168253001e00bc2cb83a30055008611680cf0ed61cfc01c81f51f52094c0078515005e309c1c8858b1989003e0218021003a0fd4007802f019e1dac39f8b81005a1da478c86510a5e32541988cd90092030c1968ca71ba23fbc191812f176e13ba024c02d07ea003c01780cf0ed61cfc5c081f501fe163c613839109c605743a886f1088a3d1c52f85a704de0be402d8f3a805b0fd400780cf0ed23c643b58fa905d60d94010802d0086145430b859d1fce02f441390a7036e0a4c1fd84cd0039010e0108e44805b00841fa800f019e1dac39f802f03fa2e045124029805a18fc0148285028e00b431f802904fe437c0fb4029805a012416682c5005a427c056814704e2063c0a38043030a17e430180291f2204cc1b78179095500a60c0820f03ba00740b68029099e30ec0628e490776098420e81db0492073c108837900e213f4029829500d202c2024c6410c7e0a2c7d7819c805b00b403e864106ea051c09f402d82660d94024816b005a0134320827500a20672026c3df04c201c412f81c7051a3fe40268c3b20e2076c20e8437042601742e58210809b190436480ad1f023042024c6410c7e097c1b2813f06de3fb42808177015a09cc0e380b720da34047fc85ad041e01242e285db00ba10a40eb40498c062824157843b0f85010e8388394806b139c00e40258116218c06787691e321dc433382eb014600d440f859d0c2e40bc83587830c9e13b41b3828d004900d6198832d128e00d415982c2806b02b42cb8035050a02a46938a228067165c26d80328083172c6f64003800616ea01fc003216100de091837b0bfd00ce0018648804f0b342c8845b003b3d8c00e804d003a0cac0b9402586aa013c030401d8086009400e832d004d007600e8a8a804f2a2c0518025101e2c62012c39b15120cb458d401d84a60056051880e802716342428ed7074e0e84057835e80071914013861301de000c00986430bb20054308860f003a2bfc6ec8d651b8e19742e58303213e114a00ec0030be640fa00ac0030026190c2ec8015002600746af8dcf004a005400e8dcf0006009c30885f30bde183c04d8e76803b009c30885f30c860f4c0198875003a0822019c02707a6000c01b80331bb100de001802707a20192019c027002635946e385cb017e34546d28dc700263594322864308360a14624840504da27fa00ac0030026190c2ec80150c1e373c3088aff0006004c6af8dcf004e17cc2f785630136009611e8d0c802b009401383d300063f7c00986430bb218443078aff0006004c6ec8ca11aca371c6d78da519d20a3c212806d01ea1e540d38014804b0f440134003804e1844321800300b20824399801d83ca0a02001c003004e004c32286110c1e190c01283d30bbe051c142841b00f611dc425801c804b00940488003004e004c308860f0c86343423b81470509009601386450c26))) (q (ReplayFast.packedGroup 5 0x1436f87691e32004e00e8519194d003e00180050a46000400480a3065e1c64383801313a6274400789ce802716347d58bf0800b000400180a3000a005400b80130dbe1da408c8f190ab6370c2ce89e901ca275a00bc015000a000c7ad808308b100560028001001a000c00a839b1eb6252c2aa8d5c802b028c00986df0ee21da42648f6b002a005c2aa801b05be276a00bca2513b220f44f54015814600541979073166d005636f87710992155410d887a8027004c0ba8706800b0004004800d06ca000c051807303ea3494002839b04b6005436f87691e32005c00c801f0b4e329c00e401f81460cbc55c821901910066051801913b219ac4f540198dbe1dc4264801b003222ba00dc21b1399006636f876b1f5200741f28fbc802f005c5028a21001e27f200bc32f02322c2c0078b02802b02c400a832f142d00561978bfa800b028c36f876b0ee6150c3b8866700e607d400a832d008a006c257833b006e00640028823002d006655d882f003100160518555000a2c1200cc0a30dbe1dcc2a187710cce132400b821b217e008c58240179666008c5814015814618bc36f87710cce006404c40058ee2199c4f740018012005c6b38003001200341b282eb019e1dc433387691e32005400b8001067600142c982f512963574196861b0aaa1ecc03f8082800b028c002894b20663572000c62f0146026406f82531aaa21c4257861709d6155480a902f0fb240cc161845909da112415b80011dae24fa00bc009002a033c3b88667001a000c00f8021002e009c04c40178006002400a800d003e0084067876b111600ac0fa80730ee2199c26482e71dae005a015c0cf0ed61dc433380c3004e0cb401b8030804f18bc05180df04a6370c2aa9033138a3b5c40d40218c5e033c3b886670ed6028c2ca8f5b005201cc0fa80c30042009c01580df005a1f9c03f402d8cce14641e1402b81460cb401b862500862bf2013c0cf0ed6030c3b88667003600dc012c0cf0ee2199c051862f0033037c1299033003100863178006803f002410f832d0a21006e05186250e52173c1e187fd0033155401640178e36222c23885e70bc6028c38c88f7013e15542d085cf04a601042ff4015802a0ce400a8003001a0e6c00482f507360e1c00e80c3065a27ac4f08fe513bd005600680030736002404c8253002e0cbc3e289bd05ea005400e8fe51375005e04c83650146005c00e8a43095e033c3b48f190ed6194438d82eb1ece37446539093176d005e04c839b067a006c4de4015890a30041d0873d0a4e0ec401e400d801a0024001801507ea3d6c04280c30f7e0c2c0078db2802b003404483f4801b) (q (ReplayFast.packedGroup 4 0x34011909f016200a40048f5b0026005c01285a10aea187401a875a802702c422180108017002c4278020800f048c0034009805a009a001c003002a037a001c02f003200742e280090056002c0098005000621ac08d402f803a007c0118029006602643648013014a001a00bc59500fe0712004c02d003a165406f80090132007c0118029007d00561cd801706560052004c0050a8200640048f5b005d002601585410032171400a8331001221ac023402f80120014017801301c6001a017c5410d920062016c02307360082000c0011f2500ae0008cdc804f00043254025800214fa011c0011f1500860008362803f00041d9401b80021f7200cc00114e1005e0008a62802b00045284013800229fa008c001160d003e0008b10801b000441b40098002253a002c00101a62ce2001c05f01bd000600480030002001406787691e32004c061400180060004007800d00221f2404a4011800a000c00080090d92030c012832d0672012c00889e8801f0bd400280010096000a002c0010016000c00086c900e60014692862f0636021a002c0030002423c2a8862f001a0c6c23040018006000400281c5059e003c00280090006028c36f8dc30ee2199c00a804520663b5c4ef4015814616746e18001065a2fc44da400f801e000c00480450146) (ReplayFast.packedGroup 1 0x7b1800b0042000c00f8001065a001c0074001804200242e2832d00020034015801b00aa00440238004801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38496 : (runProg 6 (evenMask 217) (s38496,get4 s38496 0) p38496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h63 h64 h76 h80 h84 h90 h93 h100 h104 h107 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4306 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z889,Z5266,Z889,Z889⟩,⟨Z1928,Z5996,Z1928,Z1928⟩,⟨(R u121 Z2958 121),Z6817,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4679 u117 117),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1126 u94 94),(R (R Z5390 u90 90) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2186,Z6168,Z2186,Z2186⟩,⟨Z3378,(R (R Z7444 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),(R Z4866 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5536 u93 93),Z1381,Z1381⟩,⟨(R (R Z2475 u46 46) u64 64),Z6372,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,(R (R Z7768 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4988,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),Z5738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2732,(R Z6558 u28 28),Z2732,Z2732⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z4399 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R Z5303 u117 117),Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z6042 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z6891 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z270,(R (R Z4770 u76 76) u93 93),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5409 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2236 107),(R Z6226 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3427,(R (R Z7529 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z453,(R (R Z4899 u76 76) u117 117),Z453,Z453⟩,⟨(R u30 Z1449 30),(R Z5567 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2525 57),(R Z6410 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3725⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5037,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1744,(R Z5775 u117 117),Z1744,Z1744⟩,⟨(R u63 Z2830 63),(R Z6612 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4445,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z989 20),(R (R Z5329 u90 90) u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2033,(R Z6082 u104 104),Z2033,Z2033⟩,⟨(R u126 Z3198 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1201 20),Z5433,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6284,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3503,(R (R Z7625 u104 104) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z514,(R Z4942 u90 90),Z514,Z514⟩,⟨Z1553,(R Z5604 u117 117),Z1553,Z1553⟩,⟨(R Z2608 u116 116),Z6464,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3778⟩,⟨⟨(R u71 Z749 71),(R Z5201 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5841,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R Z2876 u127 127),(R Z6676 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4584,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5349 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6128,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3324,(R Z7128 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z334,(R (R Z4824 u76 76) u93 93),Z334,Z334⟩,⟨(R u121 Z1276 121),Z5491,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),(R (R Z6332 u80 80) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,(R Z7734 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z557,(R Z4966 u93 93),Z557,Z557⟩,⟨(R Z1604 u127 127),Z5636,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2660 u116 116),Z6520,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩,⟨⟨(R u1 Z828 1),(R Z5225 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1876,Z5958,Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z6745,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4316 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5275,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z6841 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4735 u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5394 u90 90) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2220 107),Z6178,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3385,(R (R Z7450 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),(R Z4883 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5544 u93 93),Z1389,Z1389⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6382 u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3666,(R Z7832 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z653,Z5007,Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z5743 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6568 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4406 u93 93) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),Z5310,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z6050,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6895,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z291,(R Z4777 u76 76),Z291,Z291⟩,⟨(R u71 Z1171 71),(R Z5415 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2240 107),Z6240,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3443,(R Z7576 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z461,(R Z4923 u93 93),Z461,Z461⟩,⟨Z1461,(R Z5572 u93 93),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6424,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩,⟨⟨(R u7 Z713 7),(R Z5043 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1752 100),Z5780,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2837,Z6632,Z2837,Z2837⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4459,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R (R Z5334 u90 90) u93 93),Z1027,Z1027⟩,⟨Z2050,(R Z6094 u116 116),Z2050,Z2050⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7043 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4800 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z5438,Z1217,Z1217⟩,⟨(R u100 Z2282 100),(R Z6296 u80 80),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3519,(R (R Z7650 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z519 u43 43),(R Z4947 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1558,Z5612,Z1558,Z1558⟩,⟨Z2613,Z6480,Z2613,Z2613⟩,Z3784⟩,⟨⟨Z770,(R Z5205 u90 90),Z770,Z770⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5850,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2885,(R (R Z6684 u104 104) u116 116),Z2885,Z2885⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z4632 u109 109),Z88,Z88⟩,⟨Z1082,(R Z5367 u90 90),Z1082,Z1082⟩,⟨Z2140,Z6138,Z2140,Z2140⟩,⟨Z3337,(R Z7156 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),(R Z4835 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5503 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2405,(R (R Z6342 u80 80) u116 116),Z2405,Z2405⟩,⟨Z3611,(R (R Z7739 u28 28) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z605,(R Z4972 u93 93),Z605,Z605⟩,⟨(R u30 Z1609 30),(R Z5643 u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2664 u116 116),Z6532,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3858⟩,⟨⟨(R u65 Z847 65),(R Z5230 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,Z5968,Z1888,Z1888⟩,⟨(R u57 Z2946 57),(R Z6762 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4382 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5289 u109 109),Z917,Z917⟩,⟨(R Z1971 u104 104),Z6020,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6883 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4743 u76 76) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2225 107),Z6192,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3412,Z7490,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R Z4887 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R Z5549 u93 93),Z1393,Z1393⟩,⟨Z2507,Z6390,Z2507,Z2507⟩,⟨Z3690,(R (R Z7848 u104 104) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z663,Z5016,Z663,Z663⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R u126 Z2813 126),(R Z6584 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3987 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4411 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),(R Z5317 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),(R Z6062 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6899 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z295,(R (R (R Z4785 u76 76) u90 90) u93 93),Z295,Z295⟩,⟨Z1177,(R (R Z5423 u93 93) u109 109),Z1177,Z1177⟩,⟨Z2255,(R Z6254 u28 28),Z2255,Z2255⟩,⟨Z3469,(R Z7589 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4929 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5577 u93 93) u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2576,Z6440,Z2576,Z2576⟩,Z3754⟩,⟨⟨(R u7 Z720 7),(R Z5051 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R Z5818 u109 109),Z1757,Z1757⟩,⟨(R u63 Z2843 63),(R Z6648 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5338 u90 90) u93 93),Z1046,Z1046⟩,⟨(R Z2055 u36 36),Z6108,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7079 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4815 u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,Z5462,Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6310 u28 28) u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3525,(R (R Z7692 u28 28) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u107 Z538 107),Z4955,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u63 Z1569 63),(R Z5626 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2629,Z6492,Z2629,Z2629⟩,Z3803⟩,⟨⟨Z777,Z5212,Z777,Z777⟩,⟨(R u100 Z1853 100),(R Z5857 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6700,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4226⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4642 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5371 u90 90),Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6150 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3352,(R (R Z7200 u80 80) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),(R Z4852 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1359,(R Z5514 u93 93),Z1359,Z1359⟩,⟨(R u107 Z2432 107),Z6352,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3633,(R (R Z7752 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z618,(R Z4976 u93 93),Z618,Z618⟩,⟨(R (R Z1654 u94 94) u128 128),Z5710,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u20 Z2670 20),(R Z6542 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3862⟩,⟨⟨(R u65 Z854 65),Z5237,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z5976,Z1897,Z1897⟩,⟨(R u121 Z2950 121),Z6793,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4393 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),Z5296,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z259,(R (R Z4747 u76 76) u117 117),Z259,Z259⟩,⟨(R u7 Z1148 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2232 107),Z6208,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3420,(R Z7512 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z443,(R (R Z4894 u76 76) u117 117),Z443,Z443⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u57 Z2516 57),Z6400,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3707⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5031 u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1734 u36 36),Z5769,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2825,(R Z6596 u116 116),Z2825,Z2825⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4431,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z980 20),(R Z5322 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2021 71),Z6072,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6982 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1191,(R (R Z5427 u93 93) u117 117),Z1191,Z1191⟩,⟨(R (R Z2267 u36 36) u43 43),Z6268,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3475,(R Z7593 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z491 u90 90),(R Z4937 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5582 u93 93) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6452,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3762⟩,⟨⟨(R u71 Z742 71),(R Z5195 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5829 u109 109),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6664,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4568,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5345 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),Z6116,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3320,Z7104,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4820 u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),(R (R Z5484 u109 109) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2386 126),(R Z6320 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3568,(R Z7723 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z550,Z4960,Z550,Z550⟩,⟨Z1585,Z5632,Z1585,Z1585⟩,⟨Z2652,Z6508,Z2652,Z2652⟩,Z3825⟩,⟨⟨Z783,(R Z5218 u117 117),Z783,Z783⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5866,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6710 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5377 u90 90),Z1118,Z1118⟩,⟨Z2177,Z6158,Z2177,Z2177⟩,⟨Z3372,(R (R Z7255 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),(R Z4862 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5518 u93 93),Z1372,Z1372⟩,⟨Z2459,(R Z6364 u28 28),Z2459,Z2459⟩,⟨Z3642,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z625,Z4984,Z625,Z625⟩,⟨Z1659,(R Z5725 u109 109),Z1659,Z1659⟩,⟨Z2677,(R (R Z6550 u28 28) u104 104),Z2677,Z2677⟩,Z3868⟩,⟨⟨(R u20 Z868 20),Z5245,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5986,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),Z6805,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4307 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z5270,Z897,Z897⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R u121 Z2959 121),(R Z6829 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4702,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R Z5391 u90 90) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2187,Z6172,Z2187,Z2187⟩,⟨Z3380,(R (R Z7446 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4877 u76 76) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5537 u93 93),Z1384,Z1384⟩,⟨(R (R Z2477 u46 46) u64 64),Z6374,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,(R Z7817 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4989,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5739 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z6560 u28 28),Z2735,Z2735⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4401 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z5304,Z961,Z961⟩,⟨(R u7 Z1986 7),(R Z6044 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z6892,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z271,(R Z4773 u76 76),Z271,Z271⟩,⟨(R u71 Z1165 71),(R Z5410 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2237 107),(R Z6228 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3428,(R Z7555 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z456,(R Z4901 u76 76),Z456,Z456⟩,⟨(R u30 Z1450 30),(R (R Z5568 u93 93) u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2535 121),(R Z6412 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3726⟩,⟨⟨Z705,(R Z5038 u117 117),Z705,Z705⟩,⟨Z1746,Z5776,Z1746,Z1746⟩,⟨Z2832,Z6620,Z2832,Z2832⟩,(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4447,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5330 u90 90) u93 93),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2044,(R Z6084 u104 104),Z2044,Z2044⟩,⟨(R u126 Z3204 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4796 u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,(R Z5435 u109 109),Z1206,Z1206⟩,⟨(R u107 Z2274 107),(R Z6288 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3505,(R Z7626 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4944 u90 90) u109 109),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1554,Z5605,Z1554,Z1554⟩,⟨(R Z2610 u116 116),Z6468,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3780⟩,⟨⟨(R u71 Z751 71),(R Z5202 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1794 100),Z5844,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6678 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4622 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1078 30),(R Z5350 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6130 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3326,(R Z7133 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R Z4832 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5496,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2394 126),(R Z6334 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3598,(R Z7735 u28 28),Z3598,Z3598⟩⟩,⟨⟨Z559,(R Z4968 u93 93),Z559,Z559⟩,⟨(R (R Z1605 u93 93) u127 127),Z5638,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2661 u116 116),Z6524,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩,⟨⟨(R u65 Z840 65),(R (R Z5227 u93 93) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1877,Z5960,Z1877,Z1877⟩,⟨(R u57 Z2940 57),(R Z6746 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5286 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,(R Z6010 u104 104),Z1959,Z1959⟩,⟨(R u121 Z2963 121),(R Z6844 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4736 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5395 u90 90) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2221 107),Z6180,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3386,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),(R Z4884 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5546 u93 93),Z1390,Z1390⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6384 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3670,(R Z7838 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z654,(R Z5008 u117 117),Z654,Z654⟩,⟨(R u65 Z1701 65),Z5744,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6572,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4407 u93 93) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R Z5313 u90 90) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z6052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z6896 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z292,(R Z4778 u76 76),Z292,Z292⟩,⟨(R u71 Z1172 71),(R Z5418 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2241 107),Z6244,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3445,(R Z7578 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z462,Z4924,Z462,Z462⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5573 u93 93) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u121 Z2548 121),Z6428,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩,⟨⟨(R u7 Z714 7),Z5044,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1753 100),Z5781,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2838,(R Z6636 u104 104),Z2838,Z2838⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z5335 u90 90) u93 93),Z1032,Z1032⟩,⟨(R Z2052 u36 36),Z6098,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3231 63),Z7050,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4803 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z5439 u117 117),Z1222,Z1222⟩,⟨(R u100 Z2285 100),(R Z6300 u80 80),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3521,(R Z7676 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z531,(R (R Z4948 u90 90) u117 117),Z531,Z531⟩,⟨(R u63 Z1560 63),(R Z5613 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2619,Z6484,Z2619,Z2619⟩,Z3786⟩,⟨⟨Z771,(R Z5206 u90 90),Z771,Z771⟩,⟨(R u107 Z1805 107),(R Z5853 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2888,(R Z6688 u104 104),Z2888,Z2888⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4633 u109 109) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5368 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2145,Z6140,Z2145,Z2145⟩,⟨Z3339,(R Z7158 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),(R Z4836 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z5510 u93 93),Z1341,Z1341⟩,⟨(R u63 Z2409 63),(R (R Z6344 u80 80) u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3613,(R Z7742 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z606,(R Z4973 u93 93),Z606,Z606⟩,⟨Z1614,Z5644,Z1614,Z1614⟩,⟨Z2665,(R Z6534 u28 28),Z2665,Z2665⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R (R Z5231 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5970 u80 80),Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4282 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4390 u93 93) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z919 20),(R Z5290 u109 109),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1972 u104 104),(R Z6022 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6884,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4744 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5400 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2226 107),(R Z6194 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3413,(R Z7491 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z431 65),(R Z4889 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R (R Z5559 u93 93) u109 109),Z1427,Z1427⟩,⟨(R u57 Z2509 57),Z6392,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,(R Z7849 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u30 Z664 30),(R Z5017 u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1729,(R Z5763 u109 109),Z1729,Z1729⟩,⟨(R u126 Z2815 126),Z6588,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4414 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z974 20),(R (R Z5319 u90 90) u109 109),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2016 71),(R Z6064 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6900,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4786 u76 76) u90 90),Z296,Z296⟩,⟨Z1182,(R Z5424 u93 93),Z1182,Z1182⟩,⟨Z2258,(R Z6256 u28 28),Z2258,Z2258⟩,⟨Z3470,(R Z7590 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z488 u76 76),Z4930,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5578 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6442 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u7 Z722 7),Z5054,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R (R Z5819 u109 109) u117 117),Z1758,Z1758⟩,⟨Z2848,Z6652,Z2848,Z2848⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4539 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1047,(R Z5341 u90 90),Z1047,Z1047⟩,⟨(R Z2056 u36 36),(R Z6110 u80 80),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3317,(R (R Z7080 u80 80) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4816 u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5469 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6312 u28 28) u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,(R (R Z7695 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z540 u76 76),Z4956,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1571 63),(R Z5627 u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2632,(R Z6494 u28 28),Z2632,Z2632⟩,Z3805⟩,⟨⟨Z779,Z5215,Z779,Z779⟩,⟨(R u100 Z1859 100),Z5860,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6702 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4650,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z5374 u90 90) u109 109),Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6152 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),(R Z4853 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),(R Z5515 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2434 107),Z6356,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3635,(R Z7753 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z620,(R Z4977 u93 93),Z620,Z620⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5712,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2671,(R Z6544 u28 28),Z2671,Z2671⟩,Z3863⟩,⟨⟨(R u65 Z856 65),(R Z5239 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),Z5978,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2951 121),Z6795,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4394 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z5298,Z935,Z935⟩,⟨(R Z1976 u104 104),Z6032,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3022 57),Z6888,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z267,(R Z4748 u76 76),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5405 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2233 107),Z6212,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3422,(R Z7520 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z444,(R Z4895 u76 76),Z444,Z444⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5563 u93 93) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5032 u109 109) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1735 u36 36),(R Z5770 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2826,Z6600,Z2826,Z2826⟩,(R Z3997 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4439 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z982 20),(R (R Z5323 u90 90) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2022 71),Z6076,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6992 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4792 u76 76) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z1193 20),(R Z5428 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 Z2269 107),Z6272,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3491,(R Z7594 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4938 u90 90) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5584 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2593,(R Z6454 u28 28),Z2593,Z2593⟩,Z3763⟩,⟨⟨(R u71 Z745 71),(R Z5197 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1788 u36 36),(R (R Z5832 u109 109) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6668 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4573 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5346 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),Z6120,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3321,(R Z7105 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4821 u76 76) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),(R Z5485 u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2388 126),(R Z6324 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3569,(R Z7728 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z551,Z4961,Z551,Z551⟩,⟨(R (R Z1601 u93 93) u127 127),Z5633,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2655,Z6512,Z2655,Z2655⟩,Z3826⟩,⟨⟨Z811,Z5219,Z811,Z811⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5869 u117 117),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6712 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨Z141,Z4662,Z141,Z141⟩,⟨Z1121,(R (R Z5378 u90 90) u117 117),Z1121,Z1121⟩,⟨Z2180,Z6160,Z2180,Z2180⟩,⟨Z3373,(R Z7322 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z366 71),(R Z4863 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R Z5519 u93 93),Z1373,Z1373⟩,⟨Z2461,Z6366,Z2461,Z2461⟩,⟨Z3644,(R (R Z7764 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z626,Z4985,Z626,Z626⟩,⟨(R u1 Z1663 1),(R Z5727 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2679 20),(R (R Z6552 u28 28) u104 104),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3875⟩,⟨⟨(R u20 Z875 20),Z5258,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5988,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),Z6807,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4313 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z5272,Z909,Z909⟩,⟨Z1937,Z6000,Z1937,Z1937⟩,⟨(R u121 Z2960 121),(R Z6837 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z194,(R Z4716 u117 117),Z194,Z194⟩,⟨(R Z1128 u94 94),(R (R Z5392 u90 90) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2188,(R Z6174 u80 80),Z2188,Z2188⟩,⟨Z3382,(R (R Z7447 u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,(R (R Z5538 u93 93) u117 117),Z1387,Z1387⟩,⟨(R (R Z2480 u46 46) u64 64),Z6376,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3663,(R (R Z7825 u104 104) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5005,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),Z5740,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6562 u28 28) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4403 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z5307 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),Z6046,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6893,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z287,(R Z4774 u76 76),Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R Z5412 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2238 107),Z6232,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3430,(R Z7566 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z458,(R Z4921 u90 90),Z458,Z458⟩,⟨(R u30 Z1455 30),(R Z5569 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2541 121),Z6416,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3727⟩,⟨⟨(R u7 Z707 7),Z5040,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1749 100),Z5777,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u63 Z2833 63),(R Z6622 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5332 u90 90) u93 93) u109 109),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2045,Z6090,Z2045,Z2045⟩,⟨(R u126 Z3205 126),Z7012,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4797 u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z5436,Z1210,Z1210⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6292,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3512,(R Z7632 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z517 u43 43),(R Z4945 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1555,(R Z5609 u109 109),Z1555,Z1555⟩,⟨Z2611,Z6472,Z2611,Z2611⟩,Z3782⟩,⟨⟨(R Z754 u80 80),(R Z5203 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5845,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2878,(R Z6680 u104 104),Z2878,Z2878⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4624 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z5363 u90 90),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6132 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3328,(R (R Z7135 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z336 7),(R Z4833 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1293 30),(R Z5499 u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2401,(R Z6338 u80 80),Z2401,Z2401⟩,⟨Z3609,(R (R Z7736 u28 28) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z564,(R Z4969 u93 93),Z564,Z564⟩,⟨Z1606,(R Z5639 u117 117),Z1606,Z1606⟩,⟨(R Z2662 u116 116),(R Z6526 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩,⟨⟨(R u65 Z843 65),(R Z5228 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5962,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z6754 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4269 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4342,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z915 u90 90),(R Z5287 u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1960,(R Z6012 u104 104),Z1960,Z1960⟩,⟨(R u121 Z2964 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4737 u76 76) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5397 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2222 107),Z6184,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3388,(R Z7467 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4885 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5547 u93 93) u117 117),Z1391,Z1391⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6386,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3672,(R (R Z7844 u104 104) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u30 Z655 30),(R Z5013 u109 109),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1703 65),Z5745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),Z6576,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z3985 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4408 u93 93) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5314 u90 90),Z969,Z969⟩,⟨(R u7 Z1995 7),Z6056,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6897,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z293,(R Z4782 u76 76),Z293,Z293⟩,⟨(R u71 Z1174 71),(R Z5420 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z6248,Z2242,Z2242⟩,⟨Z3446,(R Z7586 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z473,Z4926,Z473,Z473⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5574 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2556 u117 117),(R Z6432 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3738⟩,⟨⟨(R u7 Z716 7),(R Z5047 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1754 100),(R Z5783 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u63 Z2839 63),Z6644,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4524 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1038,Z1038⟩,⟨(R Z2053 u36 36),Z6100,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7051 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4806 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,Z5441,Z1223,Z1223⟩,⟨Z2306,(R Z6304 u80 80),Z2306,Z2306⟩,⟨Z3522,(R Z7683 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u107 Z532 107),(R Z4949 u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u63 Z1566 63),Z5614,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2620,(R Z6486 u116 116),Z2620,Z2620⟩,Z3787⟩,⟨⟨Z774,(R Z5208 u93 93),Z774,Z774⟩,⟨(R u100 Z1846 100),Z5854,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2897,Z6690,Z2897,Z2897⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4635 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5369 u90 90) u117 117),Z1088,Z1088⟩,⟨Z2151,Z6144,Z2151,Z2151⟩,⟨Z3341,(R (R Z7192 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),(R Z4849 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,(R Z5511 u93 93),Z1352,Z1352⟩,⟨(R u63 Z2411 63),(R Z6348 u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3620,(R (R Z7743 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z609,(R Z4974 u93 93),Z609,Z609⟩,⟨(R u30 Z1620 30),(R Z5647 u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2667,(R Z6536 u28 28),Z2667,Z2667⟩,Z3860⟩,⟨⟨(R u65 Z851 65),(R Z5232 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z5972 u80 80),Z1894,Z1894⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6790 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4391 u93 93) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z922 20),Z5292,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1973 u104 104),(R Z6024 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4745 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5401 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2228 107),(R Z6196 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3415,(R Z7499 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z436,(R Z4891 u76 76),Z436,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5560 u93 93) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6394 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3692,(R Z7851 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u30 Z669 30),Z5018,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1730,(R Z5765 u109 109),Z1730,Z1730⟩,⟨(R u126 Z2816 126),Z6592,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4415 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z976 20),(R Z5320 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2018 71),Z6068,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6945 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z297,(R (R Z4788 u76 76) u90 90),Z297,Z297⟩,⟨(R u20 Z1187 20),(R Z5425 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2261,Z6260,Z2261,Z2261⟩,⟨Z3471,(R Z7591 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4931,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5579 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6444 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3759⟩,⟨⟨(R u7 Z723 7),(R Z5193 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,(R Z5820 u109 109),Z1763,Z1763⟩,⟨Z2857,(R Z6656 u104 104),Z2857,Z2857⟩,Z4069⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4562,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R Z5342 u90 90),Z1049,Z1049⟩,⟨Z2083,(R Z6112 u80 80),Z2083,Z2083⟩,⟨Z3318,(R Z7085 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1230 u84 84),(R Z5481 u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6316 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,(R Z7696 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z547,(R Z4958 u109 109),Z547,Z547⟩,⟨Z1574,(R (R Z5628 u109 109) u117 117),Z1574,Z1574⟩,⟨Z2634,(R Z6496 u28 28),Z2634,Z2634⟩,Z3806⟩,⟨⟨Z780,Z5216,Z780,Z780⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5863 u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2908,(R Z6704 u116 116),Z2908,Z2908⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5375 u90 90),Z1114,Z1114⟩,⟨(R (R Z2162 u46 46) u58 58),Z6154,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3355,(R Z7250 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),(R Z4857 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R Z5516 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6360,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3637,(R (R Z7754 u28 28) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z621,Z4981,Z621,Z621⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5713 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u20 Z2673 20),(R Z6546 u28 28),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3864⟩,⟨⟨Z864,Z5241,Z864,Z864⟩,⟨(R Z1920 u117 117),Z5980,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6796 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4396 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z5300,Z943,Z943⟩,⟨Z1977,Z6036,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6889,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z268,(R Z4749 u76 76),Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5406 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2234 107),(R Z6216 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3424,(R Z7522 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z447,(R Z4896 u76 76),Z447,Z447⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5564 u93 93) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2521 57),Z6406,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3710⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5033 u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1740 100),Z5771,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u63 Z2827 63),Z6604,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4442,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z983 20),(R Z5324 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2023 71),Z6078,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6993 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4793 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1195 20),(R Z5429 u93 93),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6276 u104 104),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3500,(R (R Z7595 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z493,(R Z4939 u90 90),Z493,Z493⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5598,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2605,(R Z6456 u28 28),Z2605,Z2605⟩,Z3775⟩,⟨⟨(R u71 Z746 71),(R Z5198 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5839 u117 117),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R Z2874 u117 117),Z6672,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4093⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4575 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5347 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6124,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3322,(R Z7108 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z5488,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2390 126),(R Z6328 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3570,Z7729,Z3570,Z3570⟩⟩,⟨⟨Z553,(R Z4962 u117 117),Z553,Z553⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5634 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2657,(R Z6516 u104 104),Z2657,Z2657⟩,Z3827⟩,⟨⟨(R u1 Z817 1),(R Z5222 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5954,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6713,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4666,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1123 u94 94),(R Z5379 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2183,(R Z6162 u116 116),Z2183,Z2183⟩,⟨Z3375,(R (R Z7360 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4864 u76 76) u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1375,(R Z5532 u93 93),Z1375,Z1375⟩,⟨Z2463,Z6368,Z2463,Z2463⟩,⟨Z3645,(R Z7765 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z646 u93 93),Z4986,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5728 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2681 20),(R Z6554 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3880⟩,⟨⟨(R u20 Z877 20),Z5263,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1924,(R Z5990 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2956 121),(R Z6808 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4301 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4315 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5273 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6004,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z6839 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1129,Z1129⟩,⟨(R u107 Z2219 107),(R Z6176 u80 80),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3384,(R (R Z7449 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4881 u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5540 u93 93),Z1388,Z1388⟩,⟨(R (R Z2501 u104 104) u128 128),Z6380,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3665,(R Z7826 u104 104),Z3665,Z3665⟩⟩,⟨⟨Z652,Z5006,Z652,Z652⟩,⟨(R u65 Z1695 65),Z5741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6564 u28 28) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4405 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z5308 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z6048,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z6894,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z289,(R (R Z4776 u76 76) u109 109),Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R Z5413 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2239 107),(R Z6236 u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3441,(R Z7568 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z459,Z4922,Z459,Z459⟩,⟨Z1458,(R Z5570 u93 93),Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z6420,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3732⟩,⟨⟨(R u7 Z710 7),Z5042,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1750 100),(R Z5779 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u63 Z2836 63),Z6628,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4455 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5333 u90 90) u93 93),Z1023,Z1023⟩,⟨Z2046,Z6092,Z2046,Z2046⟩,⟨(R u126 Z3207 126),(R Z7036 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4799 u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,Z5437,Z1212,Z1212⟩,⟨(R u100 Z2279 100),(R Z6294 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3517,(R Z7633 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z518 u43 43),(R Z4946 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u63 Z1557 63),Z5611,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2612 u116 116),(R Z6476 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3783⟩,⟨⟨Z759,(R (R Z5204 u90 90) u117 117),Z759,Z759⟩,⟨(R u100 Z1797 100),(R Z5847 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2884,(R (R Z6682 u104 104) u116 116),Z2884,Z2884⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4630 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1081 30),(R Z5366 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨Z3335,Z7155,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4834 u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1305 30),Z5500,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u63 Z2404 63),(R Z6340 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3610,(R Z7737 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z599,(R (R Z4971 u93 93) u109 109),Z599,Z599⟩,⟨(R u30 Z1608 30),Z5640,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2663 u116 116),(R Z6528 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3854⟩,⟨⟨(R u65 Z845 65),(R Z5229 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z5964,Z1885,Z1885⟩,⟨(R u57 Z2945 57),Z6761,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4362,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5288 u109 109) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1969,Z6016,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4738 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5398 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2224 107),Z6188,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3390,(R (R Z7484 u80 80) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R Z4886 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5548 u93 93),Z1392,Z1392⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6388,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3689,(R Z7845 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z657,Z5015,Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5747 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),Z6580,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4409 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z971 20),(R Z5316 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),Z6060,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6898,Z3071,Z3071⟩⟩,⟨⟨Z294,(R (R Z4784 u76 76) u90 90),Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5421 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z6252,Z2254,Z2254⟩,⟨Z3447,(R Z7588 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z484,Z4927,Z484,Z484⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5575 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2560,Z6436,Z2560,Z2560⟩,Z3739⟩,⟨⟨(R u7 Z719 7),Z5048,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5786,Z1756,Z1756⟩,⟨(R u63 Z2842 63),(R Z6646 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4526,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R (R Z5337 u90 90) u93 93),Z1044,Z1044⟩,⟨Z2054,Z6104,Z2054,Z2054⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7072 u28 28) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4813 u76 76) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,Z5459,Z1224,Z1224⟩,⟨Z2310,(R Z6308 u80 80),Z2310,Z2310⟩,⟨Z3524,(R Z7687 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u107 Z535 107),(R Z4950 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u63 Z1568 63),(R Z5625 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2623,(R Z6488 u116 116),Z2623,Z2623⟩,Z3789⟩,⟨⟨Z776,Z5211,Z776,Z776⟩,⟨(R u100 Z1848 100),Z5855,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6694 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4640 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5370 u90 90),Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),Z6148,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3351,(R Z7199 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4851 u76 76) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R (R Z5513 u93 93) u109 109),Z1358,Z1358⟩,⟨(R Z2423 u43 43),Z6350,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3632,(R (R Z7746 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z615,(R (R Z4975 u93 93) u117 117),Z615,Z615⟩,⟨Z1637,Z5650,Z1637,Z1637⟩,⟨Z2668,(R Z6538 u28 28),Z2668,Z2668⟩,Z3861⟩,⟨⟨(R u65 Z853 65),(R Z5233 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,Z5974,Z1895,Z1895⟩,⟨(R u121 Z2949 121),(R (R Z6791 u80 80) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4392 u93 93) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z924 20),Z5293,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1974 u104 104),Z6028,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6886 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z247,(R Z4746 u76 76),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5403 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2230 107),Z6200,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3417,Z7500,Z3417,Z3417⟩⟩,⟨⟨Z440,(R Z4892 u76 76),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5561 u93 93) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2515 57),(R Z6396 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3696⟩,⟨⟨Z683,Z5019,Z683,Z683⟩,⟨Z1731,Z5768,Z1731,Z1731⟩,⟨(R u126 Z2818 126),(R Z6594 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3993 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4416 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z977 20),(R Z5321 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2019 71),Z6070,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6961 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4789 u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1189 20),(R Z5426 u93 93),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6264,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3472,(R (R Z7592 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4934,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5581 u93 93) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6448,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3760⟩,⟨⟨(R u7 Z725 7),(R (R Z5194 u90 90) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R Z5828 u109 109) u117 117),Z1765,Z1765⟩,⟨Z2858,Z6660,Z2858,Z2858⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R (R Z5344 u90 90) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7097 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4819 u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1231 u84 84),(R Z5483 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6318 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,Z7708,Z3564,Z3564⟩⟩,⟨⟨Z548,Z4959,Z548,Z548⟩,⟨Z1584,(R Z5629 u109 109),Z1584,Z1584⟩,⟨Z2635,Z6500,Z2635,Z2635⟩,Z3823⟩,⟨⟨Z782,Z5217,Z782,Z782⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5864 u117 117),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6708,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,Z4244⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z5376 u90 90),Z1115,Z1115⟩,⟨Z2171,Z6156,Z2171,Z2171⟩,⟨Z3359,(R Z7253 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4860 u76 76) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R (R Z5517 u93 93) u117 117),Z1369,Z1369⟩,⟨Z2454,(R Z6362 u28 28),Z2454,Z2454⟩,⟨Z3641,(R (R Z7757 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z623,(R Z4983 u109 109),Z623,Z623⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5714,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u20 Z2675 20),(R Z6548 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3866⟩,⟨⟨(R u20 Z866 20),Z5244,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5984,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2953 121),(R Z6804 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4397 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,Z5301,Z954,Z954⟩,⟨(R u7 Z1981 7),Z6040,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6890,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z269,(R (R Z4768 u76 76) u90 90),Z269,Z269⟩,⟨(R u71 Z1161 71),(R (R Z5408 u90 90) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2235 107),Z6224,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3425,(R Z7523 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z452,(R (R Z4898 u76 76) u117 117),Z452,Z452⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5566 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2522 57),Z6408,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3713⟩,⟨⟨(R Z703 u94 94),Z5036,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1741 100),Z5774,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2828,(R Z6610 u104 104),Z2828,Z2828⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨Z35,Z4443,Z35,Z35⟩,⟨(R u20 Z986 20),(R (R Z5327 u90 90) u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2024 u104 104),Z6080,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3197 126),(R Z6995 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4794 u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1200 20),Z5432,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u107 Z2271 107),Z6280,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z499,(R Z4941 u90 90),Z499,Z499⟩,⟨(R u30 Z1521 30),Z5601,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2607 u116 116),Z6460,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3776⟩,⟨⟨(R u71 Z748 71),(R (R Z5200 u90 90) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),Z5840,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6674 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4582,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5348 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,(R Z7118 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4823 u76 76) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z5489,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2391 126),(R (R Z6330 u80 80) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3572,(R Z7732 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z555,Z4963,Z555,Z555⟩,⟨(R (R Z1603 u93 93) u127 127),Z5635,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2658,Z6518,Z2658,Z2658⟩,Z3829⟩,⟨⟨(R u1 Z823 1),(R Z5224 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6738 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4667,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1124 u94 94),(R Z5380 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2185,(R Z6164 u116 116),Z2185,Z2185⟩,⟨Z3376,(R (R Z7413 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z387,(R Z4865 u76 76),Z387,Z387⟩,⟨Z1376,(R (R Z5534 u93 93) u109 109),Z1376,Z1376⟩,⟨Z2472,Z6370,Z2472,Z2472⟩,⟨Z3647,(R (R Z7766 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z647 u109 109),(R Z4987 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1672 1),Z5735,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2684 20),(R Z6556 u28 28),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3881⟩,⟨⟨(R u20 Z879 20),Z5265,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1925,(R Z5992 u28 28),Z1925,Z1925⟩,⟨(R u121 Z2957 121),(R Z6816 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4303 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38496 ok38496)
