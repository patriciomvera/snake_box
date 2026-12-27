import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s31082 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 2617548809) (lf 8486511174787770613804) (lf 2617548809) (lf 2617548809)) (node (lf 1695823) (lf 101164465094664) (lf 1695823) (lf 1695823)) (node (lf 9076870067985174806694) (lf 7010555464011580047382) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 1116992772206690358) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 963886874261880890) (lf 97318457409680) (lf 97318457409680)) (node (lf 990910679573102740) (lf 111055640756232) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16175194289) (lf 8191246169420499304480) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 12819284142) (lf 8855355999663247949896) (lf 12819284142) (lf 12819284142)) (node (lf 1117015867454570708) (lf 7010429357724455305228) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17249018097) (lf 891817192172601406) (lf 17249018097) (lf 17249018097))) (node (node (lf 990878240020267148) (lf 112160655638556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023060679) (lf 131955623329876) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690018385) (lf 6493929535256949604372) (lf 53332690018385) (lf 53332690018385)) (lf 3277119))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 1026920777310011446) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 909808493555515400) (lf 16040845519) (lf 16040845519)) (node (lf 136355549839560) (lf 7969885235038023893014) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1187975) (lf 1138752) (lf 1187975) (lf 1187975)) (node (lf 1458324) (lf 15435874362) (lf 1458324) (lf 1458324)) (node (lf 122610110881943) (lf 93463857414152) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 108863999754276) (lf 2023603) (lf 2023603))) (node (node (lf 2214780937) (lf 7527046286976412385308) (lf 2214780937) (lf 2214780937)) (node (lf 6644359235) (lf 131954818023496) (lf 6644359235) (lf 6644359235)) (node (lf 999920078253867210) (lf 8191029985643268849676) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 7969885257028256448574) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 123155772080156) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 125358956118106) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214564941984) (lf 7010483405318030360596) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 900805696709787676) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 9150539923744552026166) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 999881586956746760) (lf 6107619411) (lf 6107619411)) (node (lf 7584194605) (lf 909828290133966874) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 963882479503720524) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 1026932871938015296) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 122058139484168) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 792724799251415078) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 85766202408988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 8855419052257054507084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305051) (lf 6125039685380314759180) (lf 15101305051) (lf 15101305051)) (lf 3522841)) (node (node (lf 123705863954589) (lf 11543199788) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893214411) (lf 131956831289446) (lf 13893214411) (lf 13893214411)) (node (lf 59930162520133) (lf 8191210134026410508308) (lf 59930162520133) (lf 59930162520133)) (lf 3473749))) (node (node (node (lf 106507) (lf 963864887317676076) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 126456051843126) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 101165807435784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143398363182) (lf 882806692772347936) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 1008923973335646294) (lf 10403111059) (lf 10403111059)) (node (lf 4362575931) (lf 1026940568519524416) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769417) (lf 1071965570347876360) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956054201) (lf 7969885243834116915238) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736280084) (lf 1008892084880932892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172896167502018) (lf 9150548947436481200212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12913153249393488019486) (lf 7969786150348663422988) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162411)) (node (node (lf 15235113123) (lf 9150485875051465343020) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947084) (lf 999876090942701580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 65427854647335) (lf 7010483406417541988374) (lf 65427854647335) (lf 65427854647335)) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 162730271342600) (lf 8855464070661142249516) (lf 162730271342600) (lf 162730271342600)) (node (lf 7449747535) (lf 76971182751752) (lf 7449747535) (lf 7449747535)) (node (lf 16712081639) (lf 891813891356016662) (lf 16712081639) (lf 16712081639))) (node (node (lf 112711552966797) (lf 12214951990) (lf 112711552966797) (lf 112711552966797)) (node (lf 131953275027600) (lf 14227767354) (lf 131953275027600) (lf 131953275027600)) (node (lf 48934106488855) (lf 792724797103849480) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837104) (lf 101166210138148) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5838921751) (lf 15436144742) (lf 5838921751) (lf 5838921751)) (node (lf 105015575691422) (lf 8412670170690432434248) (lf 105015575691422) (lf 105015575691422)) (node (lf 1794139) (lf 666609716033650700) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 891820490707484740) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 8412670146501176623132) (lf 2214846487) (lf 2214846487)) (node (lf 8486430125394151096454) (lf 9150593984532266614870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 12986944728738600517712) (lf 675621313334919188) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408193))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 109963377180726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 1071938082556772360) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906463915) (lf 8191327228716233981974) (lf 15906463915) (lf 15906463915))) (node (node (lf 1302667) (lf 954873077803057163) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 954873077803057216) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 882802288551657480) (lf 122609976631495) (lf 122609976631495)) (node (lf 135255098540210) (lf 972881979022753828) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972959253) (lf 8486276978811053899804) (lf 5972959253) (lf 5972959253)) (node (lf 15235326147) (lf 8265096220299510841420) (lf 15235326147) (lf 15235326147)) (node (lf 999919527894007962) (lf 6272586616372495335436) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 8191327250706466537534) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 131951865233436) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039078920) (lf 8486529217773582450784) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 6913040483) (lf 81369229459476) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 1105927) (lf 1026906486007955484) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 8486466144289054965814) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 747682203089190920) (lf 14295916691) (lf 14295916691)) (node (lf 1974509) (lf 7969903251635556663322) (lf 1974509) (lf 1974509))) (node (node (lf 5436219409) (lf 1080976069815566412) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 981901273039798336) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 104458973855752) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 891813892429758502) (lf 16577650871) (lf 16577650871))) (node (node (lf 711654513434574986) (lf 963856087936090140) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 8486511192379956658252) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305045) (lf 720652911562194956) (lf 15101305045) (lf 15101305045)) (lf 3375389)) (node (node (lf 123156108132508) (lf 963864884029161516) (lf 123156108132508) (lf 123156108132508)) (node (lf 14698537163) (lf 81372115009544) (lf 14698537163) (lf 14698537163)) (node (lf 13134604257418382426148) (lf 891794095449096212) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424599))) (node (node (node (lf 1155211) (lf 11543085067) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 112155286831162) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 909815090625380360) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194287) (lf 972878685319921696) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (node (lf 4362575901) (lf 1117015860944044096) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509781) (lf 130849266335752) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007675) (lf 7969849217236121141290) (lf 1007675) (lf 1007675))) (node (node (lf 88521223397525) (lf 10469507100) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172895966150788) (lf 119860995244116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025195679) (lf 8191237151226128269324) (lf 123710025195679) (lf 123710025195679)) (lf 3457325)) (node (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 855780694075883568) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911075) (lf 8191075027137100775446) (lf 16040911075) (lf 16040911075)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 9150666019036560490540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 720657306387382280) (lf 6375989319) (lf 6375989319)) (node (lf 16175112393) (lf 7305766419586253045782) (lf 16175112393) (lf 16175112393))) (node (node (lf 7527046286980976582794) (lf 1105978) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499315) (lf 14362001466) (lf 1499315) (lf 1499315)) (node (lf 103367511432038939215151174) (lf 891803990382395400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 972870983906312228) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 16643981319) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702560) (lf 8265105225299742343240) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 104576584825608357357961290) (lf 5682272791614206427148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3350935) (lf 111063023091786) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 117658213859356) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 126458199326806) (lf 1646665) (lf 1646665)) (node (lf 141302345490649) (lf 6125012668180596998164) (lf 141302345490649) (lf 141302345490649)) (lf 3522881))) (node (node (node (lf 1089541) (lf 126452897726475) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 8265060179407863906358) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843385361) (lf 747680004065902600) (lf 62127843385361) (lf 62127843385361)) (node (lf 130857723248842) (lf 7010483408616565243930) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1433735) (lf 1008916276754251848) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1026930672914726976) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 972874282441244680) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 972885277557686308) (lf 2023543) (lf 2023543))) (node (node (lf 1261056275651919880) (lf 819740897981153308) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14161633475) (lf 9150539935839179931724) (lf 14161633475) (lf 14161633475)) (node (lf 6241869901) (lf 7231817308207136849932) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 972885277557784644) (lf 3293455) (lf 3293455))) (node (node (lf 4362346525) (lf 7379517379178834346028) (lf 4362346525) (lf 4362346525)) (node (lf 14564270277) (lf 126458870415456) (lf 14564270277) (lf 14564270277)) (node (lf 15369789635) (lf 7969741118750436147220) (lf 15369789635) (lf 15369789635)) (lf 3457357))) (node (node (node (lf 581639) (lf 1116978478555529244) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 119858981978166) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 891797393312530440) (lf 14698569923) (lf 14698569923)) (node (lf 16175177957) (lf 972865486348124192) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 963886877550231636) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1117009263874179136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 107757508788232) (lf 5973401673) (lf 5973401673)) (node (lf 206716307161204) (lf 999900283486847014) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 981871590588432522) (lf 1080949679992553500) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713432342661) (lf 9150611993433217990732) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832803997) (lf 828753600296828940) (lf 14832803997) (lf 14832803997)) (lf 3522845)) (node (node (lf 2885984291) (lf 1080958476085624876) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 118755510910984) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676963) (lf 1071938082557263892) (lf 15906676963) (lf 15906676963)) (lf 3473755))) (node (node (node (lf 1155085) (lf 900819990092513334) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 136347495432250) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237829) (lf 1071944679626637320) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974385) (lf 7969849211738563002400) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 14630469639) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244527) (lf 15301640256) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930391) (lf 5534689831825006821388) (lf 136904298930391) (lf 136904298930391)) (node (lf 893021) (lf 7969849220534656024624) (lf 893021) (lf 893021))) (node (node (lf 121506572230797) (lf 8265042150715703230492) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687883331) (lf 123159530176596) (lf 56630687883331) (lf 56630687883331)) (node (lf 122610245099679) (lf 909804095912099852) (lf 122610245099679) (lf 122610245099679)) (lf 3424567)) (node (node (lf 100617059360931) (lf 112161729380396) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793800333) (lf 666609712007053320) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911047) (lf 82468741087254) (lf 16040911047) (lf 16040911047)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 12214288438) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 101165002031112) (lf 14966972619) (lf 14966972619)) (node (lf 136355549855972) (lf 882787995705966614) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 385035) (lf 117656804573248) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 1026943867054456890) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 999890383049900040) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 909823886718533668) (lf 679987) (lf 679987))) (node (node (lf 7896026205551422750854) (lf 6715389547731715719196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 9150593976835685220424) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066955) (lf 828744804203675660) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 7305793463174249873470) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 119857237147676) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 8486511200076538052698) (lf 48933703852103) (lf 48933703852103)) (node (lf 141302345441441) (lf 7453178241490100633620) (lf 141302345441441) (lf 141302345441441)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 85770967138332) (lf 1409392645) (lf 1409392645)) (node (lf 129754184655018) (lf 9150503894947532996662) (lf 129754184655018) (lf 129754184655018)) (node (lf 1728595) (lf 882787994900283400) (lf 1728595) (lf 1728595)) (node (lf 130857051963562) (lf 828755800259641370) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695919) (lf 1117002667811340360) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 954875276826345536) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076770979996205891734) (lf 107764488110088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 999917870841004068) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397651) (lf 8412535038512355262492) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412161093) (lf 117661435084876) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321693) (lf 7969687071156861091852) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 999907975236288582) (lf 3277079) (lf 3277079))) (node (node (lf 4362346513) (lf 918828887084318764) (lf 4362346513) (lf 4362346513)) (node (lf 12175202411205714526218) (lf 126459138850916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504007331) (lf 891813891221798932) (lf 15504007331) (lf 15504007331)) (lf 3342673))) (node (node (node (lf 73733) (lf 900814492534374444) (lf 73733) (lf 73733)) (node (lf 12819243183) (lf 9150593966940080570422) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 999883785980035080) (lf 51132995625029) (lf 51132995625029)) (node (lf 15906676909) (lf 7969741125347505913888) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 14228185172) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1080981565829988416) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288981) (lf 909835981346619400) (lf 6510288981) (lf 6510288981)) (node (lf 16712130777) (lf 7305793449980110340134) (lf 16712130777) (lf 16712130777))) (node (node (lf 15944730714125) (lf 918820090991345692) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 131955086458956) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690034775) (lf 7453250294686092181516) (lf 53332690034775) (lf 53332690034775)) (lf 3375401)) (node (node (lf 11476983971) (lf 7822320301741961707564) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 720652914447876108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 8191048005539336503318) (lf 1892455) (lf 1892455)) (lf 3342687))) (node (node (node (lf 81000834017446539126980612) (lf 963870384875814966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583834161) (lf 963882476215304250) (lf 7583834161) (lf 7583834161)) (node (lf 990910679573217476) (lf 12348325896) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1657386792661942320) (lf 7969876233336327274528) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117108525670533) (lf 1035951068658057312) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576148527) (lf 16643981376) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762026697) (lf 6124985642184786214924) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105581) (lf 891809488611885104) (lf 2105581) (lf 2105581))) (node (node (lf 121506572181645) (lf 8265060165114212745244) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 125358553464916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1008928926708908190) (lf 8781650055176219508748) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391803)) (node (node (lf 1035927981061849222) (lf 116559775957036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062962225558880396) (lf 76968229961736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15503777959) (lf 747680006884605974) (lf 15503777959) (lf 15503777959)) (lf 3408241))))) (node (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 3288653833) (lf 8855446056262632734764) (lf 3288653833) (lf 3288653833)) (node (lf 5436465227) (lf 882782497342062600) (lf 5436465227) (lf 5436465227)) (node (lf 16175128805) (lf 792716003158392854) (lf 16175128805) (lf 16175128805))) (node (node (lf 95118293049477) (lf 12214255623) (lf 95118293049477) (lf 95118293049477)) (node (lf 131953275027628) (lf 981901273039798330) (lf 131953275027628) (lf 131953275027628)) (node (lf 1761367) (lf 5369004040) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 972865486348484640) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5838659603) (lf 15301640203) (lf 5838659603) (lf 5838659603)) (node (lf 12819284126) (lf 112163608428616) (lf 12819284126) (lf 12819284126)) (node (lf 1117012018962530504) (lf 7231790286609372577804) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17249018081) (lf 104465953325118) (lf 17249018081) (lf 17249018081))) (node (node (lf 990879889489035404) (lf 7896161312436369653788) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023044291) (lf 136353669906516) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018337) (lf 828744804740546580) (lf 53332690018337) (lf 53332690018337)) (lf 3309887))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1035927976698970166) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 81369229328392) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960227) (lf 8191246163922941165590) (lf 16040960227) (lf 16040960227))) (node (node (lf 1302673) (lf 918844284206678088) (lf 1302673) (lf 1302673)) (node (lf 1507476) (lf 1117024657037197370) (lf 1507476) (lf 1507476)) (node (lf 135804250415303) (lf 972870983906312200) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 12348686372) (lf 1859795) (lf 1859795))) (node (node (lf 5972959255) (lf 8043555121041219354652) (lf 5972959255) (lf 5972959255)) (node (lf 13356277955) (lf 136352864600136) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867162) (lf 5903651734897633214476) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 8191246185913173721150) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 8486529180390187106332) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 126458467762266) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153045214564909216) (lf 7305631310497920057364) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3457353))) (node (node (node (lf 13221601413) (lf 918820094950866972) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1071939182068416520) (lf 14430150867) (lf 14430150867)) (node (lf 7315693645) (lf 101165405175834) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 981896874993221643) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 1117004865827602496) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 130854232637448) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 7969786164642314584102) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194837147) (lf 900805692213379100) (lf 120407194837147) (lf 120407194837147)) (node (lf 112713432342723) (lf 9150566957436944203852) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832853205) (lf 828750301761896460) (lf 14832853205) (lf 14832853205)) (lf 3195163)) (node (node (lf 123705863938193) (lf 900814488306450476) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410282221763) (lf 136354877866086) (lf 120410282221763) (lf 120410282221763)) (node (lf 55531981545509) (lf 7305793440084505690132) (lf 55531981545509) (lf 55531981545509)) (lf 3490133))) (node (node (node (lf 221195) (lf 1008900883591462956) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 131953610063926) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 855771894291628040) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1648378493358686254) (lf 891813892027105312) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 12013723795) (lf 12013723795)) (node (lf 4094124077) (lf 14630469696) (lf 4094124077) (lf 4094124077)) (node (lf 6510288969) (lf 111056043720712) (lf 6510288969) (lf 6510288969)) (node (lf 16711884985) (lf 972868784883367974) (lf 16711884985) (lf 16711884985))) (node (node (lf 85837127663781805736280076) (lf 1026906483658850332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7822338331541218279556) (lf 117661971955796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12913148743045081579550) (lf 855785093665898508) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195179)) (node (node (lf 1017911383730471075) (lf 109962706092076) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 100344827939107644646129676) (lf 972865488697360416) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13208400242012121219142) (lf 7231844335302459260950) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 162730942447624) (lf 9150611975841031946284) (lf 162730942447624) (lf 162730942447624)) (node (lf 5302214727) (lf 972854491231649800) (lf 5302214727) (lf 5302214727)) (node (lf 16175128777) (lf 101165136740374) (lf 16175128777) (lf 16175128777))) (node (node (lf 6346382602072256233604) (lf 109960491499578) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131953275011216) (lf 1026938369496236090) (lf 131953275011216) (lf 131953275011216)) (node (lf 47834326425623) (lf 101166210138120) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007735) (lf 891803990382395428) (lf 1007735) (lf 1007735))) (node (node (lf 84023517546408279781031942) (lf 15435874315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 8855392028460266979400) (lf 35738356162593) (lf 35738356162593)) (node (lf 52233044189211) (lf 7969660049559096819724) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 107764488208452) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 8855392004271011168284) (lf 4228128799) (lf 4228128799)) (node (lf 8486466154191170060422) (lf 123159664394326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600517664) (lf 7969669061156398088212) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440961))) (node (node (node (lf 1597587) (lf 109960223064075) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 7822338321638029361206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 693636807732150280) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040878251) (lf 720660605190799386) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433739) (lf 963880280480464968) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 963880277192015936) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 891809487940616200) (lf 122609976631447) (lf 122609976631447)) (node (lf 991349) (lf 999903577189629988) (lf 991349) (lf 991349))) (node (node (lf 5972860937) (lf 8855211860285916020764) (lf 5972860937) (lf 5972860937)) (node (lf 13624729795) (lf 8412670172889455689804) (lf 13624729795) (lf 13624729795)) (node (lf 1810525) (lf 6493947545257412608012) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 891820483728162884) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 136349911810076) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 125359358771296) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778806307) (lf 828753600833699860) (lf 6778806307) (lf 6778806307)) (lf 3342667))) (node (node (node (lf 73735) (lf 1026906486276390940) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 9150548930943806783542) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 765696601867108360) (lf 14698602707) (lf 14698602707)) (node (lf 1941733) (lf 747685501624156192) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 13690830855) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 1008922871206674496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 972881979022753800) (lf 66526963769431) (lf 66526963769431)) (node (lf 1117028512710705334) (lf 909828290939273254) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8043492070650799079562) (lf 981870486714007580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 9150593979034708475980) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305037) (lf 7969714092754625363980) (lf 15101305037) (lf 15101305037)) (lf 3391773)) (node (node (lf 123156108132496) (lf 1008900880973955116) (lf 123156108132496) (lf 123156108132496)) (node (lf 14698504387) (lf 87969184874504) (lf 14698504387) (lf 14698504387)) (node (lf 13134604253569890156580) (lf 7969885233938512265236) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359067))) (node (node (node (lf 1269899) (lf 11543863340) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 116553870213178) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 87966299193352) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040911055) (lf 999900283084193824) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 14362001419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 15033172032) (lf 4094009373) (lf 4094009373)) (node (lf 119311441764553) (lf 999917870841004040) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007725) (lf 855785096081817648) (lf 1007725) (lf 1007725))) (node (node (lf 88521223397517) (lf 7527172387765978988572) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167501956) (lf 8412724220483030745172) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025162959) (lf 7453376395475658784780) (lf 123710025162959) (lf 123710025162959)) (lf 3522861)) (node (node (lf 3691372583) (lf 8412634126500250615852) (lf 3691372583) (lf 3691372583)) (node (lf 112713566560397) (lf 972874284790382640) (lf 112713566560397) (lf 112713566560397)) (node (lf 15504007367) (lf 747680004066017302) (lf 15504007367) (lf 15504007367)) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 131952938975276) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 81366276538376) (lf 7449731143) (lf 7449731143)) (node (lf 16711983305) (lf 7969849206241004863510) (lf 16711983305) (lf 16711983305))) (node (node (lf 7527046286980775231620) (lf 475147) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466531) (lf 1026940568519524410) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 909818389160312840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007715) (lf 101166881308708) (lf 1007715) (lf 1007715))) (node (node (lf 963857191810515078) (lf 16644104312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441187619047604256) (lf 9150548940839411433544) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 104576584825608357357961242) (lf 675616912335618060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 972888582535184458) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 8412697168098940895260) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 131955757547606) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025179297) (lf 6272586620770541846548) (lf 123710025179297) (lf 123710025179297)) (lf 3547567))) (node (node (node (lf 872488965) (lf 774704906874748956) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 8412634131997808754742) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 792716001010696200) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130857723248810) (lf 747682203089272858) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695879) (lf 1008916277022687304) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1080973869248479296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571270) (lf 999895880608120840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 108857020432420) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056276323008520) (lf 819740898383806492) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 15235375299) (lf 116561923440716) (lf 15235375299) (lf 15235375299)) (node (lf 6241869853) (lf 7305604284502109274124) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 999906875724660804) (lf 3326223) (lf 3326223))) (node (node (lf 6509830173) (lf 8264961094718503436332) (lf 6509830173) (lf 6509830173)) (node (lf 118760746303684) (lf 131956428636256) (lf 118760746303684) (lf 118760746303684)) (node (lf 15369789603) (lf 792714903646765076) (lf 15369789603) (lf 15369789603)) (lf 3490125))) (node (node (node (lf 1237127) (lf 10469212171) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 8412724203990356328502) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 909811792090447880) (lf 14698569875) (lf 14698569875)) (node (lf 16175177933) (lf 6494001599448057430048) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 1008922873824018516) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 14227767360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 972885277557686280) (lf 8120901719) (lf 8120901719)) (node (lf 1693419988264583256) (lf 1071957877524906022) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286173) (lf 1116978477548388380) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 125358016593996) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 7453232280287582666764) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 2886000675) (lf 1116987273641459756) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 666609718516678668) (lf 44535388921869) (lf 44535388921869)) (node (lf 15369789637) (lf 8191327227616722354196) (lf 15369789637) (lf 15369789637)) (lf 3162463))) (node (node (node (lf 42334217805837) (lf 900819990360948790) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 524346) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237781) (lf 91262015537160) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856716849) (lf 8191210140623480274976) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670547) (lf 14630838362) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244511) (lf 15435874368) (lf 35738356244511) (lf 35738356244511)) (node (lf 136903762043081) (lf 5682263784414951669772) (lf 136903762043081) (lf 136903762043081)) (node (lf 892989) (lf 7305793455477668479024) (lf 892989) (lf 892989))) (node (node (lf 88521223348365) (lf 9150485866255372320796) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 8486529211176512684116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1008928926708973774) (lf 7969903243938975268876) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3473719)) (node (node (lf 127005875298467) (lf 8265096202707324796972) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 675616911396012040) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911015) (lf 972859988789985302) (lf 16040911015) (lf 16040911015)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 900819985864589366) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 855765297221763080) (lf 16040714443) (lf 16040714443)) (node (lf 131956832239816) (lf 7969876227838769135638) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 647179) (lf 126452897726528) (lf 647179) (lf 647179)) (node (lf 12416606357) (lf 15033172026) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748119) (lf 1071947978161569800) (lf 119311441748119) (lf 119311441748119)) (node (lf 111830139851395718072385586) (lf 96762392346660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214780949) (lf 774704901707366428) (lf 2214780949) (lf 2214780949)) (node (lf 5033730115) (lf 123158724870216) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066907) (lf 7231799293808627335180) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 882809985938522174) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 8412724189696705167388) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 9150593986731289870426) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564942040) (lf 720657306655916052) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 85771235573788) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 112162400469046) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 891795194289242120) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 7231889373497756303386) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581133446) (lf 13422878792) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 963882476215304256) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 108863999754248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 828755801064947750) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 8486322014807327686684) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 8265123241897275113548) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241820749) (lf 8191048000041778364428) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 8191327255104513048646) (lf 3293463) (lf 3293463))) (node (node (lf 6509830161) (lf 954857684640153644) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500821782538) (lf 9150666049822886068324) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1859779) (lf 101165002522644) (lf 1859779) (lf 1859779)) (lf 3375445))) (node (node (node (lf 139273) (lf 900814488306286603) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 123157516910646) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 87963346403336) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906480301) (lf 828759099197227040) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 14227767307) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 1117010363385823296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 108857020432392) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130745) (lf 882796791798988838) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888187405) (lf 954848888547180572) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 136353133035596) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690034767) (lf 7969759128750899150860) (lf 53332690034767) (lf 53332690034767)) (lf 3408169)) (node (node (lf 12013854883) (lf 7896107278036934131756) (lf 12013854883) (lf 12013854883)) (node (lf 51132458639373) (lf 765688910721662988) (lf 51132458639373) (lf 51132458639373)) (node (lf 61029808365639) (lf 6125039690877872898070) (lf 61029808365639) (lf 61029808365639)) (lf 3375457))) (node (node (node (lf 95117487743109) (lf 1008906381149601846) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446929) (lf 981896874993221690) (lf 62126769446929) (lf 62126769446929)) (node (lf 990910679573217428) (lf 104457765683208) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1657386792527724592) (lf 8781532972581023940640) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14295474325) (lf 1117015861950873696) (lf 14295474325) (lf 14295474325)) (node (lf 96111964126363120197550110) (lf 7822338331533634011208) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904298930377) (lf 6272559594774731063308) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105565) (lf 7969885249331675054128) (lf 2105565) (lf 2105565))) (node (node (lf 720662262378037388) (lf 8412634117704157593628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113812943986883) (lf 8855473099850629562452) (lf 113812943986883) (lf 113812943986883)) (node (lf 1008928926440472734) (lf 5903633724897170210836) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440955)) (node (node (lf 1035927981531652230) (lf 8855401020266358947884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472097464460) (lf 747674506507681800) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 127008828350631) (lf 7969741119849947774998) (lf 127008828350631) (lf 127008828350631)) (lf 3457393))))) (node (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 3288637449) (lf 9150593961442522431532) (lf 3288637449) (lf 3288637449)) (node (lf 5436465223) (lf 891789696731021320) (lf 5436465223) (lf 5436465223)) (node (lf 16711999717) (lf 7969786155846221561878) (lf 16711999717) (lf 16711999717))) (node (node (lf 112710479093893) (lf 12214919222) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080961229026328720) (lf 1080980466318344250) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 118753161674760) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177905) (lf 999887084515360800) (lf 16175177905) (lf 16175177905))) (node (node (lf 3691241495) (lf 15301959780) (lf 3691241495) (lf 3691241495)) (node (lf 12819218590) (lf 7896161336625625464904) (lf 12819218590) (lf 12819218590)) (node (lf 1117015867454570696) (lf 7305577262904345001996) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248952545) (lf 972881985465417790) (lf 17248952545) (lf 17248952545))) (node (node (lf 1302559) (lf 8043735265026314502172) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 119861129461846) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332689952801) (lf 7010438369321756573716) (lf 53332689952801) (lf 53332689952801)) (lf 3350935))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 12214337590) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 972858889278226440) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960203) (lf 972859988790345750) (lf 16040960203) (lf 16040960203))) (node (node (lf 1433745) (lf 918844280247222283) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 16107044922) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 101166881308680) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 118759604551716) (lf 1859763) (lf 1859763))) (node (node (lf 5972877321) (lf 8264916049926136627228) (lf 5972877321) (lf 5972877321)) (node (lf 13624713411) (lf 7896161338824648720460) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253801626) (lf 693631310845132812) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 972881979022901310) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 125354795368476) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 131956025983066) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153045214430691488) (lf 7969714097152671875092) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3490121))) (node (node (node (lf 13221666949) (lf 954848891969896476) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 8265105215404137693238) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 720660604922314760) (lf 14698586323) (lf 14698586323)) (node (lf 7315693613) (lf 8191210137324945391642) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 1026932874287022156) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 13690830912) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 882809985133166600) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 855785095410728998) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407060603027) (lf 918820090991296540) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853827) (lf 119860458373196) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853197) (lf 7010483400919983849484) (lf 14832853197) (lf 14832853197)) (lf 3277083)) (node (node (lf 88521290514576) (lf 918828887084367916) (lf 88521290514576) (lf 88521290514576)) (node (lf 13758980291) (lf 136355548954736) (lf 13758980291) (lf 13758980291)) (node (lf 59930162274341) (lf 882786896194338836) (lf 59930162274341) (lf 59930162274341)) (lf 3539285))) (node (node (node (lf 352267) (lf 1080958477629521964) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 882793492458504200) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194343) (lf 909828290536620064) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 1080981567373705302) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 1026943867054456896) (lf 4094124061) (lf 4094124061)) (node (lf 8120967257) (lf 118753162035208) (lf 8120967257) (lf 8120967257)) (node (lf 1153058410315055288) (lf 8191327237512327004198) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663780156267462668) (lf 1035913683047809052) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412634141899923931268) (lf 8265123246295321624660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025195735) (lf 7453340366678639755276) (lf 123710025195735) (lf 123710025195735)) (lf 3244331)) (node (node (lf 6778298403) (lf 7822338316140471222316) (lf 6778298403) (lf 6778298403)) (node (lf 100344827939109294114897932) (lf 101166210834470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13208400242012121219110) (lf 7305631311597431685142) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375461)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 162730942431240) (lf 125355869110316) (lf 162730942431240) (lf 162730942431240)) (node (lf 6375989323) (lf 675621309442588680) (lf 6375989323) (lf 6375989323)) (node (lf 16711999689) (lf 972878684648833046) (lf 16711999689) (lf 16711999689))) (node (node (lf 7526974222789667537028) (lf 112159514787898) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1080981565829988410) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 855775192826560520) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 91264834125860) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 16107233392) (lf 118209782145171) (lf 118209782145171)) (node (lf 11806208975238779502624) (lf 9150539933640156676168) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 52232909905947) (lf 8191020978444014092300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 108863999836230) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489772093574) (lf 8486529212276024311894) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 12986944727638820388896) (lf 8191029990041315360788) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473729))) (node (node (node (lf 1597603) (lf 117656804573195) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 7896125297933001785398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192777) (lf 720658405899026440) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040681643) (lf 6125039693076896153626) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695883) (lf 963880280748900424) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 981894675969933376) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 909823886718533640) (lf 118211661586583) (lf 118211661586583)) (node (lf 958565) (lf 891820483057057828) (lf 958565) (lf 958565))) (node (node (lf 5972959241) (lf 9150359765465805717532) (lf 5972959241) (lf 5972959241)) (node (lf 14161600707) (lf 8486457149184428113996) (lf 14161600707) (lf 14161600707)) (node (lf 6510321755) (lf 828747003226963980) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 7969885260326791331908) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 819749694074175532) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 8855473106447699329120) (lf 13490512069) (lf 13490512069)) (node (lf 15504023779) (lf 7305658332095684329492) (lf 15504023779) (lf 15504023779)) (lf 3375437))) (node (node (node (lf 188423) (lf 1035913685262712860) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 792718200033984520) (lf 14430134467) (lf 14430134467)) (node (lf 1941709) (lf 792721498568949792) (lf 1941709) (lf 1941709))) (node (node (lf 11879456909) (lf 13690830859) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 1035944469373550656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 999903577189629960) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 101166210482214) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615114) (lf 1008892084880883740) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747322053) (lf 123158993305676) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304989) (lf 891789696731217932) (lf 15101304989) (lf 15101304989)) (lf 3440925)) (node (node (lf 123156108116112) (lf 1026915279751872556) (lf 123156108116112) (lf 123156108116112)) (node (lf 8043708269824413548682) (lf 7852392456) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 107598678076771388835266596) (lf 909808493958610964) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835))) (node (node (node (lf 1400971) (lf 100064886734902) (lf 1400971) (lf 1400971)) (node (lf 4362477615) (lf 117653516058682) (lf 4362477615) (lf 4362477615)) (node (lf 121510330785941) (lf 972865486348091400) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040911023) (lf 1071957877122252832) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 14362435670) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1035953265466703936) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 1071975465952673800) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007709) (lf 891813893100847152) (lf 1007709) (lf 1007709))) (node (node (lf 86322065875085) (lf 7822320292945868685340) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 8486511196778003169364) (lf 1630279) (lf 1630279)) (node (lf 123710025162911) (lf 7969885229540465754124) (lf 123710025162911) (lf 123710025162911)) (lf 3359031)) (node (node (lf 6912663591) (lf 8855355984270085161004) (lf 6912663591) (lf 6912663591)) (node (lf 121509793849485) (lf 104465953628222) (lf 121509793849485) (lf 121509793849485)) (node (lf 15504007335) (lf 765694402843934742) (lf 15504007335) (lf 15504007335)) (lf 3506533)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 136350985551916) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 747678904554258440) (lf 7449862223) (lf 7449862223)) (node (lf 16712081609) (lf 8191210135125922136086) (lf 16712081609) (lf 16712081609))) (node (node (lf 139275) (lf 109960223064128) (lf 139275) (lf 139275)) (node (lf 1466515) (lf 1117012562409111610) (lf 1466515) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 91264834125832) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007699) (lf 855780690384781348) (lf 1007699) (lf 1007699))) (node (node (lf 963870385950048390) (lf 16643981323) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187618913386528) (lf 117661166649416) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 104576584816600607743361050) (lf 6272568601973985820684) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3482023) (lf 118759604551760) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 8855419025868775440412) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 136353804124246) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345490593) (lf 828747003763834900) (lf 141302345490593) (lf 141302345490593)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 819740903148535836) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 8486421108292781178934) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 101165136265224) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 130857723052202) (lf 792718200034066458) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433759) (lf 1026930675263766600) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 1117002666804314176) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 1071953475719790600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 972886377069330468) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 7527091322972686172188) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8265105227498765598796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321749) (lf 7453178237092054122508) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 7969903275824812474438) (lf 3211543) (lf 3211543))) (node (node (lf 35736342732817) (lf 100067101294636) (lf 35736342732817) (lf 35736342732817)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 7969786154746709934100) (lf 1892579) (lf 1892579)) (lf 3178833))) (node (node (node (lf 1368199) (lf 10470121500) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 8486511180285328752694) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 84667764260872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177901) (lf 828753601639006240) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 1026937272333533268) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1008923970718318656) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 999906875724562440) (lf 53332287332425) (lf 53332287332425)) (node (lf 206716307144792) (lf 7969849215037097885734) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 18143888236565) (lf 10469457948) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 126457528238156) (lf 117111478853765) (lf 117111478853765)) (node (lf 8265136760400524181660) (lf 8191102043237306908684) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260711)) (node (node (lf 3422871587) (lf 11543248940) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 666609718919331852) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676933) (lf 693636808403271702) (lf 15906676933) (lf 15906676933)) (lf 3277151))) (node (node (node (lf 80999653353768227677749252) (lf 918834388602028086) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 13422362682) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 93461307228168) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662171728) (lf 7305793446681575456800) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14295408787) (lf 14630469643) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211759) (lf 1117024657037197376) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622493385) (lf 5903624713299868942348) (lf 123709622493385) (lf 123709622493385)) (node (lf 761917) (lf 882802289357127728) (lf 761917) (lf 761917))) (node (node (lf 121506840682645) (lf 109961632350236) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217785703672605851654) (lf 8855464092651374805076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8265145767599913156766) (lf 8191264172823892541452) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522871)) (node (node (lf 819750800901554310) (lf 8855392013067104190508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097464516) (lf 693631310173929480) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577781959) (lf 6494001593950499291158) (lf 16577781959) (lf 16577781959)) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 918834384642506806) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 882786895388639240) (lf 14966972615) (lf 14966972615)) (node (lf 136354878750920) (lf 8781532967083465801750) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 81605370723245044590002182) (lf 1105984) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1507506) (lf 1080989262411497530) (lf 1507506) (lf 1507506)) (node (lf 122610110881991) (lf 792726996127137800) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 972874282441244708) (lf 2023651) (lf 2023651))) (node (node (lf 1543675913) (lf 774704902110019612) (lf 1543675913) (lf 1543675913)) (node (lf 5033746499) (lf 125357748158536) (lf 5033746499) (lf 5033746499)) (node (lf 122610245001371) (lf 7453160222693544607756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7969876249829001691198) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 8486511165991677591580) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964745) (lf 123159932829786) (lf 48933166964745) (lf 48933166964745)) (node (lf 1013431976714764448) (lf 6125039689778361270292) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 85771235622940) (lf 4630618117) (lf 4630618117)) (node (lf 129753983303820) (lf 7896161326730020814902) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107603027) (lf 82468740972552) (lf 6107603027) (lf 6107603027)) (node (lf 7584194661) (lf 765696604417376282) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140957193) (lf 13422362635) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 981896874993221696) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 12348686344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 828759099599880230) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738740763) (lf 9150404801462079504412) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 8412697194487219961932) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820701) (lf 8781343810401557757964) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 999917870841004112) (lf 3326231) (lf 3326231))) (node (node (lf 6510092321) (lf 1026915279751823404) (lf 6510092321) (lf 6510092321)) (node (lf 12175256455500754599946) (lf 131956697071716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859747) (lf 972878684514615316) (lf 1859747) (lf 1859747)) (lf 3391829))) (node (node (node (lf 598025) (lf 900814492802809900) (lf 598025) (lf 598025)) (node (lf 11745452199) (lf 8855464076158700388406) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 747685501624123400) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 7969786161343779700768) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 14228217940) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 14362001472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 972886377069330440) (lf 5973385289) (lf 5973385289)) (node (lf 17249018073) (lf 7969876236634862157862) (lf 17249018073) (lf 17249018073))) (node (node (lf 51129505521677) (lf 963856087936139292) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840311429) (lf 8265105231896812109908) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690034719) (lf 8191120057635816423436) (lf 53332690034719) (lf 53332690034719)) (lf 3457321)) (node (node (lf 15235080355) (lf 8265042159511796252716) (lf 15235080355) (lf 15235080355)) (node (lf 59928551661581) (lf 909804098395127820) (lf 59928551661581) (lf 59928551661581)) (node (lf 65428391780423) (lf 6493974572352735019030) (lf 65428391780423) (lf 65428391780423)) (lf 3408225))) (node (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 1035940071326974010) (lf 132503030849709) (lf 132503030849709)) (node (lf 972894631594852500) (lf 107756703219720) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192107185) (lf 891800692518862880) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408773) (lf 15033491552) (lf 14295408773) (lf 14295408773)) (node (lf 11732412989545260630046) (lf 8265060189303468556360) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9150593986187843240136) (lf 6493920523659648335884) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1941725) (lf 972874282441506864) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489084564) (lf 8855355975473992138780) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118210990497987) (lf 126458065109076) (lf 118210990497987) (lf 118210990497987)) (node (lf 1004422578034032798) (lf 675621310382129172) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473723)) (node (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 765688905285599240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407143297191) (lf 6494019608349008805910) (lf 131407143297191) (lf 131407143297191)) (lf 3482023))))) (node (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 162730942447652) (lf 123156845821996) (lf 162730942447652) (lf 162730942447652)) (node (lf 6376005711) (lf 909804095508938760) (lf 6376005711) (lf 6376005711)) (node (lf 15504023753) (lf 855785094336987158) (lf 15504023753) (lf 15504023753))) (node (node (lf 112711552835717) (lf 12214255627) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080961229026328720) (lf 1117009263874179130) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775720983) (lf 122052099211272) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248952497) (lf 8191327234213792120864) (lf 17248952497) (lf 17248952497))) (node (node (lf 5838725143) (lf 1117019160485757030) (lf 5838725143) (lf 5838725143)) (node (lf 105015575691422) (lf 8265096218100487585864) (lf 105015575691422) (lf 105015575691422)) (node (lf 1117015867454554312) (lf 7453151215494289850380) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 141303889133792) (lf 999903583229689918) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 2214846491) (lf 8265096193911231774748) (lf 2214846491) (lf 2214846491)) (node (lf 7896134315035445444742) (lf 8412724221582542372950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332287299617) (lf 7305586274501646270484) (lf 53332287299617) (lf 53332287299617)) (lf 3375425))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 9150485880549023481910) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395977) (lf 999880487445102600) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960171) (lf 999881586957221910) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695889) (lf 954873081225707592) (lf 1695889) (lf 1695889)) (node (lf 34638307680279) (lf 16643981370) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415255) (lf 855780690384781320) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 130854232637476) (lf 1728691) (lf 1728691))) (node (node (lf 2214764553) (lf 8412490002516081475612) (lf 2214764553) (lf 2214764553)) (node (lf 14161584323) (lf 8043735291414593568844) (lf 14161584323) (lf 14161584323)) (node (lf 990912328639266970) (lf 6125012663782550487052) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 999903577189777470) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 12101460469257547055112) (lf 136354072559706) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1859683) (lf 891794094777729044) (lf 1859683) (lf 1859683)) (lf 3162443))) (node (node (node (lf 107762072780933) (lf 963856091224653852) (lf 107762072780933) (lf 107762072780933)) (node (lf 7449485359) (lf 8412679167994082541622) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 84664811470856) (lf 14295916739) (lf 14295916739)) (node (lf 7315497005) (lf 891797393983979546) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 1035940073541779532) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 963886874261880896) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 891817184522125320) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 882806693175001126) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194820755) (lf 954848888547131420) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907571876035) (lf 8412724216084984234060) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832853149) (lf 7453205258689818394636) (lf 14832853149) (lf 14832853149)) (lf 3326235)) (node (node (lf 1008894837821505680) (lf 954857684640202796) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14698520779) (lf 81371712356360) (lf 14698520779) (lf 14698520779)) (node (lf 13134604257418382426180) (lf 7969876226739257507860) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359063))) (node (node (node (lf 614411) (lf 11543085063) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 109955995140154) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 891800691847462920) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194319) (lf 101165807829024) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 1117010364392734806) (lf 12013756563) (lf 12013756563)) (node (lf 4362575917) (lf 1035951066443415616) (lf 4362575917) (lf 4362575917)) (node (lf 8120901705) (lf 122052099571720) (lf 8120901705) (lf 8120901705)) (node (lf 1007707) (lf 7969786166841337839658) (lf 1007707) (lf 1007707))) (node (node (lf 85837127663781805736230924) (lf 1116978477548437532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412670170696942895236) (lf 8412697198885266473044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025195727) (lf 7969849200743446724620) (lf 123710025195727) (lf 123710025195727)) (lf 3391789)) (node (node (lf 6778363941) (lf 8043699245025388494892) (lf 6778363941) (lf 6778363941)) (node (lf 121509793849541) (lf 101166881923120) (lf 121509793849541) (lf 121509793849541)) (node (lf 13208400238163494748198) (lf 7969714098252183502870) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391845)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 693635708220506120) (lf 7449731147) (lf 7449731147)) (node (lf 16712081637) (lf 999900282413105174) (lf 16712081637) (lf 16712081637))) (node (node (lf 7527046280383705464964) (lf 475143) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 1117010363385823290) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 882796790993436680) (lf 65426780905495) (lf 65426780905495)) (node (lf 974931) (lf 972868784883023908) (lf 974931) (lf 974931))) (node (node (lf 118209782210711) (lf 16107044875) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702576) (lf 116561655005256) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 972886383511928902) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 8855401011470265925660) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489704943750) (lf 125358687682646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025212121) (lf 693635708891643924) (lf 123710025212121) (lf 123710025212121)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 123154362793995) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 8043699250522946633782) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 82465788182536) (lf 53331750363153) (lf 53331750363153)) (node (lf 15235375275) (lf 828750302701420570) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302663) (lf 981894679258415176) (lf 1302663) (lf 1302663)) (node (lf 11437260579116744491030) (lf 1008916274136809536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 96762392346632) (lf 135804653068487) (lf 135804653068487)) (node (lf 958549) (lf 107757508788260) (lf 958549) (lf 958549))) (node (node (lf 1261056276323024916) (lf 94568469331996) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 15235342531) (lf 8855392030659290234956) (lf 15235342531) (lf 15235342531)) (node (lf 6241869909) (lf 7010456379322219577356) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 8191246189211708604484) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 819749694476828716) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 9150621011627589025888) (lf 14564270279) (lf 14564270279)) (node (lf 1876195) (lf 747678907372978196) (lf 1876195) (lf 1876195)) (lf 3391821))) (node (node (node (lf 319495) (lf 1080949681536499740) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 8412697182392592056374) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 882790193923571720) (lf 14430134419) (lf 14430134419)) (node (lf 1941677) (lf 891800691847495712) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 13691347020) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 1080980466318344256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 891820483057057800) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583256) (lf 972878685722574886) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 981870491076804746) (lf 1026906483658801180) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907840344261) (lf 8855464088253328293964) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 972854491231846412) (lf 14832804045) (lf 14832804045)) (lf 3490077)) (node (node (lf 2617548835) (lf 1035922479140831276) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 8255045640) (lf 1679437) (lf 1679437)) (node (lf 13134604257418382180388) (lf 972858889278717972) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3440987))) (node (node (node (lf 1663115) (lf 100064618348598) (lf 1663115) (lf 1663115)) (node (lf 62126769446959) (lf 125351036977210) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 999887084514967560) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317645164718) (lf 855771895499833376) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5704491029) (lf 1026940571136852058) (lf 5704491029) (lf 5704491029)) (node (lf 35738356244535) (lf 1080989262411497536) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622509769) (lf 1071978764487606280) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007677) (lf 972878686393663536) (lf 1007677) (lf 1007677))) (node (node (lf 121506572230805) (lf 7896107269240841109532) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687899719) (lf 9150593983432754987092) (lf 56630687899719) (lf 56630687899719)) (node (lf 122610245099727) (lf 8191246158425383026700) (lf 122610245099727) (lf 122610245099727)) (lf 3408183)) (node (node (lf 88859811120685952352403462) (lf 9150503889449974857772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 104465953677374) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 792716001010810902) (lf 16577847527) (lf 16577847527)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 100059853570102) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 792714901499052040) (lf 13893198023) (lf 13893198023)) (node (lf 1117024664420122824) (lf 7305793441184017317910) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 253963) (lf 109955995140107) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 14630469690) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 972868784883023880) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 891809487940616228) (lf 811091) (lf 811091))) (node (node (lf 963870386419851398) (lf 16644137080) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1597507) (lf 119860189937736) (lf 1597507) (lf 1597507)) (node (lf 122610379350219) (lf 6493929530858903093260) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 1071975470918910040) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 9150566931048665137180) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 8412724223781565628506) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890961569) (lf 7010456383720266088468) (lf 123709890961569) (lf 123709890961569)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 819740903416971292) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470540) (lf 8855355989767643299894) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553901350691461298487312) (lf 855766396733407240) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 129757540335786) (lf 828753601236353050) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695903) (lf 1035937874518523976) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503480342) (lf 13422362688) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571222) (lf 104465953177608) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 118753162035236) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437673631771) (lf 8043600157037493141532) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 9150548943038434689100) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 693631313797922828) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 972886377069412422) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 94562295431212) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 8855473108646722584676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363)) (lf 3211601))) (node (node (node (lf 1630343) (lf 819749699241558060) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 8855446061760190873654) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 972862187813158920) (lf 1744981) (lf 1744981)) (node (lf 15906676941) (lf 7305658338692754096160) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 1117009264881107028) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 1026938369496236096) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769429) (lf 1071964470836232200) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018103) (lf 8191210143922015158310) (lf 17249018103) (lf 17249018103))) (node (node (lf 18143888236557) (lf 900805692213428252) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 9150666036628746534988) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826911) (lf 6494019602851450667020) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 6644097059) (lf 7527172396562072010796) (lf 6644097059) (lf 6644097059)) (node (lf 59928820162629) (lf 720652914045222924) (lf 59928820162629) (lf 59928820162629)) (node (lf 129757741859012) (lf 7010456384819777716246) (lf 129757741859012) (lf 129757741859012)) (lf 3318163))) (node (node (node (lf 81000833945388945089052676) (lf 954863185621057590) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477585) (lf 954875276826345530) (lf 4362477585) (lf 4362477585)) (node (lf 121510330671253) (lf 96760244764680) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662171696) (lf 882793493264105504) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10537312389) (lf 14630871130) (lf 10537312389) (lf 10537312389)) (node (lf 35738356211743) (lf 16107044928) (lf 35738356211743) (lf 35738356211743)) (node (lf 136904298930389) (lf 666609713080860684) (lf 136904298930389) (lf 136904298930389)) (node (lf 14020074998952721350716) (lf 7969876242132420296752) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 121506840682637) (lf 7822338307344378200092) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768226848774) (lf 9150611997831264501844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1008928926708973726) (lf 8781559983183671934988) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359035)) (node (node (lf 1035923583015338118) (lf 9150539918246993887276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990904631520952460) (lf 720652908340805640) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781927) (lf 828753600967917590) (lf 16577781927) (lf 16577781927)) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 954863182198341686) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 891794094777597960) (lf 16040714439) (lf 16040714439)) (node (lf 136355549855944) (lf 891795194960723990) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1187979) (lf 524299) (lf 1187979) (lf 1187979)) (node (lf 12349489300) (lf 15301640250) (lf 12349489300) (lf 12349489300)) (node (lf 135804653084887) (lf 891806189405683720) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 104465953177636) (lf 2023635) (lf 2023635))) (node (node (lf 5972877333) (lf 7379472334386467536924) (lf 5972877333) (lf 5972877333)) (node (lf 5570617411) (lf 126457259802696) (lf 5570617411) (lf 5570617411)) (node (lf 120410684874907) (lf 7969669056758351577100) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 891817185193279550) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 9150593952646429409308) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 8486529214475047567450) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397716005191840) (lf 828750302298767380) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 900805696441352220) (lf 4630814725) (lf 4630814725)) (node (lf 129754184654988) (lf 8265096208204882935862) (lf 129754184654988) (lf 129754184654988)) (node (lf 5704933443) (lf 972859988789870600) (lf 5704933443) (lf 5704933443)) (node (lf 7584194637) (lf 7969759136447480545306) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 954875280248963148) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 1008918473160097856) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 118759604551688) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7305703377987562766374) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 8486484170782192386124) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241755165) (lf 720652908609404940) (lf 6241755165) (lf 6241755165)) (lf 3490073)) (node (node (lf 53330676293649) (lf 1116987273641410604) (lf 53330676293649) (lf 53330676293649)) (node (lf 120410416455883) (lf 136354743648356) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876069) (lf 7969849205141493235732) (lf 1876069) (lf 1876069)) (lf 3424597))) (node (node (node (lf 1138699) (lf 918828891043889196) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 792721498568917000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1648379043718479918) (lf 855785095008075808) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14161191059) (lf 981902375571374166) (lf 14161191059) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 1008926169741606976) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901717) (lf 999907975236206600) (lf 8120901717) (lf 8120901717)) (node (lf 17249018041) (lf 891803991053746214) (lf 17249018041) (lf 17249018041))) (node (node (lf 85835946946058649289785356) (lf 981870486714056732) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125908377182341) (lf 8412679184486756958292) (lf 125908377182341) (lf 125908377182341)) (node (lf 105784551419033653416149022) (lf 7453277316283856453644) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522857)) (node (node (lf 12013887651) (lf 8412616112101741101100) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947140) (lf 909804098797781004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61029808136231) (lf 828750302432985110) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 112710479126669) (lf 1080963975187660854) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 13690830906) (lf 132503030833297) (lf 132503030833297)) (node (lf 990909030104334484) (lf 108856349065224) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248952559) (lf 7969885240535582031904) (lf 17248952559) (lf 17248952559))) (node (node (lf 954848892909928580) (lf 15033171979) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015575691422) (lf 8412634141893413404744) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008925627905638600) (lf 828743704692031500) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17181802716) (lf 882809992917844030) (lf 17181802716) (lf 17181802716))) (node (node (lf 990879889489084556) (lf 9150503880653881835548) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007083520195) (lf 9150666041026793046100) (lf 127007083520195) (lf 127007083520195)) (node (lf 1843297) (lf 6124994653782087483412) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 3288653861) (lf 119858310889516) (lf 3288653861) (lf 3288653861)) (node (lf 1062970472097415308) (lf 792710503452475400) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 135805189808295) (lf 828759098526138390) (lf 135805189808295) (lf 135805189808295)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p31082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c40e47a7903e1eba3b3c81f0ecd1d2e40f874a8e17201c3854729902e1ca23c9c8170f4d1e463c987908eff1e4c3bf476b8f261daa3afc7930ebd1d463c987508e831e4c3a047e18fc61f823e1c7e30f851ece3f187b28f4b1f8c3d2474f8fc61d3a3f8c7fd0fe11ec63fe87b08f471ff43d147eb8ffa1faa387c8290e1d1e163c287f68fb31e143ec47b98f0a1ee23ebc7d70fe91f563f987d48def209c37b4821904a1bda40ec81d0ded206e40d86f6900b208c37b480190421bda34dc8050d351c3e400869a80231c3c008470b8e160042808c05520214076373901c9f8b15447e24fd78d823f5a13dc06d04f50f3603783cc812701a4049408f80d2023a0fac05503e907f602a81fc83f301540fc41f780aa07da0fdc05503f5086e036821a9ebf01b47af438980ae0e22088c0530221045e02981168233014c08c408d80d20232045c069011502460348090822b014c08a411380a6044a0a5c06b029505260358148829f01ac0a7438b80ae0e2a1c6c05707190e1e02b83869eff0cac7bf4f4580aa3d12833c19d0eab014c3aa50658b7600ba3b4c7fd0ed1418e06581c4a0c3014c0ce8110a0bf196c11c505d8cb60fd282dc59720b3166437f50578b2607221c7c057071d41560d0857ca0a715e42bd90518896149a3c1c7d70f051eae3c287aaa09f018405f8225007601d2826c02b06d1410e02a9042a097067405d4763870212e2397c76304250276397809ca0933fe403c50478b36072a822c25b2041410e2f981f6a083012c0338ff720591ffe3ff87930f220c5281fc4830af940f618e83bc90331e6c3d4c8190f5140ee0368255017540e613f80baa06f015412b80baa06b0e8421950338322018c06b82ab1fe140c60538288a05b100c025831d205940be025902d87360dd2815c7b508691cce399809ca05311d4283502784e22bda394c7290139200e07d847e8eaf207c401869a8e4b1c943ab47818fe61e027f3c21d05011c26008809d1fce1c22812c0ed05411e5e4038796a0471a047b742fd85b20bf23d0c7850f41408634082889ff33fe404e472b8e5602727f4c2d9013a3fa409f501fa0260c5280ec52d08821564289501b8ab22eaa80cc1a505a5405e173827106291de640f8778a02b1ee43c287268e4b1f5c3925013901a1e2a388c7110f71404612b81f4a01f1b44806c6f71016207c40e475d8ffa1d72369c6ab087a137c29786d28e2f1c5c3e1500b9f32162a3e6c81f0f991e1e13c830e8eef1ddc4148786901b203c40647318e6202723dec81f0f791c6e187871b0eed40260d283089fdf032c7f75007884215e27efc0a301523f7a802c2110ec702747f387628ec3205c3b0500383a6177c0f74753900e1d4a7f8c04d013a3fc4085500190521dda7ffc0b706111c7e40c871e9ec31a6c37b8f6110013ff640c87629ff7027403b8ff98e52205c38e4ff78f421c4604e87110e651cb6396809c8f3b201c3ce4ff582e607127f9c31d091a0de239bc8070e6d3fc639b88070e593fbe03481731fbd1d163f987449fdb0a94180474390321d0a3ccc8170f313fae0a0809d1fd31d0c7f3c8190e553f960cf8fe384b20c120a6c06b02993f8605182808eab036408847398e721fcc3aa470d8e1a1d5a0a8c06b01c205427efc04101151fee33b87158e2a1fea7eec06b02a10c0e20e857c86030c0c05a83009fb702dc1824fd9869a1dd62a784788e331c643ba4fd789da1b927eac1db03ba1aa2369c4610f861b4c38bc71710253f4e29c81b30b151e1e3c383109fa31acc3674fcf827605827d4cfa90eed1c4e40687130f160c3a7e6c6b906de12427e5c291053d3eee0d68fbb06093f2636182d50dc91c6e38d87869f8f09e45044fc5888613b47e04fc3888615447e0c0fb08f53efe18882b31f7b1e1c3b6c8290ed93eee05c857a9f7316243de881f0fb93ede0db83109f6b151437f4fb382120aca7d8c74d0f7f203c3df47cb8f9620a43a4473f8e2e1cfa7d7c05d09a230fa7d6c7bb1f5720a43e54fa9905220227d3c0cf05013e963dd87c790521f1a7d1c55300fe070c0bf4fa18d7a1334084849284f7097c10d41b984f606e418a4f9f8a9e195c1ac83f49f3b19342a283c707e93e6e36785891f33203440787de9f2f1abc261843b08bd3e5600b802b06c515de19585769f2717ac3544f918e061c143104f8f814e02dc0e34f8d80ae0e2436283869f171e7c7c4c7f30e713e1e1c48f858bd617d43544f83815a02cc0174f818dee1fa44078820896b1b1425a8057082e0e227bfc057082e0e1a7bec6c10ae53dee37185069ef3037c22a4f778a960fea7bac69d0d4612da2bac1a10ae91f4e40b87d2839b152c1ff41c9839a028c0e44f738cb61bfa7b8c6210c361afc3544f6f819e0a227b6c25b0cdd15de0378417079912ee25d869f096915ce2bb80b70ae53dae37b830f103a207c3c44f698cb63d9e2a986fe9ecb14447b1c6f70f963d86414881a9ebf076410d4f5d8d561b442e4880b0fcf207c3f34f5b844e3d6637b87690ffa208a7abc65b1eab152c37f4f538a5a144a7a8c0df01d205f27a7c6ab0d6a134c3694f4d8d56138436a4f4b8d561adc3694f49888e11240174f478c8209d433d42db8dd20a3c17782e105b53d160ec825d03f93d0e29686e70ab211042884f4184ea19041134f3f83da081a367c6ab0d9d) (ReplayFast.packedGroup 6 0x2b4054806f00d6461c2bd8524a32b1adc807c6ab201d464e3bd9191901a1b428c7c43d08c145ee037806b0a8645ea8c6c68f08c13ece35e8fb2a31710ec26384609f4b14f435e8109098e03bc2498fa508c14626011801501fd45ee22285268bd317a435447fb8ff62012450c8050fd6171a444c8a1111108ee11d90978156027c1444d97a12e18d26a2cd451b2d0ace35b82b29a8b45ec6d081591a8938c63bc876e91430bbc4504d979b2e38c2159c2b30d9e1c6638c8814a30f01bc03590509f7f0b8435b828f05de3efa8c2c71708c1460e36086e4a303008c0548110a1ef43dc400517fa23e117a8bec7e70f5e1a4c2e44d979b2e056c697517b82aa055c680517984ba07640fb51778086023a8bac41d103d07860ef81e10d5145ce3e687dd0b1542b619190ac881f103c18e85df06f145c62ef8376a2df151489a516d80ce1034394516b8b06161c673516980820334117808ea2cf033c0cf80baa2cb152c1f486fea2c7033c0d080baa2c3107c1c6515f8056451c7a480fea2bb18f489e42b780a60ada7e0c54d09d2110c7e048c5a2ba228c19e88c4a2bb0cfc19c88b4a2b70f4c1e88d02a2b30b9c13a8f6aa2af19dc8aac7151021454e685812519e1436e31c864d079900463d58010856f015c25d42af855e1a4415b476180660f4c03b43bb8a1e0eda109c71d00e904f612c82808007103c12680c107a601dc38e87610f260ee41dd8003001e436c09e8212a2a31f84410514f80da097c05d514d8aee452e3268632a293039c7ee51478b6e451636386a8a24f068c07081189b1b10741c64d87882e449a145cd8b1b1a12746c34235846a033404742838516029414151438aa602240c1514184b20c2289fc4211ed9251e4a382e914d544f62d485c8a27710ec2608460a273152437f51378a9211e289ac44b0a4544ce06d8148a2630d34240512f888a3f62896c44508f144ae27b9118a253192437f512786560e221b5c7010dfd0d861b0801b06d5449640287150cf5448e02183eb064a0d8a890c6a50bad447e3e18820a23b1c0c37f511b8a5a162a88cc543088a11ea88bc3c7219944563de87e70b8e1a5c22f51138a760cfc1f15111866e3e72887c44508fd443636484bca2170d4c884c44308f9441e38285a4a20b110c23d510386b2175a880c7050dfd43fe2d78630a1fb15141e38520a1f71d3c41050f98f86204c36750f78f7e118287ac25f060943ce0de858c87c310ac31f83e0a1e316cc2d8802ea1c714e487150ef89ae117c19b83fea1db1114290503984fa40e286ec52f21b943ae80983108383070c0e080baa1d303ec15050e78dee1a2c367500da01a1b3a3e8c7b10fa14396033806108560f82871c06300c2438617490df836e058a86ec43d0a29436e033840f0e51436603480cb017539162a285269bb30c8c1d583869baf010c04647f79bae063c3fb4dd79bb2375c0cb8e449bb306540c881991bb11fde0c981911c291c7e38f879a8f07013424687f71f16042a185c5b50c610bee122830b0e621e0c17d50d7817e0f5401e8822a1ab15340c150d39aee177c6b5456f8ade112c29050d1834603840a445a38cb60ff22cec5a30df61672867c1a30221433622585410aca1482865c0db033605a40a450c9818200f41ec8078a107192c84150c78292053407485209feb033c7fa50c5833a072a861c1ad0af541962de9064a18314242be467d8cfa0a1a85fc069030142f62a886fea1770cbc19686a8a1730194125872f0e66003c3d08372a16f067c1824fe980ca092c7f4472f80ca092c16c872ea16b152c1fa50b39fe60d8a858c291053942be20e838ea15b0eb41c450ab8d0e1bfa854c1ab0221429e12d82870ca61a0c37f50a58c9a18da851cfbd061d428612d86810509412e029904aa13f02d40e2509d8a9e1bfa09fc2d9032204fa84dc6550479426607f80dd0539425e33790958b6a18da849c4eb08863f62848c31906e5423e33380baa11b193c11e508b81b20462844c11300560e1a843cff306cd421629d86f6a10716bc31b50818c9218da83fc41d070d41f61ec8076a0f7153c23d50798be20e3a83bc0a501460c1283ac02d06c941ce246810aa0571ca481550718e62197e3eb865ea0df0c8c1c7506d883e41ae1918388a0d30c641ba506383521d52824c7910ded410631e87aea07b099c182503586460eb41b350338c9a1bfa817cf810b99400e37b879106213fce19483270d513e1e13383069ea70b440894f41894a20a61d7838c904f1b8c30f482582e6418a168c6c905990b2e16586a105a1208e0309048903f015c7c3481d8816410225ac4b5096d205e0629034901f019c81e4807849e40ca3fec05120051fde2068ff28feb101481745118dce14422e5c6ad0b95173635685cc827f018c09f407980c201e2108c06504210506031814086eb01441ba407580c201d21dcc06707710dce028837286f301441bc437780a20dda0f7c04f03dd042e026810a876f019c1db43bb80ce0eea03bc06100ed118e357846288cf1abc23344658d5e1192230c6af08c1084e0328212877b019c1de46d18d561b4228ac6e70a29144e37385128fe71b9c7a942df8dd20b7a16ec6e905b91b5635586d488bf1abc22f47e985ce3d022e7c6ad0b9d171e35685c68b931ab42e447c9901e1f223b8c80f0ee11f8e40787e88f5f)) (q (ReplayFast.packedGroup 6 0x142405780a100a6012428384750396396c6218251188a30b46068c2b01aa055403181871fd5311672d8eed188a046c6074eed816202bc024806301ae063c403872b1fe21d0c1528141060e06cc6314c4380a6310c614811b18e1396e02a80531862305408d8c5c98b333ac66a8523226a11a427e4c41816602bc02a8053009215e464c8c4119de09442ef8e5b18b2018c0c791989cb700740578fdc90e30e4c1cd8105016602bc4388cd51cb63bb42bc48038aa2200a776c5432251396e1c9839b0732334c1c88506990f0c741db4871872221c472d8c869cdb02bc00e8f670295396e0828506990f0084009839110e20d8c43d8399016602bc79d8fb50af121c61c8887b073221c479d80b3015e15e42a186fe90e30e4443d8870918f23041b788c691a7015464c8c8703fe32ca44dc89b18222fc40ab8c0e9137226c5fb81591889226e0ad815517e921ee01080130ca621be2ea8364820b02bc0508f3d11a61b8c082886f039621ec1cd8393197211d4911487b8dc63822438c4710dfd21be1c880b10142015c02a8021002621bc65d8ec9249e0d9c30782891dd921be1c880b101420154010801307360e4c6458cb906ce183c144920c9057493c65d41059bd202bc05081cb11a61b8c058810509e618543068289105648544378e5a90570154029882b1132226c08481ed1bed20ae05780a103960154029882b242606f4084887b1bed20ae02a80531caa377c084922e820b02bc05081cb11a61b8c79e805700aa014c024882b112a21c47318e5518c2377c20282ab018a04140848e5f1f0e39b41288ff722e146fe32291be9b87015c928839b0742370a928c057183e0e4c60e522380a6488a927c39b07423c22926c71f00ed492e01080130baa0d9a918c63d237148b632c86fe91a748b405780a1039648c446980531c520484743523191a648b46754f3b80ae33ac1cd8f3aa453015c029839b1c42048473f4ddb8876117a469cddb2452080c096812511a537a636182d5240d234e05780a1039602c40298de91bba48c4144861511a548a66ed8f3d015e028402b805324520b540e5924b187630b41cc8587112a183443d524b815e02840e58ddb0162048c637923118b6234c0ff86150512317a6edc0af0142015402981cb1bb630c40918c5c9bb701540298125025a376a924c27906293afe02b805519223a2e74582051d7d491e3609232a48b015c02a8399074a3242921c055192a3a341028ec0a483490426084d51155490645884c311c121be437827910fd48fe0ff9205840232c2469d2352466234a79ecf3d24624814915c0b3015e015c029857b245615e291ecdf3190a0484728523b9826047c61752399866047c60b523780aa014c64b8deb9bf6048472c4d7f80aa014c6f58c31025635fa6f5c055024a047c60a4c7380aa014c63981251bd548d691a88e109c622aa91ac4cd09a222c2919c05700a6110c25c48d391a6137426c88b091a7234c27188a6a46302cc05786c10af53cf69028f3d00a648c4713487b90f607b447c523180ae48c42448f38a463014c9028057097623849188899015e02840de81cb18dd48c6029920500ae12ec4708899246202bc0508053037a072c6f4523180a6481402b84bb1132238405780a1039606f40928e86a45f238c0f68878a45b02cc057805700a615ec2bc86c12457112c25c5229815e02840e58c6100a6489e65f81231869488e91092231832014c912c11b1869488e0298c612443488409081271b0548866cf811d1bbd487e0f787390215481690e86e324094876057921b8142072a90cc1211cd5485e0298c410556333290ac87b037a21ba44ac8b1037a2252909c8e1037a2262908c5470dfd483e07d82a29c13015c0298e0919760484731520d98f207fc652520b8406080474952098cb2448414e520780aa014c14882cea40b014c7058cbd0242399a901c057197608047504eed80ae32ec1018eeca4033ef418851ff8d461a9c0f151fd81ce03740be51fb8aa211e28fccf83071147de20f8388a3eb02dc05381ca8ecb0fac385c3250799074601d824d03a2088c38587650421146e28d8fdca3e73f540fa51f1889a0cce19986a8a3df028404f8325008a00ba8f6c24903dd47ae0ca810a86130a941558309199147a62a283bf0add479e1af85d6a3cb06f48f1d0eb0da943560bf90d501b63f728f0c05503ee009405d51df90161f9c2e347cb8f96058a8eec44323b71b2435451d78c86475a7ecc4f91fb147662a685a0a3af0cec2e3445b8d2e116c2e651d185d647428eac3c707f9474e2d782150c6547463238073100a1ec41f251cf8d9212ca8e6c29501ea0a828e5c34706ae00ba826c0172099472632282e703ce09c411651c78086024a84ac06f00da42528e2c26b0ced470e6458ec7072e3b226ffcdff1d7a0aac77551c18a7a03bc8c551bf83ce173a33ac4290ce93d862d486ad1ec146f607682a2a3771a9c14f51b9a2a2162a8dbc4f1230546d603780690c9a0fea34dc69b23671f0c22f51b18ca21bfa8d7c55307f546b6324866ea35701bc03690829b2b367c6ca815719fd46a6034806d0479469e034806d0cb208f28d2c06900da08da8d1c4f508f1468632786fea33f01a4035855101f606028cec6b70da11d8e3628762a33715242749104a33319843eb8730a32f366c0ab8cf6a30f) (ReplayFast.packedGroup 6 0xe741018ee290fb080c417403b8022061c082839100ae21f466e882f19b60e7c6678c7f00761c1424f8da28077015c63f88d500a630ec66d80b10092008400985a517921bfc43d85d51ede0d942e88cab079e45941f9865b0192090c66c8c05080600ec430c22510c2208a43ec3910162015443e8c9719ca0e4c66988d5190a313c2d286ff10f63dbc6094861820e2182627c055192e1c1424f8c1383fe32c243ec39100aa0e641ca8c9519a2320c43e8705093e303e0ff8cae90fb235401080130dfe175443e4bc98042004c60748d58042004c23b88d38a960d8a44cc057197632fc1cc8cbc9103195437f462591ca226413a88608ba3313c9238616807f11d42e840119792061c08283910042004c6d3801119ce0e4c66a847506c600fc440870511a6127e05880a10511004608281871792369c1c8858f0b2200441c980210026127c6098cb88ba300fc440449f8dfe125e37181d18c92192c31041038cb21954310403f88ea492a008c1870b22163c37f8bc9197a1b8c1c880110cae3792008cda7179204140c38cbd092e11d4668831909d2014c61e8055192a02840248013093e142407d808d1906302401f81cf00c20044671851d18aa189431480d719d20744650401180c20c64024840b07aa23041db81030021127e5e48105030e32f424b84e9016602bc2be44978dc616442c783910a061bfc14d849f092e492c3548cd10ba2388c45fc8c5117e0cec46a4e238ba2379632986209b4f2f2402b818719be0e446d34dad8a5e463a6d3c05719761b8c2c8858f0dfe31fc02b80551922324c6d1c1ff19552f260c3805700a62f241d083971e72387c2c981211cf9326e02b80550736480c7644bc9820a2f240c34c4380aa30ae76d82011d5d30a6733839b1cc5309e73a839b1ced304e23a8c0f86ce0d8c32b888097930e4402b8053004200740098bc908ea0d9c1b180ff0cae3d9c2cc8591181e0484711839b1c4d303e742839b1d012f2602b805317920e6c7978e170b2630aa5e4cf331c32164c0908e76978f08047514187830e23f247dc3910c410c7e100831e905f015c02a8ee1248a3b7a18fceb5074a3aca082c10500ae017460f42ad8a5e202c3de84668313015c60f80551b5a08046d3410580ba0c7c0c4810509e233ba0c4c31f184e061c64d84830722309424b849f0312466c2c78591188506265e48055182a014c6068bc70722012441788fb184610140c48c0f055230a415685d91b46305c02a8c1503fe304a6d1c6810c3d0ab641782ad11f1303e05780a1018e17a20c4c053181a02bc05081890bd3072c60842ad9cb62f2402a8c1500a630345e3804905520ab4614828d0bd10c7e6138391063e041491a850518490c7e02a8c1500a6303405980491b4630446118dc3080a031c474836f1bca396c18f806100ce018c5f88c21181e14743b24e5b80aa305405880a104a2090c6149021182d0c7e0c487310e1a0c7a6f2c055182a073c609431f821207ba0eac1d703aa1c3a156c72d0f3a0de40068321063e3fc41568de48553177c128872d0f3a0de40068321063e3fc415682a91bcb1b3c38788089b47164c677cc2519370e646114c439846370c184d24b0dfd061e2bf81871886308c2bf81871886320c621830898af1a8c34e84b8910300740098f6701fd1e963d288128613061c08280b1015e01540298c95187a315c67284e109aa132446b88e724661b24184888098af061c1c881052052141c2398c57195e324c8558c998c42187c2d685d6992702c405086850c4219641424c5780aa07fc64a4c43830e0e4408280551886315c8148c9319320e5c1008eda9933015c02a82011dbd324e0c38c93072e015c7594c939886315c1c881052052061c7574c718b52171a62bcc57073a061c02a8c599d6e08047714c5789c6061c02b8f36989f1b149194c458a9e4412621c18700aa36bc212c2011b510a2e1cb8f0a830f061c21283a50722041405980af0a0a15ec79d4187884a0e841d281870722041402b80530516487491490291c2e30ae0908e7491931bfc32b865111910a2e21283a5030e02bc05080530516072c6154c418baa1bfa145c12702420a2a615c05700a6379408e8da290fb19341b24871878e18c2212c4e30849213e28e8578884b015c0c380af01421094217c1cb18cd10960c3805700a630ec0828cdd072214142418507084a109c217884f10e2046c60f487180ae337423a847310e206cc07d884290e3015c0298c3b035e01546488cdf016602bc32983f50dfe19fc2bc8ce10a1214741288eed18a1213e1c8810500ae061c66e850700a630ec216811b0366307c07d884e881f196c04483fe830f10b4486839b07320e4408280b3015e061c2bd850519d5061e2178427084a0e6c438867f0d0e10b46208187081e142405780a100aa014c0248c991862326c644851d048e324c033831d076e1eac399818903963172207c44b10fa1474207487d816202bc02b805319de12f42ef86c90d8a0c1c90b887c881f120c28480af0142072c6158c7118d20c742078819076d30ae0de889c830f0e44216842f084a0e641cd839310e21bec33f8c410a12041405980af014201540298c590af6120c6158187191e30e466b8c4f04a2072c7764c2b815e02cc2bd8483016201540298c3f192e48ac62b86c9100e0c1c66541878906))) (q (q (ReplayFast.packedGroup 6 0x165c2cc859319be1b8c37f8103080e015402b8c91016202840dd801f04860944655867d19c1007e143805500ae32440588049003e1cb43a981870436327a143c05700ca019c64f862919b106ee05880a100ae004c06080c9180a32ac0478653050d061e0e98249072207bc2ec861f0ca2187205fc6a308fd00d601a8010807f1e941d3403580ae014c61d80af0142046c2174011830e00fc02b88d1007e061c05f801100ae0ab424b803519b6161447e4035807e061c2e880350dc60e442f480110aae015c02980bf0a0a141c23584bd0d8a230415684970906158425f8055082222fc0dd83930b0a323c66b85df11f106ee02a8049192a2f345e78ce90bbe23e4483883103760aa2460c0b3016219bc313c6490cfe1bfa24bc057086f3194635839318cd0ab60c3803f0ba200d405780bf0142071c1c880fb1ef502fe0c3803f006a004405880af00ae014c024857f055a232446a88c1017e333c6338c3b183e41640cb8cdb104a101c6028061007a03041ec88d91956090c21b88230ce608846708627193d02fe4608391017e319424b9058817f0c641c98411118202cc05880af0092174445f8c6b032e123482c88251812236465780bf0f420de42ec85df235a33a246cc6851edd02fe0308243017e1cca46ac187007e015c46848c9830e00fc02b88c911a332ec65c8393197923260c3803f006a00441c888c10dc606bc2ab85a10df21c1464c48c1803a004c2a4854d01fe174245fc05318721f661c98c3c8e230e4445f45d19b86308a156c187007e015c02a8c91191e0e4c64a418780ae01540c382ad07423b7c15683a1030e015c2e845e9803a004c23980ff0a9a141a156c187007e00d41c880571e121b8c15685e91cea165c2cc86ff00ae015476c8c9304063bca2f4c05700a6048470b42ad80ae014c70b921d0242309a0c4c8110da9061e1cd8397188600fe02e8035030e1b8c1c882ad0a0a004c010803f06c611d423881890022155c0298c0d091a1c4438285e90b411c4646088e50852308a156c0110aae015c029803507220084009803f06c611a425e86a108ea0a8201fc391030e00d41568475007d1586029818d032e30b2218cc930abd0ab615680110312104402a8053184636246d78197086234241f883f30abe080c6d9455fa156127a218c3cf006602f42188db300aa36bc05880a10092127c1408681043a37441288822886301541018dae855b00440c48411030e00d41c880530736303424682ad06b210c42bf8f7a886315841ac8e5b00a630340cb83cf0722012421884370182031c5f88c1107e23dec2cc88c8886f1c4421b44318862157a2b0c06100ce2fc41f58c208abf396c0298c0d032e01242b08732855b06241cd8187006a1b8c0088053181a12341e78411072200840098367055a1f6472d86e300a630340cb80b3009217a460880c7086e1ed43e9916d0e52157c61080610a121d945f845e9897e06bc90e84e911ce04cc3a088150da90ab60c4839b002202bc050857f0b0a17a20c4c2ad03111f663388620855b061c01a83910042004c23a8363007f00fc3ec86e10a06445c4798187006a11d4009802107220d8c01f86e1066e12fc46c82ad122521f638b86d490c3015c02986a30d3a12f2417c6ff0dc2141a3ecd0290dc200fa156c2ad0da9061e01a8057030e11d460c8db9073636ea0c3c055030e32f45e38ecc830f00444178391030e00d42ab805700a60e6c60c887d0fb2168436e8503020a0a723ecd24b10c21bfa2b0c7d90ac120be02b882f1e1921f6010801306c600fc2cc88618dba141a417c057193632ea0c3c391006a015c37d8471105e061c5e48db8905f11c437d8bc91831061e37e83910042004c01a847106c61bec2a28e6d07ce00442ab805700a60e6c7058f111c861234287829d11be041635386a1097900ee35a86ce806b00d40088057030e0414430887d00760c7e18f882e90fb155c0828861056e0e4443e9241073a0e64242839511a211dc668487d80aa21f41cd8c5890c302bc0508175038d041600e80130a9a152407f40358022015401a810510c223546588c9703fe321246ac8e10aae0adc1c88485246a0adc46a48e180ae155c15b805319b6337461d8581090e238446ac59b0dbe139c473486180ae218441788d5074a080c77c48d580ae20bc1018efa91331234474459f816202bc183418780ae061c2cf8dcb074a37222cfc39d0736373a0c3c05719de307a082c057113204141ce839b1e29041678783a51e1900d600880350d0e127a01ac557006a167c1c88557056e04140c3923510fb155c15b805318da339461f8585091a23820c3c05307360e7474181211c4904161c88557056e015c01d923524523cda01dc557056e015c0298c6719ba45ac61d848711c100d605780a1208d00461c880b1020a061c008803b10fa00d41cd8397073a23546278f310b4a3dbc43d86fe91ab23547984c4f807600d40088861873a0e6c02a8ee304063bf201ac105030e004401d887d00ae20bc01a83a50ba308047594035905e015c1c880b100a6012401080131c423cdc1d080c51e5a23542d28eb5006a2f2437f887b0baa3dbc1b285d11df60f3c8b2865b07e6090c79a8d6d08062182609c26b04063afa43ec70510fa304c02b849f1df20e9477d4c138e0a0e6c1ce849f1df921f602a887d0736) (ReplayFast.packedGroup 6 0x3d2a74cc35d0bad3a5e0cd80ba9d170d741ff4e858ef20b6a740c63d0ded39d613c91249cdb09541444b1390161b3a41fc011107d05860db81608983135426b84c11625396e6d28dcf0b0a374a72bc54d21a9393e29f91d09c4f13948f24e2583223fa2397c1910e5d1e0e0cb878285fb092c17e481d818a207246cc2e511b1388e06790c49c4315148ea4e0b882645c26f2c0c120f9374612c91669b8710ec7d24db98c7e4392407c40b101d1ff612687fc9b4f15248d14c1f83b6307a468c40311a1213e0d3884e9b13166490e440f8aa6103a6b6c64f23a533be2a591b499c706740894ce18a6a44ea66cc0e1219d328632590fe8a37069c28d45e18bda178264fc703236d326e12e8f5e918714b429b88c299271084640c261017531be6378c8104063a62637c1ff040232b2634c42b0b11317637388f498ab1c5c7a74c5189ea166a627c4eb08f1310e0f386452279310612b81fa9843079c3228209227a1d6e3f3875a983f0aec0fc4c138c7a171a607c69908bd302686d8632980b19ec8aa86d4979310840d68578928f074c8f64907928e0b84172895a91f70b84172895c91f3152423d48e58d921b1c1c548e3963e0cec5aa430389520c0a28dc0e90a352386222852291bf069c89948d98a663f3a46ac6a91fe6234e2dc802e91a30c6c1e883b6919317c48fb48c781d2147c7ee41039d16080c08148c1833a2092427c419109d22fe32685bb078a18c243dc2810caa0a22437c0cf038a072c140828910c71534430c7051101217e14891f0905f036415e81108bc31a743518fd5092f095c0fb44318086022a1d4c4c7099a134c5b740358c86171a00fc6b30b52477c368401180a6007c01a801107520e741cd8e248753014c61f839918790c260ff8c2e850f154c0c1401180220a1c37180ed055b0b5c121c291054107462a7847e806b004408e803483770e4c673403580220a1c1218035023606ec24b85970b321bfc14382430dc60e440e841c783fe31f20ddc6e3072214140768391015e02843718507088611fc2a881c7092d00d6008811b002206ec1568011023a0e441438243006a1b8c0dd8337097e007c058805700aa0ea464a8c830f462044184859319ce123421886c510c218048118c0e88631b5447343099906015464a86e30a0e11c42188c0e806b20bc90e8243097e06ec19b8011023a0ea43d1881100aa0a1c64a86e3003e03b42c98ce7091a00d48cd88e311ce17843674035848616641c88035061120be0dd82ad002120b6297843d08bd0ab608e8c6a8553202c297843d105906ee008811b003e0e6c1c88243050e0aa4156921d17ee1b8c0dd88628c4b07fc62e42ad803e0e441218287006a0ab42cc885e855b0e4401a839b00aa317437188c88553007c1cd83910486004414380ed00e220bc1568625233613dc1548c6907a621bc7cf8f7710f61882437c05518ba0e44010801306ca231c3018c5b03fe127c62f42a988e20e4401080130b320aa4038864d1eed189690e862490bf1bfc43d85d50dc61882312c47107360e4401080130dc618941b285d510bd189603883911f3e0fec43d88fa855b090c00f8287105e11c41c882ad0c4a0e6c1c886ff0dc24874431c43118be015462e81ff18b5217e1c880710862316c11f8c5f044a218c213885e8c4b008400983e910dd0ab6121801f050e20bc23883910c4a16644608021055918961218011003e0a1c41784f701da466c010847100e20e6c1c88013117e0d942ea86ff0b221c14218862518dd22fe417839106b23e448b24625847e317c2468624905f01c41cd839100aa00840098363249622fc1f3882f0dc6230462e88c998b610c40ff8c5e918316648b2482f872220ba45fc3912496008400983631eee3dea44cc7130da920c68a8858c905b1ef422f47a588aa1aa2121c011023a090c08f80108cfb15ec67545e98fc21e3a121c01f0486334c1c98ce48ba3195c7b342438022046c63680af0142090c0e545618d3e1a9c1694243872200d400f801101da046c6368ce5080a015464b80b1015e02840248021002607140a985610df22364925887b0baa32c48828365048603247b483cf07e61894605810700c200e47fd4561803e1bfc2ca82b7113233aa156c013055331041b24287a37a00420ddc02100260fc4143401f803e0ab415481ba863f09d41738314855302c47b78687063e48742cb82a8863f015c18f42ad803e0ab402a80571cae0804727442f8aa20d8a156c01f024e0042143c47106c509462a283fa8377304c02b8ebf0207080474b401f80ae014c61d8011003e040c08d8c668207487402b80531876034c0818cdd037602c42a685990b26336c66f8251105a0a1c1548caa850f015c0298c3b032e101c02a8c91016202bc12180c91fe20a941558307198d094602b810319ba014c61d859319be065c66d84070b32034c0dd854d00aa324405884e9050e31440318251055232ac06488071fe23fb466342a991b21bfa128c05700aa3244058824304a232ac8118ce0850f015c66d815300aa32441c880b1009205ac60286ff00c200e4060924b199e41f446c871d1956090c39441bb815e02840e241878d920b4a081c05700a6047c61d401f8022015c0298c3b003e047c66e40358042004c2a488d2803f015c66d80350022014c61d8cbb0722042408d810718ce)) (q (ReplayFast.packedGroup 6 0x3ee2984ca6305de2a9297fc64f04721a0497f530781c612e25d7c1ed175d4c1602980af060a0b2a72bc1c1017601f472b530388a6148a980c6b50d662e4297fc23d047201f412d8288a5fb386477752fb811208f297cc3250bad4bde26e8b16a5eb4bdc26e92f4a5ef2b1c2688aa8a4af491c92b52efa5de2b42978c4df25e14bd62638aaa8043004c010805706d20eca979c1af0b494bc62698ac6a5df131c56d52ed89be27e2975c4e709be2c3a943c43d0a5e4a1a974d01715a5385e9748e169c333864974c4dd098e2c5270ccb0f09a22d8a70bcb6109a22c3261cce1918720e6c70b52e7897242a425952e59556042450d485980222162971c0a501460c1a970c323071543be35690eea5bf13bc2d25287a50e206a954d2a904594b7616b829ca5b71ea43db52d98e0613ec2d252d7814e15f296ac55108f52e1e2698b868da72de43698ba0a5a7132c5af48d38d8a1aa42dbc5b711a54b46936802e91ab1b1446a418983121722967c4eb2209124e22084928da7409436952cd889a16dc92e5015a02a10ca389c2750e254b2e82c882ca5931e4c38e41898fd60622963c7c710114b160de8c6d023a379a249c6bd0212124a961c2d7053d124e2ac8492a5831af45c552bf867e0cf45804faf8f8620b257ec33f15f9124e249851295fb0cf457e4a3f89fe2d745838faf147d3cfe3f7875f1e7d4af616a829ca5772e742978b70850f021414352b98fc6457295bc5350a5a2da23efc7e30fbd4ad62769104a567154c95552b1867a2cca8b9c52d099a45cc7a152af85ce2cea956c11d1c094aae329836aa5531dac3f747ff8ffe19ea94fd29f061d17960f685e48f9303ec0c144938f92124a953c02d08a94a9685d838ea54710a41ef44cf826a133a582c4e3099a2c12588c4dd098e2c42950c0a70af54a7e38a878ca53b09e4602529b81ca045294cc27913854a5e3e48f42a52b0b9c0de9217a42e1bda949c2730ced4a4622686a8a51f10ac1398c04a51b4094230528b876a0fd2944c2d51f954a1e7d58512a37306f48dc528581ee0a827dcc339084e13547dc882c96cb2d9402181809f4311042ac8fa0a50709d433b50f98d6a43e47cb50238d6a408a59dc1bd06292c9e59d8b26a503155c28847f3887a1fca5b2c17d0302032c0474b2796ca14dc2968b2696cb2ca42988b64a28b16b48a24e8b8aa6195c0428e8a9f5b2dc42708b0e9f3f13945b8487d90fa118a58ccb1915952dbe138830e9633138455443bf877e0fd2261c4190af5130626184c11f5a4a02267c52f1f3d130e2678b190985133e5ae8b6f099e2c1a58cc4c509b62c42261cb1909862e22777cecf197e080c777528196c21324586527f8d6e1acc530527d8a0a11e293dc0fb0aa249e623f92778d4e0a82793c4d309ce2c422c3d2771e4e161c73952778b06160473752759ce23c942c28f28a17f01ac85f5273839605fa938c17d0302032c0e550e7902a439a522c6b50d6e2912937c5b30b5a47e2920c44309da11e2862c1350a293ce637392409e671ebc3c483148f9f110c86247c98f921f3a673cf331e720e5c67341618a720582862c4ed218949b636385b90d5149ae02080cd01152e6e9358b9b0a66267a935c52d0a72265a932c6a30d3e4992934d2690a5a14dc5a25269969a14c45ce526792be14b44b0526583e61802806c6ab2019498e2a1844508f244641929261808a0d9292fc07321bd497636286a896972d2c4bf8537133d2d2e29f85391695496e92d85370a7225ea92dcb470a7e266a92cd259169a14fc4d052598a6e14e44c0525796d214c459947138e261b4292ac6450f5d46ce8d987eca4a714bc29d8b3ca4a316cc2eb524b8c860cfc8bf52478a5e14ec5a252458fc61e2a920c43d22fd48d619f9114a467079c7ae4b3b8a5e14ec29a8b3aa45f152c2cd51d1a3a21fb2915c53b1009178e1b784cf0d9e20443f885e2a45316a43598f5ca42f1e4480b51cf8896473a90ac0cf213e0a028bfc6af22fd059e0388166a4271f143a08132a41b04243e28741025d480e3628381096547de0d89016a3e31acc368433386620cca8f6c4c509ae2e1a4c3c43908c108ae7ac822a92f3175c308836292ef25e48f689770a6e261a8f6c5390a7e2ca24bcc53b0a6a14f44bc51e5957214fc4ad51d5836e400a8e9c26b047147463e18466a37b1ad456e51b785da0c3a8dac41b0d1146b6038823ea3470cfc8c7c643003d447e88f8466a2e33e042e44d3d84ce1a22699c06100c634f4699860500c6018448591790bbe349a8b6c6bf0c0145ae3628600a2cf01bc7a4847908f60c94079802ea2cb06cc4b1515185de3a8a89dc011117543fe00888b88bd317a418a50ef8c7a4082872c0291fb9436e1a7840ea1ab1134017501fa03e1b3a867c55310161ef487750c58d8212ca83ec46520b31f0c3f64f639ec64372823c0391045408e262900ca0431ebc809c80b0da93fee0db81669fef43ec0b34fed8f8611927f5c5a90c7a2282418c42d10613fa636084f309653f3e5c58b1b14b63ebe0848fae9f5b132c2708b049f4b113c3544f9f887a43747d6845e9f33113c086910c9f0f44544054f5f819240aa79ed0130da1168638285a09e773eac86e4f35816a072a788cf990da93c2e19e8f969e13180430683869df713ec2cd4eed869e175a76cc35107fd3afe0db8ea3a1d6) (q (ReplayFast.packedGroup 6 0x49ce33493470d1148962b29134a44314bc2988ab8a43748846309225183148161b78b9485530aa43288b049fa31b9c3748a9685530aa46f380f30ca203ec85f81810306066c90d8fd0a1cb19446f380fb217e3f467d2847f0d46175a7d2c35f1fa13e5e1a5844708fd3c56332863285530aa43018af9142a379c07986510dfe141c13886871d3a353c8bc8f149ef71b147d24f1584e248147614ee7a1ca086a4bcc6510bae01144bc4e91813e02a49394e8b8eca2dc429d8b4c8553180c6f386510dfe16bc079867f0daa18cc650880b10262054107806d0fc21e443de87791b0e44ec2d785d7066e0c947488e8b078e4bf495d82a9054203b423389f916e206f49744e91864a0cdc1b18045250a0a8c0c081830d4e0a343508135109e06bc7bd84b31e2a4c6c7484d6780de4ce26b0cea91de208946b349798ca24be44bc4d4f9a9e3b9c6b082231d393a465448a9b0a6a3e5a6a7cd4f043e08946ad4d4f9a9e0884748534d8a6a163278acaeb156e2b143b28f14a697027c0558280a693033c0e55303828a4c0a8edc44b23b54cf605c933ca68f095412d8632a1571944855533f84aa086a6f3c5530aa2151c37d933f0b5e19446f353458346044a9a1c27104193f8605a8fe0a6830b844e0413da0ee04f299fc5af0ca2175c3408ca10c660c9412a83cd267b029c1404de5807a379299dc05d19a54ce6192802e9bcf175c6f38325236a0f326f3cca10ca216bc97f8019005a25e26c5cde71b4a30940908d8a9bcf4cdc61f81271bcd4cde08d811d18d94cd61018ef6a6670cc41e642cf859e0b340d48112a3fb16bc8fe4b6f85ce2dba96bc0a325ad130e2618526a65310741c45177954e0bbc53240f38ca203cc2eb85b30d4a4ca4034913b250a45da998c6ab20414cbe2d785d6a65b0a448ed4f539ea60b2a995c553078a0fd277cccaf1dea0e5c77c4c2998523182994c0f30ca24c9e2d885d6a64b050c29145918b2236fa991c2e305ce29ca98ec6c722ce1aa298cc32323f1482e19192fc8bdf17bc63c920b1d113c9e2728f269dd33bc4754821f1dd14aee95b92baa62f0b3c989c0e50d514c3e32886871ecd4c163648fa4a5ff18dc334821aa2ef0a84217c0f1005d03ce079804300d210bc89183eb22ee02847e852fd85260a540174fd186963f428b3c29722cd4bc602a80b126094bbe05b8388894f129c24d86a8a58b112c986442f8ba603cc3288ca10c6e19fc3348f67043600b4021842e9cb7281c4ff855913f917be72d85eea3fb4bfc3195167853200ba845c26503ed3f4607d8d6c9f9f06f47dcc5371e293eb698792709e2b109c2c64ea5828a149a6b6d1cd05420a4c01747658a6a14dc59940f3808603cc32885af194218cc6b69123064a085c3b291cd1f05396e10281ff19152f2617782e11d451d96891807d008601a43b2913b088a154405d9167028611d49878522885f10bc37f4b19a5e24bba568c6c9089e0a6435440f381e6183c5684b058a9a4402568c0f30c9e19fc34086ff15a208fa51fca3f15d3137c7d64187979215e42b981ab030d2b460bc82ad855a0a8a55acb05156a2b4426a8ae8960b2c6426d84d7155d28fe5918b8309aa2ed2154caf915e62b4c57182a91fa1164672d8e1281e74bfc3168217042a16bc32785d70fee164430286130cde07dc0538421083e0a2411f808301e63e0c51f8327261903ce7ca8551089203cc37f86dd08f528fe30980b7262a3e0c193834b160a05e437f86df0dae1b7425992fd21163a9451f8b111ddd3a9633c8eee960b0d2c19380b70c263a948fa811105420a8c35086e3097a2c9c7e78b051f713a96361931c9cb704746654b058cf24b1472d467989b22c122f7cebd241632922c8d2ff0c5a19e42a393230c9e19e42a386ff0e0e4bfc10a82171e2a07d431685af0fee175c03693172626181c2f780fb008a43341b183271fe64c342c8829b1c321b2e7678cbf04023a9233ccf150c9e4bfc10a862d0b5e1fdc2eb867923fa181c1d683b10cde108498c80d901ba12ec36553199e2a4c62990c6cb0d5147f630f8f950bde154422480f30dfe1aa423d87070b3247f278ad2ff0c5a3c542a39321264705142298526a643193c97f82150c5a16bc3fb85d7042e01b498b93130c0e17bc07d92fd808a4c741b14f158cf203c4789c29905411fde04491ae8cf3193c2d785d72626011497f806d042a085c98b85ef0c0e17cc2f8866b0bb218b489d802f064e0d2c7f98679047e0a2405190f51cae3f742bc82910536044428387f7097a13047828f131e2a3c3c7678cbf049e207233cd2ff00da085410b864f0b5e175c98b866b0c0e17cc2f7913b2626011401783491fe60d2c0768337041e197403e822f02f205cc05d86ff05220a6c383925725fa167425f93210ff2202c36a8af916462d6c5e28279085219e2990c7790f7a119c98fca4315120b6c56952fd8b2215b497e5313a5fe01b410a82170c9e16bc2eb93170cd64c4c98c85ef0106181c89d802f263b0a447f9510d821e443298dc2e105bd3e5e53a8a911f2e2a22989c21500da193c11f82890142028c067931302f6151c7ee531985ae0a8a98bc66f0c3e02cc8e553158a9a447206ec0dd01be1aa2989c6ff030607043835311834215ea987c1a102f9168e2a985a2a61b151c290530b839605ea7dccadd156e2b145718ad30ab2) (ReplayFast.packedGroup 6 0x2982a0aca5f15e20bbc54f541389461264354541193aa26d417789c0895f12a42578fd4a81f39a463081251bbd35ee7a58a5e9a2f16a42f349f7824a04ac0968d7a84430884111821f1a2d088668982211bdd27ce4f989f6a64b151c9924dcda81e37341ea8d08a81f0f641e88d06a81b10d43dbc7b70f520ee23fec2a50ff9502e8bc823ca81300341b9540798824e6c78a54059caa37dc0908c8aa80715e48c380baa80307dc169496fa802260c26e896ea8031344263896ca7ff290c54482ef15a54ff65488a4d05de2b724a1cab705d20b844a153a58dd229d20aec15d2391275e32189d68bd306f42f4858a923f0b9c174891e8a2f0f9c28b93a4a7f700640168366a7f306dc46c525d888649729fbc76904514fd6037806d21014fce21d84c508c1426e32b909aa7e310f40778460a57b3d2c7d482daa2731c1489c519789ea441a84dc54f06b24be2444c06900da426a436c88910d945662a086fea17f193c84a49018c7a46ac4804f338c824562715c07307c9366e72f81211c0d363e08e8db69a830a4495e4d3fa32e363a63acd3f1c5605646cd417b80d201ac0bd80a9013e072c2a690be8e1302ac0548304827314e417286e9036e3cca09bc13702721c225ffc1591a812fe663a93f117f2087c5ff53f18442088c63b478381ae1e0a9f7c44309d212e263acbfd18ea089464e513189f244c21b5c65506d502fe2a78359017e440a9f6c02b08a239149b3852092b72b2c29c895aa4cf266429c8b9c95bf499c29c853315bd479e32c91e6a7d708f4066808ca7d345e42f08632a7cf18f433b53e58aca166a2bac51d0ae91e663cc8794a49b03049b483d324994f8e2d488a0a7c3033c11f50eb8d6e43aa5b6c4e516d94f7e36382d2a7bb45ac1c08620a7b7193c2da86328bcb1aec2f24e859d0a1e228e9c2e105de0b6c187820f23a54f6603e823ea7af09e49eac2ef27a71ba41708f6aa60f4c1c97353d183ea076c14e53cf84c647ca9e6ce4511be148288ad11516254f2e641839d1d6541d600c9074a793010404953c785ce0c3a9e2c29305393bde1d08ef6a78703b41565177a2ee00ba8b1c42122c54f062259332a6bb07b49ae53bd80964ef29dfc27913e94ef6026805118754eee22293849f371ad42ac8f9a846308c414153b5a33615242749227808a11e278ac5b51e2945569da9155244d4ee62a8847e989f110c62753b78cca0c2a9dac15b244d349e0ad81551a4d4ece0c580c70e654ec635d81ed26ad4ebe16d82ef0e354eb62a784809b3b1abc29e87ae9b2333e46c881571b39489e6a181551a5945560ac8e2e9c1b455433d4e05a44e04b40908e0c9be737cc09681211c0937ce9d68c32985f30bc0968df2a75b048c6584c2f990a048c61753ab8cda086431953a983c2086a9d3c4190a3a1c2a9d2c4190e154e8e1948364a73f005c9cf42dd851e0b729b3c1a70291379e0d58116982f4d9c6f38c16a74301940318d28a73f00ac1b2539d8c9e4c524cec99d037a259293ac7030b49161e2c39274a737076412e81f4a7334db40fd80e5016a04429cbc6bf0d8207ec05a8116a72b49c49c9c19d02f94d160709344a723105c195838ea71f06f40d9895ca71b4e3457581b312d14e360de81b113414e2e12d90311ed9209e1d88826a6cb192c9b25389882a198a9c3c6f904714e161e38e44a707036408a538184ca07ea9adc4df26b5446e2ac911a8e2f1c5c01d4c518a921c14628537f8a7a4df60778466a6f7151c1b55213a426119a9bcc4190799281607d911893ef27dc26c8a0493e7139426f89f2a36b153c1ff4667a36a199c3185377879614829bac44f09714dce17287aea1bf0a3c29c82e521be0bbc3a4900105b94086355853f05d240829b8c19b02914dbe329865b05054db67ea81f8a6d717e4856536988160c741b95073832e41ca9b3c127024236029b2c5af0c6523862a188e09be704846f9536385e20c3a90cc5370f5d383e707921919814d861da863098d314dc634535f827640729aec28f05613e067c08034a2ab4554368535b8a7a40329accc8b0bbe32ea8c2d1850d9d4d5e14782ef05611a0e32a8683047d058617481609df7152c77d42fd83220bf278ac6491e29168e04485a2a5b3152c96c53558cb63a62881c657220538863268e209b7314dc6dc52258a824892981c547260544b62a1912ca4630364671515f805a457a85cc19121710fe6356923085f7062c17d43f787f21bf41fb52558d5a49528bec6ad22f94d4e2988800a6a301147ca80fea69f06c47d8533984f23daa987c04506c543ae87586d09f6314cc21e80ef08c23ec446c516384b6458a985c1b70a72162a6decdbd197e047470653058c66326c3004e9180d601a474852f980d201bc1fe5291821a488625c9329096d45de8b39304a15701ac034809f01524c2a564d221157a14ec56442a98a8e0aa279cc52f1e71379e093811b186525e621e84648adf06b418242a9a61a149c2b781a7017503ce07982a912f21944987823e92f303cc32882a9047e42ac07982a91bce194411f85510d02174c650897905593cd60528f34a1ff066c7ee50e5a2ee2be26b1cec5040232da1eec3dd1ac5379e328932e91631b2494848ab8522451a154c2a9097e379c32892f901f6441458290e521fe004445884cb11554be63288b05147e0aa2974c4e51651))))) (q (q (q (ReplayFast.packedGroup 6 0x34148218cf10b0200a424184891a16041c5f8812119ea164c0048d07027e2072004c4190ae9001e014800719f203ac1319441000e33e40758263208633c40cb85ff1a0a12340078cf301d2039c2c080d1005241cc39e87a11f163fc40328067001233ec68383790bb207f431782c90d5104fe2ec81f681d734042ff8d0501a2410c67880eb20e61cf43d08737000e33e40cb848d009a16047c58ff1286e510a075c00719f20a948218cf1032e00a40fc875303e9001e8218cf1000e0aac09f8d00800f17fc68280eb1a1e177c8218cf1032e12342c080d11f16001c7f8413fa84e33f42ff8d0501d6343c2ef813f05fa0a94183413f8bfe34148218cf101a2095412c8cfb1a020aac39c907281d7509c67e904319e2065c2ff8d05091a160406882fd04b63e2c0758ff1054a0aac17f8d0081d701940338cfb0c5a341a007c13f19f250a40078d0f208633c400e802305fa096c7c59265001e343c8218cf1031e018c2ff8d05009a1604200841b08421ccc6838d0d1a121e8418e848d0fea0dca007c13f19f250a4007813f19f2410c67882591a020aac7c580ea801f3e2c8218cf1027e33e407582ab1a02003c3c040eb8bfe3414209904319e2063c2c08063009a1cc4386813f19f2177c6e6400f8bfe3414209813f19f2177c821813519e2063c031804d0b0203445e98bd5054a0a6407584391f161cc43998ff10e1a1e84247942703de003c0e781d506ea1d6402e820c827f00a417d813f2846125c67e413f826a0bec39580290e860974131825719f6340467e914d027d1d0e17d87b68e5717fc6829043003a008c01482fd0802104c2088d0f1a1a09940fe80bb053203ac229844f25ad0bee7c5904319e217642f98d0f009a17fc6828413031e160403187310fae198a09fc5ff1a0a410c6788063031e03442c08ff10912342c2468d0d009a1cac3a1813f05b2054c17d905719e917fe8218cf10bfe251c67c82ab1a022fc415282fd060e09641018cfc928f17e45f8802b22a6251c1c451538bfe0a948218cf1005202e40fe8cf905560c0468045ffa08633c42c080d1005617fc200841d082e34346838d09032e019c9c48ff10906121c6859153075e0e2a8a9cbf10bf23d022ffcd0900564dac1c385ff1a1a454c5f845ffa71200ac9b583890bb20e1c2278483208633c42c080d1032e101c7f88063000e33cc67c80e70bfd251e8218946a2a7410c24e9152a6d7410c5f88947875e454a39cc739128d4996a1e80baa2b73fc48a6c2a503f11f563ea8562a087038c1504f8ba71234226e6c1ef039e33da2ffc5fb0bfe1aa23dbc02903ed16062c08241005207d42c087b71a1e094c3394d0382163e2c9b447f587362fc23dbc581048200a4821458199f2093c680824105fa0c12258c62b0d5112be17e811283b7456c2578d0d03b60774a098d0b0b02343c0ec802d24ca0e249b583911a062fc43db914d08963f5425891528f6f10246838dcd0fea0c6c3db5265882e18e28adc02d071e4e441c58401083a341c68683af075a342c5f88d0322b6160418d87b7102d487e14b926524d91ff668081990316343467a80cf1a020654678819119e603840c58cf505fa044c0e585651fb91fd69c48d071b9a100c219478185fa0c1a126c24d033206346808cf504b20bf4437424d87364e242098051049a019404e87331f121e843fa87810bbe33e462082a5243e33c4246940920e51e06032824d08261fd402893890e621c3439987a107360bf43c0837719e2120c90f8cf90ffa045a3fac05127121cc438687330f420e6c17e85d90fea1e041bb800f19e2120c08b82a503de50caa1ac24d042144fe89f8cf904ae0a2289fc5d90bbe44fc68742fd85fa2fc2a14ccf703fe33f29d7c7b908650bf617e8f419e8233e29c4c0c517e142865f88f41840233da414c3932121201e17093ae8ce750a468046618bf207da17ecbf105fa343c67b8205214233f217ec2fd1a16454c096819d19e90bf633082fd19e9198605a812119e233fc3308cf9058607eca1a81f50bee126c7ea4661816e50e40908cf10186061402581a91a02094c0d18cf300c61cc43eb81ab1a1a4e242ec85df1e82341217ed439009606740cd81a1033e33c46798d0d1a020bf467c8673288a094c0318185016e1ccc4038785090612343308d050bb220a217ec12119ea013417e9445818a34223c0c48d06ed0bf60cf8d0104a606846868415033633cc0318185016a027439987810f0a19cc33085d903f645e415282fd19f519ce05a86711ede33f43398d08a143028c2f9908da14245e48465443801233ec1bc85d922f1510615281f498131464604543583ea00a408a521f84ae07eca1a8cf68773100c18d83b88ea71764684825d19f6019412b8cfd04ca343c02682410192102433991988017065402682ab000e1cb47f88753001607ba003c005000e487a7afc6731ebd50fe0719312a87b2fc4a1dc0cf024233d2a1cc4091a1150de032824b0e5950d6100943399fe0b0c67c54318356044aa17c0a5014e19baa16d42719f150ae1618cfea8530afc67f542783fe33daa12c4051a11508e0648d08a843081467b541f875a2322a0ec07d03053cc6a0e8cd307363cc2a0ec393072e3392a0cc6452831506e4d28b79153e3ec45d054198c8627c28aac4df09ca2daa6cad1551b29505e5798aa105de) (ReplayFast.packedGroup 6 0x13e489750a19886491480b509f851e3eca847c6af21ed423627b811301b2039447c5081a2ae1b42839c53b24691ce635787388bcb16a42f2506985d24ce282bc2e910013cde82c85c698ab14f40778c5527e517fe2ff8f36a0872e9409d89a89b37366c65b503f8d8a12e22b8c2a9079202ec2b893249eb30bac039853f1eb208b2584c6ad0d5e2c2281bc61101e540161e393cd08a603fc02280411c41345626f8b6296bb18dc3188b1184c219ba33cc67916222c1c2688b5c99ff0194802422199fe088468a502d888a13a42b29225219a0c9425ad0d10969409625c80d925cd3fde1808eea9fcf175430d4fd5853a3e2e35086e49f1311b437f4f418c961a9c997846f0541394e09d82dc905f16a43cf44b38886441423c804506ca00ac1948323096612e40d58111105e4772726cfbd05611ffe0db87fe9c97192c99747578dd20a3c3ab4e05880a10d26fec31d0d464e126f6cb231636132c58a4dcda0ca4202585d2bf16160cec5974dbd85221aa26c1c1210246302a687c1f303c5343622283c7279a11fa685c5f32701246e685891d05c2246a685c2e705c62502684c2eb05ca26fa683c05724153416357911e9a0305240a781a70a4133fe03882211bda08946fe4cfda1760e1a67dc019005203fa67cc0a5213d33de07b80f10b6d33d6022908699e7032c0484cf18dd24dca206c2ef156d0eee20683ba82fb05fc020817c98b7200434985c681bf037c86a456b8ad6167261ac29111564b425f8d0f1091d2f5e17290fb11b12f560658bd3808202325b6d0bb0715251e8108ab68aeb1bf42ba88f3a2420a8246ac705225121ee9c681c91cd121c697e86a8903b15a4992480f8c9a21c23fec02d0436098445f47f78b7a0c72312c7f70c4a317c1008e528c4b081431247f79c9a316c1018e4a8feb4aa42e447d78a9e4aaa3dbc6530e0a3d52334c669211d1eae97e82a08f3f0cfc01a435b86b607423c0c6931eb91d660d883110f2214fc37b420d8d1e1a2c29e90f6807f1d645ce803f17421acc5d186b714a21ad45c286b10d1a0a44571818913fe0a84076820d133206c4174829d0f020b0c3cf86d51026205439f879102660c5402e8279162e182c5d2479f8d662e8c35a8b850d621e7a3c0c2910f024f7c17691e30f3f139c26f8b1716d20e049f7478181da0a4447b88f30202043409784bf09be2da4221913701fa2352097c6d5025e1cfc409420d8d6a2e143478fc116d2137c43e833f066e103c5a2418983ce191413885c903121fbc3c8875f202e04b4106403f8d662e8c01f81e90c06181c5d28b1709ce017436a88110eba082c13c8ae2807f1acc5d185ad0d6a2e14358860106da0e0458b8781066e139c02e803f0da91e063598ba30c062e9458b86b5170a1b3464c87810c76195c5a28429253a2b8a3c0c4db0f02110c5b44781897e136c89b8b688eb31acc5d187590cca2e923acc65d0d6e294414886b5170a1acc5d185b523ba2da435b8a5105221a3c571827909be1b5440588110f7a1c5433b86f125191d4e94f86768e7314f439c474784ea4f1a39cc0ef21ed0ea61d4873909be13945ae474589be2db23a1c55922e51ce61d48b890e670ea426c8b608e6315645c9472b975618f45d94723834e3f72386cdbd0e1a360c0958c348e1b049408f8c188ce7422c31945ff9e620e8466e45f797ae2f647fb45e18c9232849d186308b033814a07457586960d7c23b8d6c895f0a5407882a084570bac32380730a7e08aa24bc34d2759123e32c85d68803193c9ed82390cba47121dbc55124f90de621d833f0a76117a1bbd02508c50dd61739254863b0f1c85242fd81fa0a8217dc6f907e90b3637386af250d097632d87f6849b1a9434e82cc8283101c0cc87288003101c06083d30a1e05043a387450f561c8c1db800100ed076e37d818283ab010c6b341cf8cde106c31b400f87820026326830a800f003c67e8bf10012001ca1d8cf0800f0024003825d17e2428467c81d50d8a073c685849b1faa40448509432839f00240e78bf0800f33f4003942c839f073c67b4007800e0bf4a158110827f0c8c1c340098012003ea108bf080132fc467e80091a12428467c82570bf2076a004c00f17e20bf40048cfb00da40dc7a04009841e00246838d051a12003c17e824d19f2178409f8638849b09345f8902d0f363ff40e98249103a411468787fd286a09647f34009801e0bf403790370011003e17d86fd267a428467c85e128160c742fb9277001e1aa218ed39b04790bee05c887b01721bfc3438288849b002468485d922f233ec17e908d1a1e095c8f082fb1a0a2fc41268d0d227e1a14a05933c85f7095c5f881db1a110b267ea81f684cb14747ee425d800e12ba12dc405072641a20edc25b083e076c330425b83aa0bf48f041d59882033c67a8cff0586048467841cf825a33d410280cf19f904fe13285f323c1041e191941e81d7193c11f400f857633fa003c5ff1a0a50940038009a14233e2003c009000e410c67882631a0206543a94007800e3434004825d19f601942c0825719fa508c8218cf1009a098c68081950e661eac00780b901a200a417e903f22b5003e0078cf30bfe3414284851d101e341a004c0091a1217fc682904319e203440148bf107361edc2ec83770f3e3e240fa82a523d619ca004cd09000e34340078cf30bfe)) (q (ReplayFast.packedGroup 6 0x1c4600888b90a0e153438287b72362228c45a8711231d224632c90bc910b06c4751487f9176182c484487980a627dc43bcc2d023e304243ac0fb0901215e02a820503fe325a423c6e726a520d67918e148e2f022432d823e8b3f190c88a4595898a1c5c231c53d28710b2e32185a91f010ade17092fe81672274059805325e2167c6cd888505de2242059c8a7122602cc23181af113a0b2c08488e8816702bc05081c503961534059913b00ae0ada231c0af014207140e5854d016644ec02b8463056f13bc15b859507661bfc2ea864d0041118e05780a1038a20d40b980ed039606bc05988a7113a42c469f887910ee28f4367843b101620543de879127e6118c29d833710ea502c3db8857063e21fa41ac0af0142072c0d7913b00a61c347e584ef110a227445380af01620bfc48982cb105204249fe42cb9f7e2242059d13b015e028402980b30396071427a80fb0e1902ce89d88a7113a02cc05780530b02488c70484eb09ea03ec47e81bd1bbe0b2c473848d0af6383a165c05311fa06f46ef8581097e382402a9405016637a441a82cb240e0bb435886cf218620547078791091a0c441748846906b34fc36788130fc221e441a848d1fa537a608482ab108e0ba4751490d81f646ec9dc48a79bd2229a462cea71d41229e486913a8e23231438888a6921b02c430a80a105122274057805500a60c1c486888504f237fa753c5df1d4d50ee2a4859a99e314cc6785439898a376a9e0c05500a60b5c14893dea6bb081464b51979e46384a7f5c549232d3a5e3568fea9a7f1ad435b8878925b0b8c172892c9a4b18c431b8261275124c64d682eb126112062a884808ceb18fc33a471985de4d7438c91f082b7056c69f4c7580d63a5a0adcc7502b605546924799882e4f047bf403d87b200f41c9831904b61e641a04d3580c2019c69a54358a3210649995433a04e284aa16d2d70b3950ae36484b918ae1a9c8bb4a1184e209e450854298d5a1abc5bb528f8d6a4a3aa13c6cd075150965c9827915b945de45891769e473c8c24684871e413c8e79184891e510b3617282cca8471be42d254218d52507e2298451005d22ae19888aaa81f12ec2258578a817196c0e653e58a821c0c9f251d18b4a06842cd50fb8e0613c42cd43f188de3de2124c3f11bad08463748aa683a7074c12482109b1f193c2de82170c6520a66c78cb68e3f20a438f90c8992701b4649496192c225527afc5591629290629f853b12d928f651e84c709be292a51eca3d09a62902708c4091ebd20665c184d91769102e205881926d105860b0853921f51fd6173864504e2079c3fa4a0b8a760cfc8e8879e890b12142438e1088630fec21883f493df27bc5a88647141527be322864313dd502634093649ec3190c7b053f1840a0c529f7c41b0e154fb631f881aa76f16a48eb53b5878e00229d6c2170b7a078a9d5c34f0c3d39367268310a74706cc26c8fb0a1ef1ab431e8cf09c630bbc85193b08b074bfc71893b0859b10f409d86e9059a43dc2c18bd6a0af18f482b477785de1ddc97f48d986464ca23a6c1b309ca23643a6880d0da94e868b3802f0b7a47728abc64322ad4e5e2d6848e904703044114d8588360f3269ecc1b024a3612606c1231819096618282591a794e2631f863d16a54dce10a863492c325844b4482387a6208a9b5c443226d208e2018822a67317ac85651d58a72475299bc2ef20054cbe3749330a64b2f1413c8af8a62f0a2411b52ff85de0b72974c98d0a722dc24b0c2ef127d12d622584b492b7256c29e853512c14b7e5c0853517654b4626f92e8929b06f40d8894c896b12d4290411b9b6e397c08d8e06a58f18bc35452bf836e43aa954c24f04963aea94fccb71d3e08141008eeb18823b1244ac011112944d64ab81bd12e112d622584b522690ae615c830091bf237c9b8859c9a03340429344918d6a11042ac86cf258e1242947c6b714994a3635a8b84a507190494150738c8641ca943c52f27e149f61e193eca4ef1b0c9cb50e18d66345a333c6490ccd321e29c90e08817102c64343b987a20ee2414c405105149ce2bf803ea4df196c7da51318a9e44c285ac653216949b62dc93aaa21713ac8854efb8e063bea876c54321d92f560b98bd4a4cb19249db525f80c24e82922c443276905460d18150a2bf009c8af485f8d92217a811c6af20451a6e357869aa173014485c42a988960aa214cc299262d48d632492fe830f10840c350e78d56439a917c647251d4876173925e8bc71ad42f14f098d7e3c22905d05b243947ae08f9336a3c319249394e17a5d6385a8efc54b25bd0f8629b83e0a33316c493743bf8a8a0efa8a7c29724d93cc6191832d08fd32063188637083e3202065c0cb1bad3cb620b8f7f1e57126440f42fb8a960bec2d24f0d834a453a667c199233117fe2ff8f31073a0e641ca8cd08bff17fc66783a3073e336a667cf2b074a333a2ffc5ff1e5920ae4158f0ca38b152427b87030b3545ce382922e84c7098c0fd4f378b52131479b51158a6e0cfc26b9114a2b713947888fd2a2af1aac400900d0fc61a348eb4f879f0e1b5267fccff05bd12ce27684b31fad454e32a90bc9b4b03bc6d2514d8d7a0dbc2d481ed0bcd44fe2df8618a2431aec9ae500b875e232201dd00b0075447e2a88c4e9e6f3cdc6ed5105a01a1b3c34991dea1ab) (ReplayFast.packedGroup 6 0x2c5a7e0c975156e3afc58d4fb585663ed45144fbf8a9616927dac943081a22164ba8885156d3e962a891289f370b8c92a4def879618c2159c40d14520acc7cd48f981f637bc47c42b394ea2adc1598b1b09ca0b840de9150856729d415984d31f490ace14782b302123e967e08b149f3728a420686210d6e4e9453a8b1d161e2adc1708309147e2c6c7a591510a6a202c0d7900d0ef2495432182dd13c62c0c09a8f818112154c0bf4f658e0e3d9a7a4c65d27b9235e2a988d69e7f1b4435b8a28943719ac33680ba881b3c8c50d8f23081a299a791ca7505de28a278bce1319960484738497192e20c2a2fbc0730bed3c3e85d881e9e1b191494a4ee59e7e310a753c41d19f900ee265803a8f971f2c28a44938276124a751c6fd047d3a860ce81169d2f029c05b81c49cdb154488c847b0892211a72bc2051ca1102e287840a908f211c0c041d38aa2074a70acdf31cb9383e17781bd2402427a705c52d1f3538260d484bc819b08e411e80cd051137fe9a293949beb33649ca4def81f637ba3d0c7a105a537be35392c29bd333ec1504ddd8d6a403a6e8c0730fe937360f38c4304e23cfa649c1b1214100460088c929b6b0044a154d9b802250826c4c011283d360600891769aff00449d04c81802232022b8c0110ae135f60088f0c9adb00446e647ab80221eaa5f8c01117e1037e00880de8b6f00442db48d38022234a67bc01119ed15d6008857490e300444384c35802230d2334c0110cd1075600881d49acf004498e4d3f802243c2681c011280533060089162855300441544cb58022359a64ec01125f932260088fa498eb00446b64c738022459a637c0111cad317e00891ca9863004481d4c178022457a5fdc0111ba12fe600890389627004486c41c18022070205dc011017500be008802e947b00447a449d7836e446a4e1c2e903620c523acc2e90eb100ee2ac803a923f247c4ab82eb138525c67bf860092d719144eb49138a7a14ec4b549098a7a14d44b8459fa18e149201ac53b067e167c346868f236600d247ed0731625227626f889c91cf0ed493248d78112168c0c083b5218922e62da9304916f196c97d48a780524a9a44ed07320252256359900e90ff0b8474b48798126471c020847e90cb471c72548598022507c9bb802e90af1aa4428c01120c91d4e13c875286f31e7c82c8378909b0cfc55448498c9a3ed2423d0ff0305211632981cc90871b9c7b2483f833605a40e2442f802203dc217427f8022022438b827d04fe154c8a1818118ea0f0412e4839819e39b2419c0d902251e86a1f81128e7b16d43278639193645b2388c5490a0519f6345869523090be67878ecf0bbe3c5a0f5c643108d074e07d90e90d4e11ea0c7ceb919d6080477240b398c233042c28cbc8163123433e40af8c9e18ca050c28f03d60be4158402180420a8202ac53f201d014e1cb8e7c80431a9c47c40118042004405986e3278202c40578304802709e49f3401181660084371889d031e074c30e8013002206c40de88fd09ea218c3db884510a2213442491a31085004605980210dc60044489401d8a822352008c18f00220074359887e803b02cc01084bf0daa20543c8818f0026195437182d70522227402a8053003a09ac343901f06260ba417082ed05a61b2441c8863217a140200ec0af0142015400e81c50c49157e2a1910e803b063c00980af0142015443181cb0c49004e010818f016202bc05080550502004c31281cb0b2e36248944013814202c414080b300421b8c0e9861d113a014c00e8013036206f447e84f50abe20cc07f8271182d157e0c7889d037a23f4184c7050a9a44a20e9c18f0166008437184bf002222743088651117222dc36a88150f22074c42c901703622254582883e83a7227405980210dc6004430888b9097e1b5440a87910ca20154156920b03a6189413583150abe0ba42398711107d074e44e81b1112a218c41f418f8166008441386e31c961862024d2ad1b69008602480b1015e063c6428857004232c20c7c18f016202bc10188a7004321bc010418f809202c40578055246e3a3c43788571d85012605880af11ae21bc02488a70406081463940498162235c057886f00aa014c0248c3300af0c2461840498162235c05788e710de02840e2817302d2054c44e805700aa01240e98c89192231245fd8c7304ee09b4031818f209e1c7439484052485074e05888d7015e239c43780a1038a05cc0b4805710ca07fc6558c4d0912074c15282ab0e6b0c0465341d381ae063c02b8cab0022042c68187350e7a31bc7fe87a11c1632d43168bf903a63272432c0b111ae02bc473886f016602840e2816910f244ec44e805718fe31dc623848904f209dc136827100c6063c06b886505ae0a947f884051905219630a93150c9e2192473c0b1015e014c6bf890910de239c0ff923a921304ac09282011af923a609581251b01239e029923891af008402a8053117718946f9812d024630bc24fc1ff1861008643c913b093e18448838feb0a96008243cd13b113a02bc050805700aa23f40e581bd1176139426c88790c4a127c34286150766235c23b855e9177227447e81bd015e02840e58c6d246e080472848b598be37740928e5c914f015445381251d3a080476148a780aa014c6f782011be908865fc8d4f024a0882451c5090799))) (q (q (ReplayFast.packedGroup 6 0x4f6405d546d8d4a0a5414985d706920d740174f9785de1e1a5cbcf9724f20d7c63a499b972e14cc4cd4b259652132c5924347a34e482414e834706ae3272a35d391076551a61a48c9ca8cf195c64c5465a34e12bc15086a50526518e62f848ea8c3137c5444f9f89be3e7aa2fc35314d9517626f8ad290c31504430545b84f2298a86dd0db01e5516664e829ca8af06cc4e549fb84e227ea4e4c273139150a638b8839116d508ea0a830ea7cb0d2c64e53cd84063baa9c9c40f196a0972983c6cd230b0b5c907415582aa0ada8b2c2051385449e077853d0cfa36724f4c42d13d129a6350930693730b8417389b8938b27141718a68a0cb1b1422184e920c9426e08b912727064e4a05fd1032136461405f415582aa2f22536d1cd14da123c35282fc94d729ac0d8916515c949f61c5832d08f10d6e353835a9c1f0b8470740558d9a01522c1c2e10b0500d626b8034a19f13c49f247198d661c62248c4cb09211cce34587328663139419841938832064a705c4cb1c153226644927aa00b467ca1143f1864e0fc2796c54524f934d60318d349c231aaca14413780c604da686c535219d316e1958f2c98131ab462d4bd78dd22f5a259c6c109651e062a29004848f091c7084571889615c2399c6eb0f010cc62bf8732849f1514686419386623022005c24f001500060c98000a43b15149e651fd8c9e47f2699c53924392fc6699925e94db469c5f84a6b92c606f44cd4949808a426248cc2e5123123ee47d894914d926ee4dd89c705c629aa4ddc2e705c226ea536c8fb14d932268cf8c889503137c2698a80a8ab0b8453f545385c22a22a28c6552271513e7f98369808a0da2a26c6c50702110c27592e6a8971aa47f9846f261d5126a0a86452821511e51d853f127d510618a9441061d51164b4853f158950868cf927b284243a2a21c9550a662a5aa20c1b112c150fe5bc85351755234e68388d2a4cf499c296853313413ea67d482de932714cc807444d8a5a14e44c9438380560e0c226435b85263f041ad8c9ca87b111c7e0498f9316462c4c748d7866e235a9add35b129e0ba45374987930e1aa29adc2e105ca258a106c6ab041a4d6a5c3c4e5170d50e62a89438a5872d4c29f89a4a3db13bc8f6525386a649ea47cc4f511f1480e5ac853b1701059e367901f101609ac3a58167047d2cf6961853f167947b622585652405459e19b8594a18f1ad435b8a469c5b381c0928cb69b2313ac8844d278d9a0b5a03dc07b047d2ffe6c88d2717fe38b2595d253165614c45b349bd937a431a667cccf22cd44568f6911494931acc524543981f64b3aa18c4df16f14ab626f8b7ca2ef137c5665167a2ce26224b2d177255a258a494d43112520b9c4b2543185d20bac4e7542b8aa2507aa11c0fb121a0a7ca10c355068a3272a0fc6c5070213ac2219025259d500e51d853b14854f9e9ff853b278328ec9d0cac505de29fa9cacb530a762de29bbcaeb0a6a2b4a9b5c02b089b113497353078d4e4c1a9a9ca5b09ae290a9a0c29d054603dc64e531d885e0a8250bd323268227524d6ca1705ce0b844d64a17942e0b8c4d75305a60a263429d8980a60b14f429f8b32a3cb479429e853b12b1333e29e853b12f5105620a8cce9bd30a4c6f452ff8d2e173297ec33f15894bee0db901694931ad435b8a48973314c429b8b98a5e3458c88c509d92ea14fc5814b418a7225d24cac65b213925f65a0897d0a6226525a0c53f0a662d02821d04315494b4e1a582931f8128be29f8533145d41968cd906507064092961c9930a6225ea956c2eb13992cf62998b3ca54f1a5422f52a18a7a14d44d04e458a8234020a3cd89028e39124dec2e105ce26f2948c0d92861490e74b859ca3ab45e48ea523b81ba03fa91bc08107f522c60178d3f1161473e1a591cea44f28f423c5223839e4d9290cc6fd2845482e32c823ea30b16c48c25207816a028c142520181b20b4a8eac1f704ae08e28e7c5ad06be446a8e5c5af15a146ee26b84c5166919ce8bc8672a3631ba454451a38d924a4281ec1b1133906960d2903ca30b16cc7e043bf877e15ea5afc4d309be2d7a8bbc2e705d2249a863c9cd05c629ba4dbc6432431246e48d90c705ca0bac4db51678a7e2caa8b1c4450a86457e68080db0a4d454605192a092930ba44a4513b888a1aa288dca3d1acd44569698b6aa21f3de415650f1808a0a8260bc01b182d3f0607e8fc0a1b315ec0d38526a18f0ba448d50c5885e060a106c2e9041941969229064a187489c23d509f9f4e1692832c36526d5413e2738b149a2b134c68a503b89a613945c5420d81de083201dc52d00753e6e3748f9aa07304346da50138aca473a7fec34307e93d663238f589f8303d4017473988761ce27dac53d0a5e264a7a7cd8918690b3e14c82ce948306dc01d496d85d23672484c44d11a5170648485c112d9244e4898a4115f53cfe0418364960f0154591488589d24daa2e0c9090a722c1a159c5c10ead01561598621081a3cfc51489430d564e9453a8b1d12ea2adc02a8fc1163637b48ea81b70886190c3bb8b03026a04ec9c28b1680ab2adc4ba86b7274a221425f8f4f035e3ed4581864300a93d3e18887770f163ff44068f4f16293ed63828fbe9e7f28a47da82b3128629d45878975156e28fc2628b151ffa4bfc3bd880d1e7d3ff609a813b244a) (ReplayFast.packedGroup 6 0x24d6021808e8e2724844be8945126a0bbc3894925836224924e8c9d10c82191457749d193a218f44e654c594e60b944b452f1841e04d46fe5263a4c64bc2613cb530c8e283221bc5491e31014e21b8c270742014aa42c653236b0d348da41e38b5e078ca4254c385c21ebc37b87890efe474aa60ca73051e289283ec33f20fa1e7a4a5d229129552fe368880b201e495431e8a12a49714ec92554bd81120d0ca054de19bc204b40918c369bc3318c0928de09f4714bc4cc4b618c9a4254a568f7a966f2cdc29d8b609dcf19342a980a300fe3e8c1fd83c71dcd16564b093ff27fa165487254bb88ea489a836cd8720da18c20fec0b903f952e64b0853315c6510c1778a50a96f52dc5ca44b58a8212d2a5bc10914c952ce68f923d044a3852a51c553206551a60938dbe977739e474183a118d926fe5dd89be92f7191c4bd4dc19ebe37024e2c02d1389489ea408db09e3347440e285a49b83370473981271999188e2de8622872f03f491343959e320e541cb4f199e3233141ce8f1ca7cb0d7c9f2439587460e5466351058d1644129f5d415067a4ffa995c35d28d124ae31e86451255188e428862300da18d28bfd0bb1f064a92047c08f108d381e08f8e06811f023c0518fdc9a0b0d0c326932a97770b8c1738a70937f26fc17089d295ff52cc9f58bba88b72014682917f0fd6116a4efc5bb0ffa528a337ca9b15d60bbc52d462390a218ac31180ab0cdd27162dd9234937326e44e2496b8dce29421bdc96b15fe191c4ef433587960cd2195c32b06f62d729f5c63d0c862d5a5bbd3eb04712d46a5b8b5116ed12d62b284b49d3b19348528e9d0c612d4619c833d16a152de19d833d16612fbe5f7900ca96b1bf42cd4e2d9c5a3c12a59c63f0c7a2d42a58cf2519960e6c79052d3822216026c1c6a50d4e4b4c6c154ad993a1ff4a5651718d5a45c2723ce4718c148d632492350c6152be0158543079634021cbcccb072e3c828b1c3cb22c52a5637386e9152952b635294a3193952ae37386e9152552a67968545230e00ba80dd01b1741529e10d81cea94b0f2c7224dc3972a2e0c6e189aa9c131a8435381ad1c1119be2dd86351f0619baa51c3c52149130e26185228bef26ac9278b5b05d617da504c6e9153d27ae50486410c7e18f44f54a09a94628243238b4ea947190c32289eca9432ed45d385591729527e25b83af09794d7693f86d096d719442eb48299052381a5a3cb6b06722d1a594c33b067a2ca2684d0951ef524b64968d0912a53ace1cb8eb29a0f1b142db8600905720ac6834e89a6ba3a22771cee3293e0e8c1d28ef4a93f32bc1cf8ca89dc73b8c658549d853633d2a4dc80b0fce46fa401c4431005526623a9350a92f0354000415b82b6226aa4ac6211e2a18726f5d23d040237aa7c9c6c51f264092a49c3231f193c6e2d7864b1901387e78d8e1f072e0e8478f4f1b9e3633141cd8f189ef716d4484cf7b121200baa48c70b16b93bce1d0839b1de5523e2da925c97330e845cc4b9780560d9a2bac575172d360e23c86fd0bad352e0e983609a3f347c6c18d4aa91b4acc1b0548b8aa2154c1b04f4181f60d8245cc66511712ffe2fc85fe82b7056c1008bfe9e4f111c7e082a09c3f331c1c98cc89bdb4e6c685936499bf3d048a24c3999be322a3eccc391c3e1f6261dc57d0b351f663ec8c3a971337b47938b88a9133b3c0928df6a90f177c67654859c9632d4841535da6ba32541d18edaa6bb0e941cf8c8ea47f3d7c0c74ec3917217cc7474cdf9d920e6c76641cf839e18ca605c0a716b900f66698ce519ba00f46054cd59efe17c465041bb99aa06ec66f4e9d84c2086a31ac6330c6a01bc4284e178a06385c747ce8f247e32141018e9c9d1f3b0c9ae8e8ea907011491d4eb5990a3adc1cd8eb49d6304546c54dfb98b208041d08eb09b6301141b340499b62080c0244db19b6204746fd4ef786c217fa771cef71df93a2664b8edd07423b8a723ce471ccd088e7448d5104463aea76fcedf192a0e646484edf873a0e9476f4ee1992e3b841cd8ee2a90300ac00d80fea8ff4264151498781da0a6c4c3547d870e17fa89bd0bb1f0633f263ecc7f19060e4c63e42cd8d5e0b327afcb171ebe2c6a655cca9072632aa70fc3a1072e387a415c04505450a2e4159137051632f25c4c4e309a22e22967c2a10d4e11f2398c7311765493e5da81b313551cc63988ba4a26f493c1c98cb89fff02e47ff4fb580d201bc1fb4e47874239825ccc3971c8d2d9e904894992920a8a59fc54909f6110c96786c124820eb48124abd81de279e2d48a0a92bf34fc63991dc92972e6459f852d1691248e4c6853316d10c0e2a491370e0a31441d991d106052486490853f0a62248a490c9210a66279a4a2c9450a7e14c44a5494594f614cc4a2495992be2af42998958931325a429e8ad291df3ed45b385331311212e8bd884b0a6623ba4b1c96302762b828a3cf2d18e52b2e8a385b71acd28be55f833f159524de27284df159524d651789350a6224daa3dca430a7a24fa604c6d1101620343f38c08a8f31ccc807423b80da01a411d54778dd24652a3ac7e70f7a171c34b8464a8e7135c9a644c5898a23f2a38c43b1a19235e6d6882d01da235a479cdad105a03b419b88f2a05b424c8168884909b0cec426495f8a7e14c44af546f81e61c1a9ecc88917f2)) (q (ReplayFast.packedGroup 6 0x1ef448d8fd112464cc422f89e48e1f1c148ac43579c96052424a87410e1e0d5c14891ab0b5e34546f48d808e831c3c0a4873b8b5e192c30883b105063a3c8bc867303e2488a389d33d0d111c3e0a484950d9a4bac156861f0c9616bc5708cfb0d9219cc04885031d1d083626f820c8e1b4e3431246bda8960ab224ac1490522337c3668149017e16bc725864b06a6125430f465f83622b1224ac29121620a8489c8477289607249c686ff058a1a1c312434f869e392a231c4db1059052636691ab00b602fc7258337069e118c0a48a25127e26d45218a2909b61b5440588150f7a1e44416901714a206dc88b8a5a82931b348d5805b017e392c1a783370d6e1b4440588150f7a1e4424a81490cbe136c4f18ab71e462dba0a4c9610291197e05f937f0929165632f873a892b4ffc09b4463a51e1b4440588150ef21ef43c886cd0b2a4bac09b81490a7a118a0a4c92f16de25a209bc9f916de2b4a02dc05b029204da190c3210dd2403c34686b722e2079c4da43219432270435b81e728f1075e54f947714bd0596a0f9064826f309c0b2925925865114a2393050d6e1b4440a879110121db440587e71236221419b85cf026e51040ff935682cb246c0b286e9184e403c34686b71476289449f8a5f1ba226d20b2cc2712362a7c5398a1912aa29fc4e08dd10d6e1a4c807414982ca37b43258e4b0b5e219418082d703ae3e549a88d630bde25847f093471f4e05246ca41d78c2241a20b2cef91bda392c1af834b06a60a8416b80f51f8252640f182190bde3f847d392d2826f29cc4aa91f7138104c632488b8814315042914091a67e502202dc713042224b496e8295051a2a9c4d58b5b142a5324039870d00b6045468993c90122471c2af8dd480b72e545c1843b0d5e299435e8911135652dc6e180ef2382131c3dd87c50eda1f1c38787410ea2028415a8495064204c40b281d70822016402d813688c7119c2318a9115ba055452647138e1a4b7414986a50d421c4c5f78649246a0ab467988b90c163dfa389c91b0e1a4a3c96e82930d421c4c32482ad22c644e47e88da3128a5064490900e8e27246c386928f25ba0a4c15691630e26408a386d2dd052a045414986a105ae392c77c8c5f1296140c3864f378a5644a25dbcb7d176e2de25f7c2d7123627ac180928f260a345479b8beea047246c4f590229a2726ac5ad8a15296e407c6895069850617ba689c0731a25375655389ab174e52dc80f813b1ba9408e9478fd1201d407e5df81e714293cdea0a93fd27fe1654811833f1d7f1ba453f4e9981721c2a6d1c8b90aee4992679c30119f60b5c0fc8cf321ca358a679c1f905ae0c046798d639ac63a7a679d41527fe33cc19f93c099e75054a24941727fa4ffc9828f36992344a42368856976f310c4fc4ba986a6392a5cfc65725712bb65769330971b193c6844b679bd207da4a5c5d32905248692d894b03ce24825a1c29123ba16f47e04aed912a1d12572c6570b5a520c2eb4ae18b5e520c7254ad780da01a404f80ab262d2a76327885100da2dda549cf7716263efa049c657152502460498091002e535a1b4cff306d12a6667985a49423040c6d18c9092e316d44b849d394222bd450889d295273bb430f499b8c82266a545c6071d320d24a334a8385264b72537c3450f55294e32a93d893cb2794597864713e92796320863f13c924c63d7876f27611dde170877692330d1c30f436986d20a82171c93105c624624e9c27313a5293ea2f861e94932edc38c8a9c932f083c1da908292ff29244cb853112fd292629f853316851fee35587fa948f079c8b847ff84f21ffa520c2d716cd28de9e281f88fcb31c454187e49443083c95e49a3a756392a4b1c2ef20d10b2e19f82ca92b3190c31e8a36928b29249ad8945089a25641478a6f29ca43aa226c44d1442258c5294959a6b625644d184cb15ae2a2c38c8b8c93471b3c404876d056207b45768ebf134525665728ba90e322a624a2c44d149225644a28a2112c724e45278a41148d25164a284cb12c5251636788090eda2a4c4a2896395ae0bbc545494590261f8440587cd0ab240744a282ef12c52a4e5cf8a9327622b824acc95915c93be68d593e51c952d2e72588271d1d2a0e3b6912094f71b44807880b0dce1a4c37494ab0fce2a0c3cf8a7a8b0704ec2c1499b84e64202226c44d1335252e5a5894b24b53bce13c901e926b211c49a8b6494e34734a2642e5a9b6259c1728a7099573be47798caa92b3256454c5205a40a2c8a95cc7a50bad2f5e2998bd690034ae44004e998cae1a9474c8c9ca9cf09ac8d654c996b614fc4d5543b8a925324a1d414d816e0532817c6ad205d53965378a99036e253a19ac335005d538e8b194e1842e2ddaa6fcbd50b49386e093811d1cf23a8470d54dd8a0e28fc6c554db85d20b844a954d98536512aa6bc0a302915356a64859aa9a7047400354d186963f023d2cff30f49533e2d7864b23564d0414e8325064e1a8469254cd808203fa19acd890669309ea0c8c269bdf18d403688511bde00ba1cbc0f501fa00bc7f98396a2c7458c7e054cb8dd21a5453f907d1511532696b8f18924b06f449254c78d1a45c2974c5a71d393e8e95092e89247248c29e8fa2a8d751ac1fa52f1856e4bc416d497d87623e724acc2ef14a5251654c894f261629ba389c71312b1) (q (ReplayFast.packedGroup 6 0xa8440580ed0f7a46340b3420d8802170c42a8ac5166629fc374820c90ab10044c045c3880226040498ac51666309c5948a7f10c22d1426f934e8803170c92c864300b6170c200829110aa251c7e8900f26621acc81d82a1291e03b45d18bb10e9a2a824a3c64300b6228419b85c308024e3457281c922f611145a5855f225a3f045a184bf229e439c99893010f222f2c9f88c0890ab26844aa84e5265d170e20085c30a6214fc02d82910c86511442a8999128e193c17e94e30541251e4a3892f2452062468789a68b87100432188a1066e0cec2e1494783ce24ba2e1c8850d56170c4a38fd1201e1bdc99886b526021e444a58add0c1650944e14947888a44b46d384bf274a251a2e1c95513221ba46ee44018c8610044bb88a1067e2a244c68ad316e21ba427290208803016c68984010a7e14c429d89848803016c6898fd10afe190c04986ab15ca228453d86f7100a170c19f8a8b0d221acc01f877f0e2a2a244c68ad316fa04ec6e8860b05be27e45c0820f0801344e982864311420cfc5458a89131a2b4c3749021201e12fc35a86b316c62df41c090129a1f169c363913a99bf16d46b34b278c860cfc450405b80b62c9c66ac2e905c22552593d4c500b72c9c66a8a3b0d6e1b4440588150ef21e444678a3b0d9a016c66f8a7e99e714242bb4cd5958a2c9e593853f19aa1b3449f86b70da2202c40a87790f22215402d895519bf193c8e94b2799aa190c57288a103ce0cdc19f833b164e1adc8ca86e9274a2704327895515123f44896855f097e13d4076894d02cd2c9e5218a2914321ba4593900e99ab335429f896899ab190c51286b71813403c3748a7291431aac604868d0d1622824f2c4e10c862792644c13b1f5127968ab833b220925ee19e89e4924f25ec49341658a9205925f7c69329952d860769474892713342494b4b888a52ba534d1ab1e35290600c87aa8ddb0a445344147802e051a33ec6ed0cf90a5e2dc829683271a8c0c9416185d2058239cc4c70e71124e29c84928f9714cc3e5441584a610520a3c0a9028d21fe374887e90b3290442c473d8e7a0c2a46fc0db11bd2d1e0f38ae49653190c31e8b58964f49fc538928e95db2e944d48cf115492ba601580f10f552b9639994c7201d2b860f3917c959346745214a8b867e0cec5874a83867e173a181d12d0605293e5948b46948301ac037852493cb136c87c40cb819650b46eb487d8b5a479c1a589e510fa473a4f2d17b088a359a066c0cd23a919d633a92a30cba4d824afd1ab1c96472c423494b89a6413a0edc7bd03b515ae74b856a928b02e47ed41038206284463f492183e60b4a48cc4430696468c423c35f0696257a07cc551002e03e44234297852e343a0f8d1dd0a09073e0f881ce91e714dc89248b98762166a44ac1ed16f9167e1e3880f0a8a2d7421080b70b3d21f610b8d8f210619ac1e64865a7fa10341b794168f8b3c04781839b196d0f8e29f83e28f773a7c76281ff1dd51cee3829347213d0d76345919086af0f1c407942f0861076e95387ae826f11a42749320812704dc8d38149092a123c64486cd03b60a44942809306ae181c36390b286af1b3409b8149234e12542479037095e187c1ab8c5e819b45e40f880cc81270a4494291a7092a40dc257855301121c5c04988b7285205fc12a8289186a097405188c686af085c8fe41db826e469c0a48495091e1b342578c891506317c97586cd029204dc8d38495206e4b74257848f1506317c30f8a8b23fa083c35383011bda0cdc64486590daa202c3bc87bd263e23cc1ab92110e0e20741ae920b1072076c076829b08ce4f9c6b1435d80fa020c50d8dee82931b340a48291026e469c352848f27ca29020aaca4d15ba26440aa8a90829305241ae8611017e1edc574873a86bb04dc0a482a11c9618441ae93508e832a245698b7d0e32290a39dc1370542052430186590d9a392c308873b20520d746f481c9271a47547288e59040231b21aece4b008a19648d3835c8e7705243088e4b026e0a8432c91390f6e4d420a4c1491c9516c6868901922650d5e40a879110161de45288a9723a62b8a0a4c5af0d9a04dc15680450cb2469c0a4860706ae0d7605f94e129a10d5e1568a4126a21b1c5724149826e1b341568045234e187c52783b1075a29046f480ff01b236d468a86cd026e293c52091a7055a011407f89190c3e19640498b77075a37a41d880d91b6a4c0436888150f22202c3de917901da0cdc5a5826b260a119c4c689c315a504de725833702920d5c14882a106ba1b1c64491ab1fe6181c21781f325d605241ab829105420d7430386c7250a46ac0788857087203b430182830d9a16b464486d510fa20543c881370f750d5e1ab8e4a86bb0d7472544958d4a16c42d9931c86bb052436690370d9a0d5c148814905424a1407885d3012632241ae8d150d92476c8d5864b10ae524405c80b7039e0c148bc82d30956137c7e884bf13ca26ec24a873b0e8206bc2ce8b2715d91d0680b93bf06291cee8bb8ac911291256355878924ae1eba1aec3570d9a1cec30f435782921b3416b94ce82930d5c303849525d6392c19b814906ae180c14186cd0b5a1b1c24a8291228a10e436a880b102a1ef43c887bb23b6248c3a0845f06ba2d840f981379d1e129c9ef82ed026d1eee325850319aa3b0a3a0c6d51016) (ReplayFast.packedGroup 6 0x4bc40098aa485031de417e8af712d229cca6090f705be262409a93ba848f298c0098a2482cf051c36888110e2a202c3bc87e700b605542da831d041e203c32e82fd0b62118c98f8167048e4bc44aa853d0641091e57b899b13a9059e5318a25250626d20aac247028e49fc36888090eda202c02d82fd02ce05547e89267049e403c31e828082ab1b340a382470e0e016c2a2926f02a9091e02d814724fe1b4440a879110121db440582fd02ce091c7e8824f050218f480782f7a9721e1a140cbc127622a92127caf712d22b8c31e8992848f152c32683c70b3e1a8c352915f0541059e3f386ad14c6298449f8a190c7a31c487b8cf1066e51ec1278a5082ab0bf40a3927f0da220543c8880b0fce016c35686690b6205540b38fd115da52fc7cb944282cf1b4440587790c9a0d5c97885a7246627020aaca61188626d20a3c05b0c9a0f3c2df8147050208743db8155212a19949328f15117e0ed4107860b00aa0bf412382f709c21b5440583fb0ef21ef43e692bd152e059c7a18a890bc60d6ca4742f785fa19bc52d938d21d5091e17e896915c62bac53994c119123d320aac2fd24fe1b44405805b05021edc0a381550aba197c40a879110121db42008247282e3edc4d34247902a1e44404876d08260e4440a879110261f8440887f110161de43a5805b079e258417b82ef21c606dc54b888f062a00ec2f285e3048e424ca3993fe880310045d8465f902a1e4440587cd0f7a1d2c10e8a5b14a2220c49f81b706220c5401d8245149a424c50c93ff26a604ec17987f321ba20b4643855b21ad157602d86ad15e625a45718aeb0b5228943e6927f14e64d7c3ab8add087a424c3a04413862206dc8908954880319bc8908a9a87f7499c40a879110261f84405874b14b62944441893f143213840db93f902764c2c8f1831502c6156c2ae82f104ee411a140c2810c16246c1fd927f0da220543c888110fe2202c3f381470ce2499c20086690cbe281c507892f10ce21a40f685e5036e4384875831508260bdc129827720e119a65798c4313a90fee3db805a8503051c02d81551e2a4e6c14083fb1236083c17192670da2202c3bc840105b6270432fc64515c110064b5925513690fee48d8adf15c6275417186e708010a0678a92650b6a199432690950a961c148f0868904363e9c140873b003200a414985a118b6341c96b41558b7e1b3430e414780b60f1c932927f0da2202c3bc87bd0cbe051c1818f9d066e0fec0408741284e4a846ed815508cd0fee02d8f9d066e0c0c93f86d110161de43f385bf07f619a4978891b176e4a844508645138119a602d830312b619a400f8929114119a632289d487f749fc368880b0fce0fea32fc05b078e16fc36692650c390fee1fd89b524fe1b4440a879110161f9c6219017127606dc52a43fb9446310c4d74303a25e13d41814081878e15148c3864d089647a482890fd034e0fec0408d030cd24dca2f1d3fd1522394c4c845c38b52178a0a3c705109100262da864d0a8a0efc1e38f2d00120c7410b802f028e48dc50d42e38d1a1a2c35b89b514b624fc17186450a72291a2d8c6eb0de252fa265c645168d118e2a78445078e093c680833700524ba42e344018c8a403a1eec34d02c90efe04383511c410c0e1e3864d088a424c1a690ed270a069c1df42fd99aa53120ebcaeb05d226820b3c33d08c5059627a830280b7024c02d8b53003b0074049805b26b50076049805b2586024c02d8165003a2e3c35a8a09201d059600e805b01261bcc31d86f102ca0a440eb8af1134a309c5c78bab0d6a06dc265816683af0594148863f0c76007402d8093184e2e3c5de86b510c244e436941658c7e0074200816500b6024c4d28a9f14be2e3c5d581b709962f220b2c05b0c76024c54f8a5f177a1c6489c8bb916be288478a401d8802016c049801d02ca0a441ee91dd0b620bf40eb45b1852247742dd884b0e9a496a1eec05b0126333c9ad8a0928624cc20ebc96506ba26948fb8a0c82cb0594049805b25850596049805b26b6075a00ec05b003a110c0b28291265a0f7417ec2fd239a2a721eec64707b90596049805b080218ec31f801d02ca505437988550cbd05962e181652272292200ec63b0de6100402d8093003a233c36482910b620a8453591551bd2478c36a82ed102a1e4418a826b01d608e4020821501fe34240fb92008b63191c2d848cf8126016c20086f3003a2694a0a885594be4afc5d545b180b60f760498a0c803b1b34200805b01260f7442a801d16f22e84a18934f153d007614886c90c7648948ed85bd0b6a00744f582ad23aa16c242ac05b012626921eec6cd00b6024c16b9415060251fc156894900820f7477f465f80b6024c49c919d102a1e4440587790c7624e449391d3129d170e89c8a5c8803024c578805b80b63354a62805a841b0cfc232405b841a170c02d829108021aac4c08a7f158a233c32f885513e20bf432782a116ee03b410b8bd7128d21560c490170d1a3cf23a6cb432335170e2e188550c76083402d82910802024c53f88cf184e2d3417e82a116ee03b410b874d128f458c5a245c3841a152431d910116510d7635587890f160d743d74167854203b40b3420d841a25dc20085c316662d3426b8ebf2661170e106897710aa016c1488401012618ec5628b33169a309c0db84d70daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5414d91f51d6115ee1248575061a0b5c9598361007a1b8c047c8630a9a4acc3808949052a0a6c04785fe861b0c342bd84ff03920a8414a811510ed15ee16b86e3061a00f42ba82490f6e0d844a384719b1a490c1c6430d85ae1b8c16b803d0492489c14d8948807b00f418682a0872f3d7c238430d852a0454180840d05ae1b8c0c7c96b0b2100f61cb82d70aea1c0401e8881061a218c2a381790cf213fc2b98f5f1276063a186c397007a4e0c16b857504921b8c1868de903f210340e48301123d0c366f481f90e022204295884b10c21034180891f035e2f54075826b128610341868a671552255c97a8fb115590c3618687890f7a386458789750af64df248fcde11bd6332a238ceab199a080476b439785ae15d4380803d110215441cb847708e21034180891e872f0b5c1cb86e3259d0e5e16b85750e0203f414d91cd0db6324201ec24905ae15d401e839725661b8c6a54397872e00f412482d70aea25bc1b08839022a1b8c3db892692df0e5c180840d05ae1b8c48f496b9a7a04ac08f8c36923f446401085c5839215cc6e04397807a15d412482d7072e4acc7a04397807a0a6c12482d70aea52ec91384770fae41d436d8396807b0b5c371803c8af72c745458b02807b0b5c2ba8701007a49ec2e282a1183e247c33c857a923f4c5434288259c323a3a2e2c03d24f615d416b870113c6171433c857b27363104131840d1dd115ee74786851fc24cf4908857b247d17162ba803d24f609662a682d7262a278c380868523a249d4412840d060238646b0403d849200f49678b090602103448f93a50aea0a8414a8c1f022a09640e486790b82384c7548ed51e3a39c497281ff14d60dee2e28f6a84b30a8414a811516121edc1bd891310ee247c9d28cf91f4e25ac74789d9098e276a01ec2d713c64e0c14d82490aea1c0436d8b6d04b237a40fc896f039219e401e92ab0a8a15cc7af8e871d72079c535403d8cf207249e482250d0248f40f3803c92df37a40fc87b727920dec4898b09123e4e944b582250d0a3f8499e859d22b215f24b5c1af19f23e9c747921725e909664f187010fae44b49e4943b039215cc7af8259273631041104259844a1a147f08259081a256e6f08f28844b189411294b290b3060c42c8180929f4d2405a8f6e92774e6c620823690971c0c7ab4839802e2e5a199c333079917462a590328aeb186c124c2d70c1e0b5c37182491c960b5c0e985af0c9637b498a86790aea093c8fe86df042a4844a4880a705123a3a2bac5750492392c14181d305ae3f9c98a82a10cf2307c74745758492074c72582d7008a0a6c36d86df0ba242ca124c2d70dc6392c16b85af0c96212c36d86df245a24ec2ba82a1052a045412480eb047a20e443b42498492448c605493b88ee520a425c2831bda16bc72582d70db61b7c4a7884b1276255633c8e8e9277192c2d782a10d4e0a4c69294a71276456474c494fa7ca0d644a5d44b0541212e02286db0ba648ea047cd8d071a0e2c425859b016e006c0479270928f0c044a349498bfe1b6c5b64947872a2584a0b93ff27fa0dbc07784dd1b95249e33c89269277195c7aa449f8c4a01740918c2f093e37ca112c12d024630bc6f9822517e500f66f58c9719ba521c01e4939873232ba43bcd8b25ea27dc4b781b110ed24a613c89fa924f07246c548cf98b2339245fd135036606c45574429917e109c2148a02917f27a44f642cf8d3e0b3a45bc46b07e20eca208cec908223b42455c2711f8d059e0b383348e270e348b08712911f06dc9a64419883215e20ddcce703760e6c1d08f2e91071964928485983364d2242ac3531b4d212e6c6939107160cb429048498b5e203a3f9c291265a129c25683b28eff1ab44db47578dd227023a6d0730fba3f3a22dc6ad08b51d0605a81128de720cc6ff44c3a68a130a042c351010a3882167c6a30d4e0b3a375c3c71eed1b4e21e924a85971ab429d82ca8b470f142d14695a0f60d9423e445b88b61a4c34a91b30b99171e2d486ad0b8e4f8c3f686951fd91a465ad833f1705197e7568eaf073631f22f2ca8b2561178e0f08b768b6343f4407831d270a45440d380108b3f2ed429b8b5a8abb46ec5924463940e14d44fc4413a4ca3dfc09844019436452a13fc0ed04fd0ffe04180f887f7193c455830a86ff22ac932435b810e0d44a05424d8e1217b4126432b81e24e4a171c14705c61b3412e83c500de0d6a171c2e30c9a051c58286cd028e154c16b8e9106550a1e1b38db1050d0b8e0a386cd05c62b5c12e83c506b70b5c9a042e38d9a0b5c1718cef0656051a1abc553010a3b62195d2dd054603dca564321842e22da17bc6a310a205149c242e38c9a051c3668f6485030f14017424f811219342a99429116e1c5c8a1817f042a085c06d8289235e47bc1ff42478a8e4c0c42c41e5875e18020daccd9096d059e1bf832a82ab19145234147828e1b3402d81b502aa1c1c93782e302cd06d617e81470d5a3f4412381b50d6e1b4440588150ef21e440f2863d05ee1eba0f2caa520860ada0dac2fd1fa2091c0a386ad14c6220c49f8a1914a218f413c813b0a661bdc1ae87fb062a0c3c892900f15ca1dfc12981b50316102434881e703ca33fa123c147144a1adc127415582aa16d40a3805b101e0c7488b865d041e4a3c368880b10221de438a82470502) (ReplayFast.packedGroup 6 0xf5684a8a1a84630a4418090e5296220041184395872a465a1ddc51d26f10c6e18d83d507764b2403b45758aea0c32412c1b30a72163240cc819104a31ac1cc8c6c904b0e6c1ce8e82903339f463383a51cfd20061d2839d1e3d1e5e76f8ee08eb314242b9473d8c22141233cc641252518e6092812d055e3ef418945e785aa00f219ac8ab0669171675a93cb074a0e6463f45c18d4e1a7c490433595de09cc4e6414d829a0f3218ccf9f1031096e39387b90e421e5c3ce831904b60cd41a085d90ce244fa2c8c99d207a06cc573457b825204b460d4567894a0452240c55122324b54240844912690dfe983837f0c16159c2da86c71b79159e36385b527ea19942228443082616d46c783ff2235127e80d8b8e892f15342cd44938c7a2002242c6af24550f6e35686470fce1d9c3d791bf07b608b2201c6571dd90f461808828872f13d424b439387021b14812437b86f64b6c46841cfa2f2073c339437b88060f4440b43358726381215cc0b5057108966c589f7044a47ac0948c2c844b27dc6068c1082f705ec13c8273138d05ee4fa8271159d02c60bd938305361b8c36f86db007a0c0407686150c26183419a837b044a0c34a0b941527fa4ffc33785a90d72131c6708249247a38543e081e903f608143f880b5017230fc05885e6861b378478b422582e647d4952830d1ed24c44112437b8c1a184c2a6837a844b0c041128e8f2736353ca08919713f908961808225098e4ffc1cac48510690896180822527fa38040928ca686f70dec819944e86f70ecc2cd841d25490cd614184371ed24a94186d44f07650ae60518288849322ec747417ba7060a6c37186df0db600f4309860d060233ec0fc817b289e40cc2a5824882f705ec1808cfb03f2092612481c912c24ff49ff866f0366131c12ccdeb18d909260e4891e82f752041d990af24860e3a023c215047900f616b803d0c0a0b5c01080470dc6074a023c02105ae1b7c3718047291640cc6a5404785ae1b8c01e817b05420a4c35280471efe17e42f882490cf20c2c31c864f267e3a3a124c021007a0b5c30486e3262a011c2fc864f05062092023c2d70dc605ec1508295022a011c15c8395282a4ffc2c8833d19a6386c6e340a18b264dc4050402185ae1b8c0104231998e0e6466442259252272456c4047860208c2010c0210392089414a811502f621dc0e49119124e0922010c22502f6008414a81150d4e0b5c36f803d0c0a1afc02385f9279e47cc67c8fbf06c217fc118404785ae08940bd8021061a0a5408a82930d4a1a9c36f803d0c0a1afc15c825904620cd437e864d153253541b08047294a00ba19ac6ff1a4a152c7bf8ef684b3008414a81150c0a1afc425836104621a9c2ff8f7f0be23914a6a86fd12e108c6206818e844b05ec15041939bce166a0bdc2d70dc60b5c01e822501f60a6c35f86050dbe33d40bd819317fe064c07d860512aa03ec35f8cf50a9a17fc753859a8327181407d82312736342c2fc85ed032619e420683011de23aa41028cca83271afc35480fb19ea09642a68fbf0b3605cc0c983f684b315342cd94350e7908c674780fb1c3105ee11280fb05ae00f435f829b0c0a33d4304843719fa17fc112803d02f633dc16b8609050603ec35f829b0c0a33d407b80f104624e6c68593da84631afc21b8cfd02f60a0c8b6904501464b8c9d6939d066a10342bc8396844b4e0c01e82d70462027c05481c50dc6009405581f5013e182456b82891d1e127c034822510b908c616b86e305ae00f49c1829b0d7e1b7c12c91cd01fa16dc354913b06f6159c35f91cd01fa16dc30486a9287a11bc7c482310392111c2ff84930bf2127a118c2310bfe17e48ff456785ae00f414d93830dbe096435f91cd01fa16dc354913b06f6473407e85b70d52111c236846f0acd0dee1bd8f5f0ae60724206830112b50dee23694d484b30b5c36f803d0536181435f8cf52902182412c867906f6124e2ff85f9070e3a3c21bc0b920610dee33c81c9274a10344a18b090b820c047388ea9086e3c746658a6b040a0dea12cc6050d7e124c12c457584425042249ccf52902124c2b3d4d50b36159ca3e4493a90215047bc8f850bfd09662e88609128610dc584840d274a5204076891304b21bfc31d88211ed61f0c13c898f0eb22c0221bd3a515622acc554895715560bfe31e873884b31afc2a08f790b6a1aa201ec2d70dc600f20bdc0ab013e4d2c047c889051100f601e8493007a0b5c17f817b233e02a40558015004a07e405680270c1e294c1b3934b1d1e19e4047825885ff00f405480ab05fe008c08a809f00d201ac16b81c5086e1b8c6c58de113ee226c41b883b05de20f221bc2d70dc600f421b8493a356186a21bc03d05ae0c3404f84370c1e124a21bc701086d124e16b803d061a45ec4408873115a22bc44588b309262102186c09f015207140118115002a03fc37188768493103418085c4807b0b5c2ba8701061a3e9416b86e30af60724186803d05ae15d41248881128e41ec224893a928f4b3c0e4939f12770454493c5911b15220614d80fd12921f5c1b286db1fe51646180896b09a24ff22bdc2d70aea1c04186854909ee11c401e82490bfe474478c80a70db615ec8958c3a8af70a6c07e8ff30f6e0d92186c03d05ae15d4124830d25660d842bd867909fe0b5c2ff8949071a)) (q (ReplayFast.packedGroup 6 0x38436a880b0f7a1184347814081c318f4070414189be1b3c40587bd0c7a1bc47ce833708ce038607789a481af4d6466140d5946e0002068ccd91bce4a6c291408d9066044c072847c80eb152c2a6805a80d3311c71982031c69014683b82d28087008c014903880672254521400da1b215ca001c60d215d0006766877d0006003472a8033038a003472a819d1bee00046459489023a16646d58bd51eae3fba019c00d1caa0724001c001001a39543be81731b56322c08e8df7033a072c000800d1caa05cc6d58c8b02563b3c0bb85990dfe000c763804307e608d42f740038002003472a816b1c6e05cc6d58c8b02563b3c2c98ed10b3215fc0018ecb0a1e0dea001c00d1caa00040bb86ff191603140b98dab02d638dc06a815300063b2420280510c523aec2f78e251fca3b12001c001001a39546458003006636ac5ea81731fde196c460948900d20fb437f8599039101a67f7804102e62f5482e8473213100ce64580031d8e003472a811d025637dc767819d094a0ebc9a28e37022e0b3c1d08f7f21123b2c20e8ed10a52143c58b40038002003472a877d000636ac08e812b1bee3b3c0ce84a510ba0eac08b82cf1f0a4b82001c32302e6071405b819d29120eac6ec80691e5500060708ec7000637dc00080a9016e322ca44811d1b56011423a803306460eac6ec8db11f1a0e2424c85ad10e100ce0708ec70006322ca448df7023a36ac23a8125001a3954000819b1c6e035c0cf8ec503423b442f780a9011a06146a880c100c22f947648c39091a00cc7658325076236c49878b150ba645bc85c8ebb0c5a3b4c8b58253163e3fc458b8b0f0bba176c153850b0a1a1a6a019c3d30815000600180012912322a000c5ef000637dc0268d510182003472a877d191604746d58fe51d8a07149a4883f02a605d42c985991c6e1bfc76880d7080e00047128ecb0c523aea001c5ef01c23b1c0068e550efa06740019231268a36ac645812b00663b3c03a85030a0a15240c081c480eb0674089802b002e045c36c82991c46174c84683668067003472a8003246236ac0708ec702560ec47674003801a39540ce80030eaa36ac03a84a5006501d66a8800d1caa067400187551b5600e466c8e3702b217bc0888023011a120c0608ec900a201d47658c39249901d60068e55033a1d546d5803919b238dc0ac811101a200a40a08ec50322389475d825500e905060ce811100463ffc5fd40339d9e04ac64540039aa217bc001803302a636ac01c8483018201840068e551916012c0958ecf094a126c2508ec918723b44208924d1d9605047f28ec503324aa43948223042505060a98d511b5600e4364800d1caa09540f090b71d8a066403a4033801a39540ce877d0389000e241800d1caa06742f780e11d8e35443be8157028201ac036806f1c6e3aec765800302a60712001cc8b006603043b080030e423b4c3ce81071d9230e49b44157864e0ca49964141808a3f9416840e18e3635441ec8337001a39542f780e11fca055a070c00d1caa023464583d90182038410e90c90e4e1ee440b84350afe19c44a740e1801a39547f28ec5011a322c02583d9018201843be817902a6379438e87270f261ee421a8671050a481c1208729028206540c88ed1077237dc71b8ecb01c209920bcc00d242a39520abcec500d601b40378e371d760fdc16c888c811b10242038ed319823b42006cc8b053a0a44006407580c2086c316821d1da601d41298ff8801b00346a881af025a3b3c2318ed1031a049c6d5940501b2030c128906319b24e0c2b380a91c6e120c764841102ae30e471b8ed1011a3b1c0228c9d062e0c941b98ecb0f36143c3d483bc811b38dc762803300c23b44025831b21223b2c3ce94370e5a3aec129862d1da501a635286a108ea520a006c6a50d4206bc0968ecf08c63b440c681271b56501406c80c300961df402088730352068c71b82912706159c006808d2476440c23a84eb0f9e470c583400d88223b2424180631d8a0104034877d02a605e400681df005e0c5c61c83730f3a1cb412282531d7a3b4c8b4822f214d00367648ebb1c4a50dc006879d18720dca439c29104a1217607184a519c521261ec90151bc91f8e084893288c739542318c8a89470ebc25184991e1d1df63be8e55019e17ba3bec1af014642c4128471b8742322a231d405024e12849488daa84a339546459405024e1d546d540858d5a18f440d407f9d1601fc2318fa304a24aec0429377287e4bc4424877d0cba1c5494192df0a6b183c81b4251a57601fc7458463078e14d4932808526ee0944978877b0fc6310a29ac08525be01fc74584630dea4ddc13a832185de1c6c978407f80fe0c82128cbb10a6a2df203fc07f1f463a2c3268d411ec901fe03f92ba810b2a6c29a8a8880ff21747d190370a56461c7458463043a194c4ef83c7106e499430e897d010a09446b68851107601fc64d880f0432411415483a91d1d217674586531f461c047b348418d9a186241ec27303ce3b92231d2bb1f463a2c2d1846290773624752802e906f051422993848b470f1c12e4321948614d452d42d198e60b4206dc8371f02450c06d85a30b5e4d548d58321005d168e1a485a2906f50a430790da8ea306dc17487910ea20c54a738ffa906b1bec37c807d27c25072414cbe927a5200687282e32829) (ReplayFast.packedGroup 6 0x27c34a8079163a051c5914079813e350c00a821d0906399c03c8e6307321c7c73494bb1cc101e6723804d8646498201cc695013e00548cd814b0d2e072416b819b007230a45834039802a466c0e4809f0d2a120c10e84a5093a00e403785771b0e523c415855e807339946ef8e6b032e367c069804d1a8600e41b28e670182208c1e9824100f21c8439b810b05ea402408d42f585ea2b120a5d19b0336005404f86950886442488c939f060e145c0a5865f0bc20c9232fc09f22124e7c00a911908861a540cd919b060e145c08845e19ffe3e3c02d90e51a8a161c4cf4517816e1c2c1928cd90d2e067416b83659b2a367c7338e6b1a8638bca4b8e64864b12eca4984b6860f466c00a8695060e06ac0d082d70d2e367c734811f1bbd0c1e8cd9119088611ec88485170dfa15e4803841d060e315c31843078d2a027c884939f2151066e00a809f0d2a066c5ea8bd301460c943aa8365110a0c1a1b2c4750b010c9634a82d683371a5416b919b002a027c34a81c903360c1e34b8e47160d066e0e4939f1bae028c088921a802b110c07d80150aa20604044809f23363f1434a82d71bea3eb40cd865f1e62041414f401581f600520cdc551256a466c04f946f112100562a892b508864ee48cd809f23421c1c81b819b002a006c192867f0bc1005622193b9013e00541b2419b8aa24ad48cd91a10e0e40dc327869505ae027c347808922863cd40cd8307229246bc4008b07291e361c3e24697a49e051c535450b8d2e2eec1cf850a8b8b17143cb81ff04023a3c49c81028967265404f922d09651a6e5d681ed14ad1a5e34b8c64813f1a6c1aa8345011e31d404794390d360d541a290931f82193ca70408f813e02ac04791a48d37313c37e91a921263644275912d07660df47e0802d805a03e632785bd042e03e232fcf3f277118ce32f8c7d07423aca140c06f050103e63198d850c6d005600a864f217a020c07c8835075615c234bcbbb074a142a34ac24308864cb42dd85bd0c9e46a47e0468f81021c1a0bbcf1302ee0434364868f075a4dd2347c3b102ef00ac8e580f51b61035e0bb80d68ceb16a40aa43838d8a0e0a244cd21091235ba001c00320fd19ae9cd8c410471199e25c866b273e41d433346518f3e1a5c10644b988864b9c32884b88ce718fc3218a5c8ca3038c32846678cce4c62328c44f0056005c32891088cd7110c88484b911b212da333c01700364bbc08846518d52174c34a46238b6a1e6431686008bef053c52f41fd87160e3401681fc8bbb1b1c4b845db934226442ac89988baf387466b81211cf50126024923919610126474804880d301a462681ff189117462d482848b674e3c0d987e28b432c8413992988b3f2f1c65e459989da13e42f3459386da345a2b4c6e905c24cda2b3c2e92092270a294c4432049149673c8c65024a378a287c13b0eed143617092488a172eec63583a31ced03164929457123902f605e80c501822fda05ecc6b017a352226dc6c105363fcc16a8cf524c21f5c21a8f930c35057617386450ece05748be449b8d5a4102239c52b25e511a6321853b067e2d84150446385c224c2006c3c7001a43f221ac69f088610462f386e4881713dc0e943d989ee28121dec4db1f0d0ee632b946c8087005c02143ab8c9e011a106c53b0419008e0118ae8853314fc14c437b89c63f3a1b9c2a505c5032e07180ca8143150405043638a5e25e21a9c0251481003e335800e864f167c2fb431b83d237ea18bc35312310b463748962859f137c89342cd86b221f20edc6af03b50a9e29782cc8533191c71542858a7641f2132c5b50c45095626c879f067e4b2a128c42b11e508d65d78a58846318fc38a87b10fd6475c19d85a70ce905063de87cd0281088e32d8717299a08fa109ca37029d077e6dd86e31b9d07563718ca48397199431041a9a39a4b9a0cac0c11091064694b8fa0803b0f3c00e418d89f205e616b9004829b508402d41498a763c2c82c93b6826f03bc0d8921281970af408a40918e0a1744065860f00320244308860302f216bc32885d70ce60d7c70b40cb8c22183c065811981262c8a065c60f0c2205e4065871111a9032e382912901221c1432886890a9215042a680910c221c1430181790b5e199c1c685ff27de032c1b1920b138902862b48524812306340bc86510e0a2c1430786111efe028400c80170036052472581d5008a02449168861029a0a8428b870b052202dc7ff811921ca26ac6a2905b04620e5458a40a18d024d94308860f0c0619449f48b05031a05e42d791ab0e0a024c2eb8bc3064a32741b18549245a1cec7f0933f027a12fc23a8137005202847a9418d8d0232820c2d3cd196d05e6307809302f20c048728ded05ae358a0bcc5af0c2219442eb860f05221b2435e4177840223120acd383253607420abc1bf269a032418a414f83da0002050c35325c200a42d9861f02ae11a439e86a9058a471c0a780a11c8a16849d38158829f053c0ac9215142a26ac5ad920500e628446a6415ba67a3f84618415982b626aa0abd11928760724a5085731d0e374c0938cea81c318f43208a0d0c7e18f45a9863d16f203840ab86f10daa202c3de87cd028218f42d18ba0828310f446b40e18c7a03840a081570daa202c3de89a5250e2e820abc63d2861050631e8b7881c318f45bc86f109be))) (q (q (ReplayFast.packedGroup 6 0x23d447583e10fa24072082c1510aee1b0408284bd066602dc46340f982d205ac07c83cb02a21b7c36e858081f3017c0b4884f0e021be4041808902da4e1c07c8247086e0f3207cc07d011203e46c7814307920f547b6416d82d605c404182170c5e00bc7a880e70dae1aa20b4c1712341001e9ce800682b735546bc85df1add001e98a816d0c9a001a060c2930541001e060800709e2179c151400781824c5431d806300ca074c1208179000e06340b486291c7e38ec1d18c4a800f4c54060863b03a609040bc854d00c2060c00381c302fe056c18382f4831b15340b5927482f317541b0416d81821534381860d09f605b40bc8b65031a08c40b585a484631534033806100ca060c0e18d59180e45e40ad8d530406357a0c6c4fb0e064e9c2cd4179881613ec0609289262a1534030806502f206040038cd9031a08c43148d5a84630184118811f1a3508c622e88da831b019c0308d73023e34720bfc06100ca2ff40958d5a82f313ec031806502f205ac0b486291b2638fc0958c4a82f313ec2a6927482d3018c033816882db193498a41699c92314c0958d9881834c54381816d02f213ec06082311f7e0fa40b48d3482f305b407d80f7262a019c03080650baa0d841b383e907e61ff46ac416d81f64c5431d854d02fe05e40c6816d04820c1c17a868505050c1e03088d50c9605ec19a805d067a300a17ac06700c201946af86291aad09060308065274a225c42d88a9114a0b9c13893f70909063698a806300c201940c68d290c5234d20c6c1790a9a05fc98a870329be13c42f3806300ca06343148e38831b018c0338e4082f305fc07893150e06018c033936f0ca605e427885e7031a09041f78e408483018c0308d351a622fd46958f7f173216820c6c16902da4d140c691d90a3a1c8a0c6c06700c2351c60381211a3905e6329936f0a9a08c40bc818c846315340b985a4831b018c0308d391a622fd469583a30b4105fe98a864d01831c0c27d8fc90a9a537c060817982d21692060c06300c205fc69c8bf520ce0494688403983ce030201ac5bf0d9a051c171814b006a15440c6864305ea00e48cf8231076e0cdc58381790a6e138421386d51016204c3d387e107ca09042c641798b7e052c36682f5006a051c1718039233e08c41db818d0c860cdc00f864f148a2a6c368880b102a1de43c8817915ce474c52a41798d9a0bd401a81470aa205e48d042f5831a190c0698147006a052c17182f5139626cc4ee86b706761b4400f881114021c541bf8a03085209e433d42f5831a034c01a814b0a6e0bd44d889ad13c90bd635b814713c614dc32185510676138421386d11016204c3d387e107ca3ee4120c071035e1f220c6c0d305c627c40a585bf0d9a2c1c0a382e3006a467c11885510b7e1b3401c814b031a1414861418d828e1b340a5803505c616fc01c919f04620edc0c684e120ea4e7c3278cb510a218c431b865d041e09042e18ac505ea29f495e8a3485eb00d40a3855123421b340bc4241957629e495e8a2c846311242228447005a0ffc017418d806a0b8c2df86cd0072291436888110fe22cd4518914d028e00d417186cd0aa246845a4817986fe1c1a01ac2e3006a2d34171803516e2052c57e807f0b7e190c1de8054806b063401a814b05c62c0c0c6833d09ae1b544058179102a1e4403f8f870ef218ec17180d313e228ec0cdd1d314fd06360bc814b05c6063457d8a2b03361c6453b419b89c20b8c5158f4b102a1e44596819b165e0acc53b419b9e2a288453b418d831a052c2df8054831b05e403f818d13c905e603f814b05c6034c3668ab502f2066c55c89c7143e2aa4321884d0c9e1adc213801f0d9e2b3440588110f4e08c41ef88e7159d066e1718035158905e60a586cd156a01fc1718abf145e2dc43218f868297066c17a814b05c62b141208ad28297052c0cd82e3028e1b3455d817915aa00d456342f585ea051a0cdc14703360bd6366817885670b847cb42418d6a13120cdc14b031a01fc17186ab251e1b4440587bd0336157412086e9266228ec5998b391bb610ec159424185c629fa0cdc6431142403c19f91b0831b0b8c17082f528a9052e0c6814b0336090452d80351485090612082e105eb2a2401a8a9a84831adc03f8643048246c4807424180fe2c9a0cdd439028d052e0c68643028e034c0a58015223e50ac19b801f139d052e0c6814b15d506361718ac5028e50e4171818d14762d548f888090eda4ec453f418d85c6034c4f8860b05c62ca40c686cd0c161c1c03f864f028e0b8c9088fd1232a28ea0c6c2e328a9034e0c680d2823703ec12140d383360b8c08d80d30c8a087414881e72452269c363896912362b94933913b0b4e06220cdc05b031b046c0c6833729361b5425f8fc32075063693d811a82bb03ec0c6848082374c8c08d414b806a2b4a08dc07f0995034e0f382eb0c8a2b9429c80d3101620543c880c115d5034e368868d03122baa060c15d202d02aea1e94811ef101e61bd87df276d0136036806f015602b46cb40398072027c34a844300f2419c0608475009a40fc06994510c2d034e03c80150391030603c8015110a072203cc69505ae00e400a809f0d2a01e423a804d01a62c1c18090e50181034e0a38b1d06025054060cf011e0a0e64781407980f2005434a88850d2d01e601c819b002a) (ReplayFast.packedGroup 6 0x2e9c13c80790dea01fc95b853b24e61b447069081102a10243c881b924921e1c12993b30f721e14219833d003e198a03ccba504f2019c5d3863d01062d1403c899905d20d744e14083974a019c5d3863d067e0214450407982a62e9413c8067174e18f426f86d51f0e4a744058811102a0cdc19e87670e2a1e44207801313fe102495781952391019e7e8806708ae193403c8999262a01fc041808585c22a5a041c64d262a2e745d2827909361e2459d4079974a09e431e82e91b3a1e244e14067974a09e4923863d0d5a350452893d5152d01960498ba080c70af4071906080c3518c30f405f837a2dc2027c8270dc60b5c30e85d301222b44423850680971abc842404785ce19d2008c2eb0ce9002e027804b041500160058047000a0044405889f0da21a3403087f51205011e43480050022202c02386d10d6a1b54475869500bd011e00280111016467444340118022224c3bc874b113e018c03282e105be0a3444f806300c243a4150885301da06c40af401191b6004402388cd00ce018c3e690dd11ea168c03c86a70f020a8203cc3c70a8a4e14680921d01ce0a82023c00b12061d9c44f8061239221a2008c00500221e9c02388da80bf137c46d404780ce018432191128023024c481400b8126001644f8005001621a2002c00505d2018c030806504e2011c00882290de2058c3a7878f202d011e0d8800480231da43c69016800b0014429400b80160014031806700c223d4429889f05d2004446d843d008d004648a801111fe1c0c0028853113e0ba400588f500c6019c0308549096623ac220804783621f2a008c00510a614e4005889f21c605e43a4400b9126001442989150022002c2a188ff0e064682005c011122a23fc46d90cf11d6002c3bd87bf2381002e48a889f00c60adc0054011913e018c03090df122a002e6a08886800f1ab47404005922a001c0028d41112621a444f8a1700c6221c17782dd0ef21e245b7400580f200440418d3500c2019c0328d59000a359483b8d7c800b019c04180610022002c6bb8085008e34d40a88d1d00be35d45ee8bdf000a026c04b809901f2120c44f8893119a49a40bc82ef05c2042c9f68594801701e40238011010634d40a8805f00ce01846ba81a51aca050c360800b097a113c87f8d471ae2161447f400b8906019c0308d3502a234740328d59020a025404d806700c217642fe800b1aa5050e008806100ce020c69a8079008e054468e805f1aea23ac2468d6b0be234d4030806700ca3564082cb1106d605bca698c06810b0044033806101064acc48780db00be35d45ef804701f23f1444f889311ea240c03f82e102e2021203cc0470022020c02f864f04ba018403380651ab234d405b8fdd01d245240a88d1d1aea01e420f862b1ad61aa424686c111d501e669a815100ce01846ba8ca1061618c407c890312163dd427988ff113e233403c88bc8107017c023801100c2020c05c80b70836105c182815b0286452446383c10c5e1aa408286c30d7e051448540838106056e030801100ca017c6ae925f17b6011c07c88ff113e224c47a810505c214b40b880db2566240c042890e8107017c023801100c218b404186c10d861afc4859391028b3d1407c815a8107011c04190f50286452446392c68287004403180611a5e227c44982ef110e0b5469640838c5a020c959824e8107017c023801100c24ccc2bb870b0666020c0a8810511d603e45f08d211ade35a4244848b11fe019c46181790fb6162444f88cd112623d417083d71085020e02f80470022018c0308d3b17e234c404180f991d623fc2ac88f48107018c0308fc51c1244347f48d2f00f74fac206405f8022018c030805f034e06840d58d231a2204845fa405f808e004420c8f7d1a6a3f748a4851b00521aa42bc806100ce02e4210841d0b6a242c86981f71aa5011e02380110cb60f1c8d740478a8e0dac00888ff008e243c466806300c210ac69b404780ce03e4008806100f6351c865808300be011a03dc1af002203e403d808281f3213c023407b8896151c03380610a42301c03380611a8e019c03081211a3a12840968d7280bf147402f806100ce01940088d59042a05ac15440478106193c008805f00f6011c2b8407b81064b141e585470022193c0a2805f047a085c01780f910b201ea07cd2c50796017c0a280f7005d020e32780110106454407c86a3261a18bc11e40f98106454405380a50a8e4684327814502860dac008805f00c203e498683cb098608f410b862d005e05ac86580451c9605a435f8f090d5247cc15d8c011a86048468c4169a72205a20b5c547106a46820b4c6dd0766186a07cc0110286193c2a3806700c2114428f8d750c6223ac379806700c2347424684871ad6402c6b940838a8e0dac008864f047e0eac1444011802219549bd8c5d0e02454c03f80891126227c46688db02f20b84357881b0c8614d4481401181120044487806300ce23fc47a88cd02d636e47e287ad1e76236a008c01111fe243c044808308562332041c06300ca38f411992110dbe390a008c1690df21c0407c816d0286051403e808304ca18c431b82170022091a0bcc8f502e340047d5806300ce019428a8893113e1a6498d416d82d21c0447f808900c6019c03088cd02d63f1448788f511b60f843e890dc82d7018c0338061121e)) (q (ReplayFast.packedGroup 6 0x114148862115ae53446cd80dd11621e9204cc2d5055a011436382910e120afc04c86210b5a4eb41668ff3085e48ea04cc7090c060264300867f19ea2654a6c40998b720ca403ccfc119e901a636382910486011403c90e900d20a0c301908680d3090c01290b100f20a4487486c70bb20b541528ff319ea4514049860313a6245c21781f3243e0a5c2e082670c5a06942b7805d020630cc6568cb30f0601a203cc0450d8e01e491380ff0b5a037203cc0450d8e0a4407a846f00f20b4c3848aca80f31b1c14885ed0d5100ae92780c501a629aa012c0e3004a00ac1918291013601e438490f1005d01e601583230522239401280e300f203e404c407981360c8c472829100f244da04dc32311ca0a4404d813f0172251433082d281370c8c4728291013603e605c8945070a500204dc32315a2026c1c440e380560c8c472829101c64c4c07c84ad2659038e01580e325c203e404dc5ad0135038e0158025021a4ce419180791f050096015832311ca0a4400c80250052038c2dc81dd1a7e0e2c6c38389210e41d487480a7016e251434a854f08623d4c32982d50c3d03e609f80b70225038e014802500320c8c472829110ae038c1c4838703e6523c04a9413095a0d9c2e086030c0a078c049825f216e04f44e980e79be622d2071c025014e02dc20b8a691902193483a409ba39a20e204bcd410c3901e602282428057025c015832f00360a44013832d159642ec361807916d6187204bc09b012e2514148809d89460e1a04dd0b1012e0b0415f82d50522026c05b819f035a0e1c40f850b0b3a3dd47448443147e0ab47478a3f0e1204f4247809d1bd2103c18d8ce519a633ac2c28a4e813b10bc9c6409ba162025c16088e50522027404d9175096d026e04e84a90d4642c4464809705aa039c5b580e30b3a3e4404d80cf296a1a22073c6210c3e4e5c0498fe313a63b8a071d0b105aa110c51f8097057e3f8c747409d812e0e1c05c8304813716747c884970389025e4728291012e0e1c1c580b70bf217ac3d0409791ca0a4404d84a509320b4c04b838901720b2204dd0b105aa02641c2861d0c3e03cc0488e970a16024c927409981060e2204bc291094a504c2fd93de81070a447c285f9095a4f7a03cc6c30bea187a033cb83176a26ac1538aa680cb2bc497e8ad2807f02940538c6e803f007c5d38d41007e007c5d380670c1a2c5a01fca5117462b8c00f8ba700ce2c5c54b82ef05c24ec43b8878b0f0e18545d2401f80f2007c4ff80d300c9007e00f928d00ce2c5c049809f007e2e8200fc079173a1b340338b170106024c5d0814b0da20a44409881515c60a8439f8791003e03b45b484e5037a508409991651331020e03c8067162e23dc0498ba101a6052c4ff86d10522202c40a87e701062e9431e915d1eba2e8c2d386c70d520254793803e812b07cc10b91fe810701e45d080d313fe193c0338b1701060254a42854f069a49e457180ed011201e45ce899924ce1d4204ac067162e2d14305864324522e8a041cba100ce2c5c01fcb69007e2b8a03ccae301262e8403c8ba524e61b340338b17003e09e43688b69102a50843c8809a80f302443828ba100f2079c03a809480f302445d092730d9a019c58b8ae3003e1b445b4880b07ba1f9c5a2864300ce2c5c89e809680cf019c5718ba701061b54409873f00ba01e44cc81b1278604ca03cc0670132294403c8ba115c6007c08d8b68813301e45d08067174e020c15286b706e6051c5a288fd230a2da203cc06701262e9a033c0990c0a020c1c88ba10d5a02745d2863d15c6019c5b480e30bce16647e280791332499c0e4938d173a0ba45f1883081c701745d08ae3013a2e940338b6904f2020c65f808509ee13b44a78b9d0ae602ca04ec6090133017404c409b9386266204cc09917422e8c04183911a8229440f68ae301aa019c01e8b690d821b8c221936d192d026602e8ba30106350452881ed1bda053c3718c96810b07546584083897e0e4447b92f709ce138c2688b69174e2e745c2888515c601e45d080910c0a2e945d18279152e0b84718831714a101e664f888523361c0c2df84da80cf00fc58b833d003e021403c806703ce27fc04c8b9d09aa020c02e874d037a2d1413f921281332c5c19e84570b7e212c5a2836101322e1430481491745026658b84f125ee4cea01fc0670c2a007e03c8067174e00fc5a28643067e0ef400f8098810b01e40338085174e00fc5a28643067e0ef49148099962e025e3058ba2810b019c22b85bf01322c5c19e8097010a266458b805d0dc6523465c40998c2a019a04bc067067a021404b87c10fd6172c2d486091745025e25f833d26fd021638086091f922e8c52885a903da172c3f7875f00ba0822041c08501062e9a042c03f00b5020e033899905d23504528860917463f4454b86bb03da0b2c14782ef168a39349c6807900ce00fc5d3884b0c123f444ff8011174500fe1e7807900ce19c44788083133202145ce803f0e0a152c3688fd110160dd404ad1a113fd021600282e909ae06dc36a91e3102620543f087912616055c4478315080e0664136902b013a25ec3ea408380ce194c04180d313fe2e7404482e309ae1b546869471170a10e447b8291265a16f42dd931c8107154c46a806680f3019c22b807f0e0a3cda033c00508ae23c45d2863d00ce) (q (ReplayFast.packedGroup 6 0xc455b8099163a1ab40a193a5145229d4231863d011e2c8204cc0550c1e29d45908ab704f20b840a7408f806201540a283010e0205442ec8119011e05240f6809901aa0a842f386c101be09aca038c8d0c721b8c76a40df81d608e4020821701be12c43444151806210320a2c055028a183c5908ab713c609d41738a75029f38c40a4c031145105160a18b1d156e4e9402389e2828717640188a2903da00c4295811900aa03542f386ff223a1b8403f8b1b1f862d0208cc14300aa1bf41b58b21023209e455b411982861964018840d00aa1bf41b58b21163a1ab432d863b156e2c0c53a82e127a60464298853b213a007c1ec8b0e8287278c3258649163a168414181e7006210341808e9482334e9458182511635015608c8b230062015209ec2450192020a040d117010104c613d8c9b0ac101b6036806f2149048637385330f5d046e788858a821707245ec4105a3ea412a081d4a1249e3a1a07cc4c91f9903ce021935c81c71844307865901c646a41dc803125b9038e30880310c1e0b5c32c860301c645e46858c41270e1a22071c6110122024c3078603000208d40008bc303da289c51c84270b3d03163248031160a051a04ec04310161aac7e887ae80871b540218d1500861b4435986b5172216d447686b10d1a00c414886070d522e3c8de8053031227f2029c291012a3c9a021c04300a6466c01880fb2126016a029c0430d2a014c04e80bd0155027627286d480a71b5436886b30189010e08180310daa137c049805317020e0404e80f901c61b443468b7901e6495c491865b06b60224a5e81cd066e304c3f387f916f22374569805317021b5425f86cd008616dc017801303e63d22079c05317022de446e8ad307021b54368868b0136263407982e128c103ce13c82910c7a1b4434587fb0cba0a849428cf7243e2422071c6d50da21acc36680e30da21a3436a80f3020603e400f852f15a627e49758607031250c207cc6d523da4baa079c10301e603e436a80f305ce5172081c6d10d664ab436a40f98da21a2c34686d50062181c0aa943081e74bb436a40e3947e1d1430384e50155014e36886b30d6a014c5c8860b0061014e02986d10daa192407191390d664ab2071c64900a61b543059265212a4bac221924510be337a029c6d520761b4435986d500a603162728bb080a7014c05ec6070061014e04e86950daa1b4435980ab09c2014c3058a0f01a62ee2055cbab0143034c503409d9f3e1b5204cc1ed0bb21a84353936d00020a3435d82950bce103415887730dc61fc42c992e6800b00149d94083800a40aa03ac0050e5101a6a19827304f22752027c861003d00c601890b105aa0a4402782a100d21b2434a80750c3e187472585af01e6520a03ac6950d9242c4327829105424eb48d4802505aa4b342da8b8d085e4cb40228041193208f493286650c461804422800f095a027451f81c9117e0962034c04f0c9e00c485882d5004a0a4403486c70bba03140e5404fa1620b54012804f00d3046430e404f809e009485882d50d8e104c034404f804a42c416a804f00d30464310404f809e16d49968291259a1b2401881311e2a0e14256809d0106097c09e90b70491013e364802521620b5430f861d00f203cc0498e4b12be16bc2838a3f01320724a4189731b4a2c32018c02521620b5416180a10062326ca4a90830156024c725891712be17cc4f0804f2246187c340822080630a4485882d501421a5415080310be6422c30f861d01e633ea018d0b10c9e0a4416a80a1054246a434a82c3004a363c8ea85f90bda3dec8ed8031008a01049428c9901d61a1c37f806900ea2c8a034c21d004a42c416a8069147e072445f85550a4a347c7418e7f017a0f3c12d90c881574d94a4a40a1804a42c416282d50522028432791a90542031430e85f30bda07cc1fd86a91f8210bc055878100b62c8a062c2a11c9616bca2580dd01b602fc3c08b9e8143326c08c9494813718f435682790acd01a628286950a0d014e58e80d313c5009685882430142026c16a8069004a0a44062867101221edc382861d01f244e458286ff0a0637a402d8c172312163c2cb8f9916a200bc0dd804101c608fc34085b5000a014c36385d90522129c30093bd0fb2175c15f81211c3e3344063841481c7026c012806921620b5406280f9160a1edc02d80e281f342c416a8069004a192406240e38122407c31940d983ce2efa062c6211932024c32c89d3050632aa04dc09b014301a401285fe813742c416a8069004a141428388030d2a07240298099a49e024c01540798c3a024430f406980d2009414880790d8e02642d690b105aa0b0c30085d50c0645147f980930486512c237948301b63d9448b842f052e18b4130800f1dce02ec08781a301420fc204cc0790d8e01a414880991f96011406c8cf508de1aa41268aca813301e416a862105221b1c7f980c501360262062c65324c20ab204dc291004a01a416182d5013618847c88687055a40a42e2409b854211dc37f40999b620a8204bcaf9036226aa03cc0791a82187a03cc0250486025c307809101e6024c927807880d3009414890b105aa01a430e861f0126174c04880f30392493c03c94dd03e2089203cc1c920522062034d0b105aa009414886c700d20ab404c93df03e617b404d86030caa46a47f980788137) (ReplayFast.packedGroup 6 0x52e1528213178505068518fb2804300c4010411381de4704263920c82070c7400f40fb8d5a415a00acaf9002a06f407d8bb4802b005407dc7b7049d005600a85a3003d005600a8af902060b845534015811200ac07d80151cd9040e5da852d15f22e0c18c81410f120c541358716804b0e4401240df9356037c93781030e0e02045ca8bb5154e2be47078a65006200ac280808a82072a9c10883c715f20ba432d90cd0e1e2e545e293250c7a0c84532803100561ce45c140df95f226ac00f8a950a66037c2a588d501362f1206fc9ab003e2be45da924f154e04ec3bb8a65006200ac9d18b82817f17fc1d98054812f00c40cc408b80560b9404580bf0aae025c03f81c901a20ea49278af90bd2395c63640bf811600ac028917306620724081802b15f23cb403f8211017e285487e8781077e114c1a994a8817f1ab4786408b8056022c028857f06620724383924f020649bc14189d31cb9022e015821105ca155c045807f01a20ea492783f91789022e05f808b0b7e0ab404b82ed052200ac94886190d8e4f7c2f685f929060eca05fc2ad2522037c1868cf91d2e068482a8b13017d037e46f89450ade06b412f8dfd0af90346028802b01a2022c0898bb4811716fc6f3808a81a301447dd81c91a82379c06f40bf8c9a1baa04bc54b0ca6441c3828cf91d2e068454983c720a901460158051012e02fc54d91730b3a06bc06880431502202c40a87bd0f220bf40ac814b12a249244a0415995a64924542414ba38203bc29e8a8d0cfa43ba068c2e504222a1c547895305fe2a8a05fc09700561ba40a582e5176a45cc2ce81af017e2b4c0688af4817f0b9405f9325062902fe3c487bd017e2e520a5c051008620543c8880b0056044c8b9859d035e052c47d8159284a0c520accad315b2257431e82ce829745cc2ce81af0086202c3de814b15a647044b4414b89a61ad4170814b18aa3bcc5c0414b9de626a2089c04310161ef45b88b8b23822682068cadb05fe259a05fcb83238226aa04bcd4100a316fc0a38051003e1514068808b1df6052a045c30101150146028830102263bec0e4866f017d0146284802b0602014404b8efb16e207242ed866f01de36fc2bd8da0812f0c0416b8801012e397c7828db71d42381a028c3012706014477d808b85ae20047164051a706052a015c0510c2a13e40458efb00560d348498159226203ec86a861301da007c0a581910bb6127c3988559271a1ab431e8bd71521064618081c9032225849fe81b3099a3a1a0c8c1c9017d052e18081c901bf19bc18640bfa71a39ca045c051226203ec27c90d50a9e424c2b992d70e063c62028c02b0346022c0a580df0606424c05f80508117068c06f8303003e00ac1a6854f21262e6c5d494a1176a2e542668b95032218ec32d892d01161ab45df4191a51606443a181b31279068e1a68da70d4e00ac96e40df805623e4929802b21260c0c2b980df02270c0408940df81be5282089c2d710023c1a06fc14b093d022e37387af0fba2ed47e989aa80a30524226402b8056196c8da834d2126153c028946b09f2021c82e927901ea517c30c82810c4e363a028c02b0cb646d4043854f069a4be493c805100a611e2028c0f5052211ac565402b860600ac028834d0a9e19341fa83c5212644c47ec86a3116e037c8a5405180560d342a7864d07ea46d402881d10082022c07a863481170f142a7834d0c9a4be40e8804119be0d342a78e4b0c4e1862028c02b069a153c32683f5078a424c351914b034a00ac351914b0a9e0e5c81986270e0d00ae01594210a9e0d3423f84490c9a0fd497c91b5078a068c849805104361d0409840518d3e00640ec808b01460142015c34d0a9e19341fa92f9236a0f140208fef02263f646d38cdf22f203ec9358e4b00561892089c64d236a01041a6854f07ea4be41e281a321261a7c51e81d9284201040458fdf00a3044c02841a581be22da0d1c6a718e601040e841139066044c224847e833f151400f4199812603120cac27104f227b20c6cb4d25f627c2062c6cd02e200d406286208313179402a417f8d6e28920b8c1790d9a46140b841798292297a0b8c6cd00aa139c6bd88150f220b5c52f8af1029201740b88cbf141a141c431862082e350545b74015802a14120b7c28b00a905b6271805482d7079c1ed4165866e0cec0b2805482d300c401e40e98d8e337c06e80e90301057e19e805482b719245688d81042e08fc1f68d6c82af0cfc97f820c82a7079c9a14143806200f42cc88850286466a0a8cf8b053d020e2038082829f051c5784149854a051c57882a5028e052438c8a9e82931adc15281470da220543c8814926b6508a0a4c6b7054a051c368880b0ef22ee413c8bbd1e2a083c16d8a9e828b2ea401841438bce1b7c26d4119873e015206fc41f20f102662a3865b01120f0c1a183fc811f0154018805d21ca0c0465b405581be25d455b8055011e18245908143163a026438181190dfe14ac9d2809a81bf026408c931500a902660188ab7011e01543048099028a2c743568a29164209e431e93d514e9026604c852b00fe3c8c06f4145811e050e302805481332c6c047805512ea02643028b1c813306dc04c8539274a001c0a18b20800f49243c880068287182402a40df80aa3f1407d85e721360f42047c08f163d02661748ab6811f))))) (q (q (q (ReplayFast.packedGroup 6 0x3b40fb810d1b5a0b4c5698907236d031637d860b0d921edc32d815b0d121a8c2de8851211604340c3949e8103025c3db802b1f3d003604b805100161edc01582e30d9a0cdc0068081003e02ac18c804310161ef441688dc81570d0c1a8802b0156154c0448f730f56030e21786831b1d02ae0bb80ff0f55003604b834306a2002c02887b700560b8ca1380ab0a8a0f1c01b91871076002400640ab803e025c19b802b05c6010c40587bd105a2b4c04b805100160b8c19b804310161ef400f882d01560ed412e87b700562dc440987e116c6275c4c640ab8f6e025c0158b71003e010c40587cd1e862d8a028c5bf0d9a014430c4083849e37a2028c00b0cb6013404b802b05c60a4402188150f22202c3de86c70b6a003c35480950072014400b801b250a021c1ad835108aa0a8485880eb00fe09ac15c87f30322261c5698907271a0c52028c00b05c60a4432d804d0d8e16d435480951ef6014400585b5012e196c02680750d9a00ac14886c70d52025401c910e80eb152c1e28ffc80a3002c32d86cd1eca025c1718291009a1b1c2da86a9012a00e42b9802b00fe007c37383a90a02014417e938d21de1cc408d4039877e366a006c545228e36249c290fd0b6200348688fbb0d3a02e416482d2806f085c3fb401d8a42007a005c037010601d402188110e2a002c94180aa801701d402188150f22204438a875d006e034c2bf801d00720f3c04b83910106285c03493c7062a094c0c580ab1e8e1024063800b086502ae03a804310161ef43f38291006e1914069857f003a00e404b802b142e2a945c091bf1f36065426f84590156007a050c8e1003d020e01b80d300ea028400f80830086202c3f3809723da19a2041c0a1003e020c03a804310161ef43668add012e0a440158b1915a610ec055cf9d066e0dda050c08300ea007450b85bf035a0712041c03701a615fc00e803880eb007401b80d30afe0b8c01c403b84de4d8a01bc01d142e1b3435580970eae270401b857f006a010c4058813102a1dfc3f0879113aa27c4015807f09361ebc01d863b1eca24aa01bc9d51382025c1c8801d142e284c0348a0710ce18f401c83cf05c600ac0218811102a4bb438a879103722264602801324920bc4012c409275e001200ec025006e15fc06989c1004a00dc2bf80d3125e009401b857f003a025c0a38043102a1e4440987e101a619c450b89d5007714e41c8857f0d9a06dc433818d062a0c44015826d04ee0bcc4fc89f3111e020c0d140258612034c3ab802500ea028450b829121d2034c2df86ab0185009618480d310d6270418480d313aa16fc50b80750612034c05583cf0c9202843e687bd0ce200ec012801f012e0a44874835725da01fc4fc82f72162261c150402590ce010c40a879110261f84338852d09ca43cc7138b3b037a162c179855b004900ee1e7804310121f1c34f869d0d921b1c2d889fd141e007c72d803b09223d0c22080f91c1606fc20283712819030e61381bb0f5d0286405804300eb0c2401a4039806e00e403b8043102a1e4440887150eba202c148807515a611a4562407580ea2d642348b8080eb025c1c880a113e209d49418f470e8e0c7c20480c70866094c0c5800b8f6a002c03a40a1942e11a48d889f900d205aa03bc1a5012d00e636685bf018a23e450b803910161b5436892ed0d1a1a2c03b8154807300e436682d7142e1aac14180770f5e01a45f3407782ba500a01cc6450c7a0c2450940378142025c0d581470086202c3f380fb007200dc48e813d237e44448f24037807216fc0a48a17125e051c02188150f2220443ae880b0ece1f9c32281e7237e2dbc621901704e2054c8e487330b920f6c1138207006e030c03b85ab04961c940f74039828e010c40a87911016072c01c814701f6073429e89f8839b1d5c021880b142e16fc35587af13f2309c88b89fd22ce3e720e5cad30a7a275409ec04310163e6c53940fb81f63f440a380431016285c4919255125d03ee00f8097028e010c40587e7142e16fc07d81c50c1619a207dc01f0a663f4404b81470086202c3e6880d142e16fc1ba80fb013a27046138a1313f204ec2a58705087a437428983b50aae22e485a4025804a04f20e2c9d1032a2b4a0e1c9eb013906b60158096835700ac02d41958a1214bc04e417b812e00ac0a6415d8b7e0a9435b8373018a00d40a381ab0a9a2354368880b102a1f9c3c881ad02ba27ac2e781c302f60cfc4dc8065032a0c3a0bdc9bb02f60c3c56941c3854a4ffc19f93a0835b16fc36686b706e60a940628035028e1b4440587e70ef220543c881ab0c9e06941528301035a0b5c74f41ad854a4ffc0e18643150506ae35b82a50d9a051c01a854d11aa1b4440a879110121db4405877906e6079ca1081ab0c9e06b49ff889d038729fc8e98ac4835b1b3415292dd051a1adc36888090eda0c0415881e91a4e358a0d5c2a525ba0a34180828328220ac40f482d70f75069e44e8a88834b13d40e94199834e0a940cc81ab272a0a940cc86b7035a069416d820f26ca19744cd81bb93e214ec4fc41a58ef21e240d241ada3fa06941078e8483571adc8c992f083332a2429d8a7f05c62a7c1a78198834f1adc36888150f220a9417181a58dea069429d8f9714fd06967cb8a888347135c2c54191897e139c02a87630702503a0acc33900a9) (ReplayFast.packedGroup 6 0x2c011800917720094404876d153e004c5d58af12762297c1489285102a1e444318bbd0a1a06bc17086b314120384a18900d272a020c1959142804b002407940138016024c009800924fe1b44404876d1772297c54f93b115e1004e01180250a6a008c0128649160a010c40a87910016004c578402581260024420402380b6008c3db809700560f3c1c8800b01262de44d280251755008e00580930046025c015804310162de45de89a501c24d6c1674023812600da004c00b0126008ca0a80930016008c0b8860b00121b341808283066a0b5c7754009807e0024049800b004605c4305802d00a600e400590c70da220543c8800b177a2a7c57882b314bd016632785b5042a4d1c336826880a716d49cd81f50cda02ba01cc0930016008ca0a85b50d9a4f7432e8038807f00240118093001605c436680371ed200fc3058706807f022405190bf0c9e182c01f8289047d00de0058178801342fc049800b004605c42da8037063a0efc0408008806f024c011800b282a00dc32e86650073002c5de8a9f15e24e241708752806f024c01190bf0c9e16d46c780af0c6208541e583c9006e1a7c358800b282a05c4366860b0da220543c880390a8e484438381c1103a02ec03e90c4806f16d4327863107920f2c01180af27360854049800b282a42fc0b8860103ca182c1c090c70da220543c880370a8200e40e0859d0a320eec7c2817d193900e60058149029e4d6c3c38a5c806f1b34383921100b5008e14880370126016401c805300da002c5c3802300162d4c506922f177901b60498053006e00e42da86c70016025c4f5804310161aac50489bd0f5e01b40d2939480db002c036913b199d01b60058965167a070a029c60b012d00e604b860b012e00ac326803700b216d436386a90086204438a80930016014c03a80390b6a452c9da88a708aa039409840538126002c01b804310221c542da80530072203a029c097005601fc01b80590b6a1b1c35484390086202c3e680930016007c453849f0a220ed474e40398cba283433c8bbc806f024c366806d012a1edc01b802b0c4100de029806d012a0164049809700161edc2a590bf0c9e16d436386a900ea0d6c01b8455007252ac4778098807342fc2da808901d100de01b803880a7024c02c85b50d8e1aa485f800b00a5025685f80590b6a1b1c35480930016025404e805380a62d7a04ac093217e16d436386a90016014c04a8b2a813b42fc2da86c70d52010c40587bd0126002c02990b10542261c5bc4099a6b64cc40708bbc80db01642da86c70d5210e40218093001601b404e807f222a029404ac5b50d8e1aa422990bf012a02647a740a590261f8440587cd0016007c24f8511076a49945d58b5318d22ef204ed0bf0b6a1b1c02986a880db016404990bf0c9e16d436386a90872010c40987e110161f3400586cd012e0254029803900fe445400f849f0a220ed49328f6517562bc498589a480b316d436386a90126002c92e91db00b201b404e8097012a36041ad928522aa29aca0d40a38b6a01b405280b5042a100204ec5b524ba476c00f8093001652ac049800b16f2283429780970c162bc4a188bbd05ce038499840238126008a02cc5b523b6016485f802d1b020266942805a80b3024c2da925d23b6002c04b860b165627ac4de809c806b17042b784ba804b135c36a88130fc21cfc40587bd0a72002c8ad81b3250e03bc9bf91c1104a04cc0978461080e01640cb843f0682158c3e987948047002c5d5401380162eac00581bd202e2832006c55f003d002e006800b029a025a005c023001a004c005815d1439002e01180130016193c0068a3b0d6e1b4440588150ef21e440cd402380261b340d380230a762c9c170817f0da2202c19f853b0c864f0ca3a4023834e004c56982e10dd2190c0a3800b006a218c3558ac9101620343d781eb003e290c0cc8b80802700340118013014629fa009c6e90046026402188150f22204438a880b001a1aac59480c705c21ebc3b2853b2406232c01d84df0372025c1c880130a1a1e1c012929c818f008c006889d15890316148931c8147010c40587bd0fce1b349e186508047003459980a3018a002c02180990d5620340f5801f05224a1404b864f15ae031c2ec918f066e0a8401180cd10a24eb40b3842e818f031402180990d5620340f5801f16fa0a44005928515ae008c7a7809518690316006805a8133002c006805b1112010c40587bd05220a84942802301da026403f80c508d24fcc968846108722ce43648856818b0034148800b054203b404c807f17de010c4058ad316e22a24170877f1665028ea298ad28133218c02d403f814600fa043c38b1efe4992040c099042e20dc0174051a3da007a006c081001a014404b802b00161edc366850107523e7400f840f00fe0b8c148804310161ef440a865b054203b46d680d107662b4c3a8836d0922260a040c09700a200347da8f9d003e002c20787b700560b8c02188150f22202c3de86cd0c1602041e080c5010e2b4c49b93c31b59031601586c905220a84111905f0c5e0372043c6c9052209ac13e8bf9021e021c1768b6705a5021e187831305c22532040c00b012e0b8c028800d1f6a182c3648f9d003e103c0158291008620543c8880b0f7a196c1fa83f7010e0204062826b04fa08bc1508de91ada)) (q (ReplayFast.packedGroup 6 0x69c748807d0156021a054c08b0d5e0084027807f016a004c40287eb0caa016c0a6802724ca0cdc63880e8812f0374170840f00f9022e03a802101c603e419f853b0d5e013c05a865500260b8441087c32986009414882a101da0c64233402180421edc03f8075004202ec009802300721abc138808b24ca3c540a6820f0dce3d6c30180d88117008c03f8075004202ec074808b01f202d433a408b80721abc011807f0ca6004c81b8611011600dc51f878903b60484041408ba06e02a2044c7b700fd00860108023006e016c01c86af00ea09c400980b500a604e401f809101b23d62010c0bb00b6008c01c853b0a6a03e406c80e50072004c0d3845b11aa0c62009c0210026191c01140138026016a017c13326590086009802100b601b432180e301f1004e017801301f2005406f40878752021c2a98f6901123a44682825d081e030c1da814d066e133c0c040878a02022a041c337004d00be00980f90c8a008a009c02f0122020c00986110062038c0438075006e03cc012850f00a5021e2d780ac8107036c29a818c805f00840364013804201b4048861109fa130400989df010e00c430180991bda0c040748ed51e4207b40ae80828027038c8d5863b0025008631f805b0c7619c404b863d01f20084009c0db005e004a056c133030d0086338818c802716bc9aa83b91346004c201945912120082017c5af1106085c01740a1826a0ed40a7409f826a155c050409d839203cc734406f822a07242c04027833e05341fa40118022009c068809906020b5c02e8cb6805f08f41f5863680232ea4008860b005d0046013809f01f213ac0748fc300de1bbc008406f804e027c0ca802709d63f0c03c80f901d216a4015809f013a00bc037888518a2052c19b86e7205d01be2758fc3004e03e407485a90056027c04e80ad066e01ba056c5cd0fde1e440118075015303cc80b406f804e13ac7e1807901f203a42d4802b013e02742218479028e1b9c8b8402f805e13ac06884430726009c5d48618802301e40118011006d00be885802701a229c430c40278d8203442218fc500de009c59f809f0c2a0724141936d0e19009e03784ed01a21b0405685290886009c19180d320d5009e27680d100de1b04056852901ea03f47e28027088649043ba86fd0df63f5c14d861b2176207c017933d01fd01be27680d10d8202b4294844307260e0c1c2806f24821bec7eb829b103d01be27680d10d8202b4294838508860e4c07a80fd004e11dc469806b00de02a48c084b720a6050c64f40ad8d8213b406892b52212311437e8147032e12e4056810719e60c2a0cbc4ed22121b040688443075a06a2056c4ed188a442401386c101a2199a013c6c109da03443098605004e442425c90ad06be0d2c0568c74804f181430986c109da034422180fd01ea14a48cc86a90526360c01391f881a702dc3aa9220805f46a42f1802e81a305146a080f90d2a00c4a1c82431a82034c015809d279203b40cb857f0392034401141978d2a35040ca80310d92090c6a080f5052206ac0a38c4f1fe600fc04a8196835700c4a1c84430d2a350403c802b013a1b9c99685a722e106663578198834f05242a88039087a1abc03a854d007e154c02d81a70dce14ac0d580f9063206b479c908f02b203b4a329295004506b631f853500d906ae01c83192495069e02982e100e9069629786af0dce06644cb8f5a83470b9c03a419b80de053a0ccc52f1ec5065e9228d7e80ef01dc13c807c832b03640114191887a0a120c6c0230c8201b200ec1470039062e005814708f5061e0a6819f1d3a053c00e802926cd01561d3805482ff0e6402a417d873601520bdc39d00a905e61d0805482ef0e8c02a405d80ba01520b8c4dd00a905ae216805482cf0e9402a415d86de01520adc4c900a9055e26a805482ab142422a401f8a46007a0a7c527003d05361e3801e8297159400f41498a8e007a0a3c543003d04f62a0801e8267112c00f40b185aa02c201dc2e1007504c63218156820b3cd4082412f85c238c208dc6ad0925043e143836081c300c404c4079826201e408d802b007b00c401e808e80f3046c087812f026601e408d810f09d203848f692628267046c0878885088613a41ac8855069612d407040798262046c0158078825f40b40974131806e14fc02d412f803e14cc01b411b806e14f401c407980f2043e01f8539006d0436213805481ff1a2420f80be81f712fc8dc40098012052a07cc009177d0056004801481bf002406f408f8012023a045c0090115036600480d880cf002403340f38012493a074c00917850396004869081c300244bf40dd80120b92069c009125903460048326819b002457f40c780122cda05dc009137d02d60048210814b00244e940a380124c9204ec00913dd026600490e4812f002448040958012245a049c0091221020e0048a4a81030024598407d80122b0a03bc00916ad01d60048af880db00245e2405b80122d6a029c009154d010e0048b94807f00245da403980122e0a01bc009135500b60048b7e804b0024532402380122852009c65706924c9a005c445003d0026049800b004a05ec5bc84d70afe01fc0048bb923e2202c3de89050046004c32786cd005a03b407b80f119c211844288b8f08724cb433582d70bed00b636682ac804b008c0058bab00ee) (ReplayFast.packedGroup 6 0x182465f8cb90dba0d8401d8f69005900ee01d866e804b001401b9415004619bc2ec861b0e020094008918327fe057c02e8cb906c2194c7b3803b92c252ec0e481b301de3042012c5d9006e5054011866f0076009402e92e1071a3634059890d1f1d00ee9fe86b90cde056c2ec88650b5201fc9ff815f0876117c3e087eb0f461fc42e580550402345a01bc0230cde00dc9fe801127fe1364002860d282e03540f6886d146e13cc30a802300764e2c17c837d268221ea01dc0050c1a28dc2798eee8073516c5124037800a1834a0b80230cde133406a8a37000a185430686cb0bde0ebc9c580d6806b001462187ef0f221c0c9248473023500be0bc8f0280470014381802309f63f52016c283282a50440f38e93005309cc8134023800a1c0c01880230d7e181437284f700524ffca0a805d02be31e465c81e706c23d5ca084029800a00c438180230d7e1b9427b86050602358c00e85f920224fec0b74023800a00c41808c9f004613dc0e98471253e0096018886500ba32ea011c0050062327c01193ff10ca017465d92e103fa0e3465c85ef02be10dc3079414804700c4010c301253d007665b8e9f040a3baa00dc05f15a5004e0049383253611ea004c0050df600247ea400d899a15647434009802602fc00280130db6003430680110012032c04680b725490026002854f00361544006861508da00249e482830db615240e4860d0022350414d80f501fa4a948bf8fff03c215d200dd2cf002715442a4801108ee0a840e48012801b009c006401381960892006c005001a1bec37286c30022152430785510392160408b9277057217ba006c00500261bec01386e50d3e004435f869d0d42003437e8f710e2602fa009c0050022179c00284770df60542006c0050df6004c23b800d02a1004e00286fb086a004a006c0050db6003200bcd410009002600480130dfa08ec23b801114de05a2009c00508f21bec008801302d23f52009c00508f21dd48fd847d0df60044306801717a6029c05f838f065e004c0024017800a185423c86fb0c1a11f40088ea3086e02fc1c7832f00273f5414d86db0d51002600280110036430c004860d06aa11f40208ea30c2a10dc1c780be8013001486185510a921bec00b801100121042006c00500221bec2084009800a004436186db00dd00160028011001a00248d38ba914da4f940b4829c8013003400e8091001200145d4814500220b5c5c48012803b00140068ba9028a029414182d701c23fda00ac06b033500360168009004a00a401f8009006e037403c80f9005a016c32180050022010c03a86ad016a014c40d8fab26be051c0058015001a11e407680fb013e058200ac005002a008c0298009006e00a401f8011008601e407c86ad01ba00b402d8643016a206c7d5935f0016051c03a813904d620843d9874f0caa0cdc8d68c8701420f8a00ac009005203cc01b802d00b608740398015043a0654004802901e600fc01b80dd00f203e4016805b0c86024c03a86ad1042400c3a787b3003a34cc14c8423004100a6004803701ba01e407c802d00b6190c01480750d5a00140178feb035e02d4029882120061d3c01a8023032a01cc11582d902c500d60029451005f00240168024805300a4002402d800a00ac014c01100790026002920f002200240b44027802205a2012c075006e037406680f90d5a01e405a86f70f2206c4051831480431ab4727822b1eb240bc06485ab0e5d007601b802300b601cc0ca807501f21ab4002816501e600541388f58802b00143738147001621e40854013800a0044282809c801f002c00e4009a8420016010806d0072001401b8075002602d44b6878904f2270a002c015001e01d40098021001200e402d8005004609d40d1853b0d5e02540d380b500a63ccc025848510421e443b587eb0f860c7c0d780250fd208b416c8071030603b407b80f10262462c42880f9008606940174025801e01d400a80130042002401c805b000a008c0d180b500961e4418f81af0d5e14ec41087c304ea02540188291032a125415090b1250a0a0c05e8e4b0c96073c07680f1066e317c413846503c6039c10c8439058e4ea2002c07500a602d4170804b0f2200ec24287150a761abc04a80930062028c3c392491cea19dc20480050f0a009433182cb01f1009630384af23fa16bc10b8060801f002401880210c9a013468280c50c9a00840048025009a00c47b28d0506ae093c66f800f005249b40e08027070213bc01a84ab0b39009e0108283014a19340aa802707620ab42ce929101cd00964d18618802b0084036400980a601d40128015009e0a3c170807f0132008416b802d010201dc2978008805b01fc010853b0a6200b413c8009811e00240a08051018d013e18080990042004c16b8bed01464f4a00ac30101320084009804f002a02941418828809f008403f804f0cb6036c11d82d7268252f4310404f8042029401c852f025e201c074820f0b6a040a010c0530042019c4318067009e008407180f9016a01d401c80150632016c17086d280cf013c01080e31c2203e406e80b5002601e441087c3007200dc21e813b01de06645eb806706c6423c1da81af066e039425f82fa809f008407180f900721abc010804f00fe02d432a801300fa01d4a61802480fb022c010804f006202a406e82e1012e))) (q (q (ReplayFast.packedGroup 6 0x16ca018c0670b0d000e001866f0116000c026866e80070044001803101162e2a018c011009a2e2a001c03100060136029800f0a9202442cd804d002200dc004806a8063022c001c011000600ae3ac803e8007004401b803b00262a6c3748301072a000c22081d314b6075c14780110062296c5d4805f00564b045d58bb1169a02547b0408b8122152402985a48107486403c403380ba05c40178cca805301740194015a7fe13643374009802a0d541a28009039242ac3d54009802a00240c5801100e222e4047802880030264000406fa93a0002031c06300010166045800080ab307c000404580de0002012c29b000100562378045004a00040378009002a000407a829b10ad00960e98011039200a4041400f80be00f4000809f00be018402d805506c202fc2fc800f004a028404b80591952059c77a40a19db6059c6474097801e017c030809f06c2080c0e34093802e0c02012c001001e015402f8061013e0d8405f85f919a63b7499a800100b6017c04f806106c2015405f85f900b1003e000805500be018404f8361017e17e402d8093004a003c0bc8cb100b30a0c7b79097086e2fec02c400f804a017c02e800e804b018402f809f0232009422e8096813f01cc0e480758a96193403a4073800201cca514093812609e45858b4f02b22dd204ec149234102562968531169901ae0008055017d014615c91408037006c4c6402780a2009c0b3817f198d01466648f1f02f63c92013cccb02fa3c82012c025004e0144017c0550001009e0008055004a00bc0358001004e01c404c8095017e0a6c85d93290712166c2ce81751d2d025604a8005293902660368168812b52747f385d300f2520a035c001004e01ac0308001293a018405f85f9012a005c04c4051807a00940284099860201ec79281771991025e0c48b788127024c569409598563342049c15f02b22b02048c0730001014602e800b19c9013620e800900220e3c837844708f10096012806700120044028804d005e000414d81d30002325464181ff00de01cc016805f195e1bfc21b80231eda4a9490c8c6b19d2336c2ef8590804b01440268024808306f426c8ad2804b32545e68bcf009e000400b8301190633240ff93ff00e600b402f8041195e136414194170cde07b47ab8a25004a2864531940305c239d2028c02f009a014402f8017188100163078004810b0214002408f88160012046c84b0009022e0588004810f43ec0024083a38a0012040d39d000901f696c800480f34c540024077a566001203ad11d000901ce36f800480e31c0c002406f8db60012036c6c1000901ae35f800480cf13e400240618c0a001202fc60d0009016e304800480ab1b8c002405389ee0012028c005000232bc00786db0c2a18340349179046e005c82f939917aa30f40918c6a809f184c002404d809e00bc02680050002005c30686db0dc6014477e8ec1273204947014051800a005c3068615057231043aa8041024a37e2026c0050c2a0004371804f005e080400b8e9b1d6e0ae43aa804c809f080c0028001002e081474686e30db618349cc8eb7009b04946f8402f800a00bc3068da9002e03040fc8daf0402308a017c00503be00bc6e4817b184500be002804f00021b8c6118051009a00bc05c8da9040a08046d98daf086e198430793fa80a317e46d784251845013e00281df1b8a05dc611404d800a077c0bb817b1b8a42b46e4404b8036262a021c0cf0209010600280010dc6233a007c00500021b8c672400b82e205b45b84003800a051c0058479068a004430680032722003a01fc0050076062c00091cd0536051c00590c3002a1b6c42b403d802200da01dc005002213e401bc169000100c6002800100620c042f3866f00ba00445b886e3006705c4665402f80120044970927c80533a5c0d090c0804b19cc4ac8a328037001400b8a430036120c56982e9000205a4306810900664ffc15787710f161e1c30a8b80804733e47b7401d800a017460c86e31849006e00d807f0a6600845b1401b803a2de40028613006200145b186130c1e2b4c174830127fe008c3c387890f9a006c302864b0b5e001401084f10d8215ac5ae83b51b0e1bb49b580bf0d52228c1f38439250243ea00dcb71003607240b58e6e804700143078b80803b2b4c011801d16e22d8c01086e70135008e00e8b7116c6001401182d5004200145698a43170218245be85831511008600284f10e0604f40a5859a803b007431e8ad3036e0ba400392490ffe1b9c349878908561f9c5998c130c9a020a00ecad3036e15fc002800105aa2e0430a81c9060201749ff8c62800342c4180801d006e0014306801d27a2001401d80210c120c040128cb7000200bc77f8185086e3c0c09f8028807700841808025003a00440178eff1ac600140fa860527f500be1808025005e32da010c025004100de0fd80251ac500b630a8004803b0c04012802d0002095c00e402d804a07a46b1402982fa3c02012c017000a0094014861300b900a6012802924120d1c14e91a7265600b2014c005004a183c141941100523292016c005004a183c011866f005a32f2012c025241e00dc02e80230cde25840e481b318c10096011866f006e00949fe815b09fe017465f402d821a05ac5ac4025806e01740029415006e00449ff815f004619bc0ab8025282e) (ReplayFast.packedGroup 6 0x2c00b800f002600340358a631b9a13645098081176500660c88b5880270044000400f8002003c008c02d15ed003e00585a90006004400781af024e0034000806b1766282c03e8b58801f002c00b90a1001a1ab45318a1301522ca405b800e80231ab400b857f037a01fc850800d14c6284c0548b29001f15a4552400b8006002c0068bc08017003c5798279005e002c00880130f12492459d8bb1035e020a009c0051772003c047907300e62d52008c01115e5002e0028bb9001e2bcc047800b025a131c5d88b910a9a001c008c2e11541001e043814b0dce14bc003400f800a000404786af15e62ee400b8a61134e14f40168bc10c7a0b44550400b8002017c26c808e8007003c2bf80170016000c04980110002024c007857f002e002c001918109b201046318043005a00f4653400f8002005c00584bf00be003c036802d00260064049866f2732323434d801d194e09e4575401d8126005c15c894f0051006600b83010026005c337801080270004007800b097e004c00c8023014e0074012856d0b3900760008017001612fc036805f185a04a4124826326da30dc21c801d015500960028017001612fc04981110eaa028c02680ab282a4f0419f8c6502523072011c00f0032004c01180010126017c61b8c33004e015a011c19d002e1d5403182a08033008c000802d0572005c0288013001612fc02f80a7004200640128c3700531d540264025802e02ac4b0843d01de00760028017282e50542e893c08033000401680810505004e000800500da005c00584bf0202048c00c8013003a008e000802d05060204011401380020064005811f020200b400b84bf00be00940138013182a012415580388027002c00c8025000a00040168017282a00a4009941103ce31da014c08d17aa03aa013c005002e07a40fc803f282e50540568c2102e603aca08402580020014091810100da005c25f801d814e089401280bd015650549e0833f0a49006608080930023000401680190022005c00584bf00be0c340c78c7b03fe32340fc80b102e603ac0344019802e002c25f828300a20ae4186818f1fea0eac4374011802e1cd2007c00b001e005c180800b097e004408080190156131c9fe401980b2063a008c0170602002c25f8011098e4ff461b80591d420132008c0170602002c25f803b015630da007c0bf098e2e2a005c02f000200b4000805f00164e2c00c400b8002004464b800f19ba002c02f8ced0bbe2bca00cce8f00230004005801700be45e462081f92702328c6588c8503ba087c05789d4801f0004002800b002e017c0078c4103f2098c6588019005a332c050801319a6019432d866a801f0004005805f15e6325c00580170055002e000802d0015003601680008017000402f800b1996005c13180511d1d002e00b8001000a2f4402f8011282a505c055827919620a0c6208c9703da286417080bb059614ac9e080070aa601d49c64005809e000600b80050ce2002c0558171000201840078279001a0a0c9c580448003001433880010c35003e00b800b00ba02ac0b8802f00c2505c6f6802b192d00060178017001602ac0b8805d000200dc0078061070601ec04b806f0172007407789608017024c0028671005e01740148ccb0132002c13c8ca7050610dc0468cc9004e0464662809f00c242b2002c093002e00cc04c80c301320244002801700f605c402e8097013e01dc4b080b501de00bc61240338066016c019800f002e00440388053009501c601780170022024c005805d1995014e017808280970244025403380e2005c045803300220242019c005002e00cc0af8053012100ce0498017282a00ca029c05d02e2014ca088089026e02a44b0408b80d6194c052801a80e3025404e806b000a005c0558071010a019c04580c10c861f9204ec093002e0274061c0110065027600b8005013e024403d805d02e2025e0178cd2812b005ca0b8093013a0254002805d012e027c4718cc4813b005ca0b8091812600ca00ac0910139000e00180148083000c020400b8006002a037c00300dd01ee001807a8113000c044404b8006012a060c003031101960018064817f000c5b8407f800601fa02cc00300b102f60018368817702448d040b98006043a05bc003240502d600192268167000ca0140b1800637a2056c00319f502ae00193fe815302447b440a78122477a052c0911ecd028e001904c8143000c81a409f80060d8204cc00315a5025e0018b72812b000c5bd408f80062df2045c003166502160018a4280e3000c5bc406b80062e02033c003151101560d8811280a746fc3ad81528027004c008404d809a15ec6d0812b18c5013666594691ce1011632c8091245a00dc022802f0b5e392c650906d07ce1bb44a5403f801e0154150403d80062b4c13c8b808037000c00d403b800601c400b81930a9a006a018c00315a6131c56e402b83da289200fc00316e21abc03f801714b61cac9eb401384e65042008d30915ed003602e8084801301b40da801e8007005c001857f001a004401d8037001221d40e4400d80060034008857f0055003601e806700060c042c3800d000600449fe8559007d003601e830100060044033800d03164e0c01893fd099a0134743400d807a019c00183010b0e004401e80670026000c9fe84cd001a013671481bd03a6)) (q (ReplayFast.packedGroup 4 0x298a001c0070016005c00782790006002449f8c93136900266e680148007002c003800f002e02c40fc82790c7a006c2d486ad002e000c0048013157a20bc19f837913221fb47d780208027023400d801d1302015451d4009805e005c03f938d039239645f181ed013624fa001c00504f219c431e801b0d5a000c09584d9098e004c004801d811a260459c82e91386008409087888027006c2d4853b067e0a142e3843d05d2075c0108990801f006c2d48017144a25a441e80ef13aa02c40fc800f09b200c4575808d00420644562400f802e289441e89d503da25a4017801b157a2b14046938d03923962003c0050016005c001800f000e004c04c8a250d7607b441e89d501522b14032853b13ce20bc839811d0fda1dbc3e18c0f0569004e338802f04f2004c1418beb002a079c1738047006a01fa00ac017136a04bc4e040138b52005c0548015010a02cc51d833f10fe004a00ac0a904f216a40978013810200540338a7f04aa2a6a003c017025a04ac00984d9098e001c5268b8b006237342a680bb13f9004e3388017013200f4042812f00cd001e002867109b2001c5758009803e2a6a003c02f0b52005c2a6807900120a140038ac5144a196c41e89d4800f153400390a10026196c50b4013810227c2004c017087210f40a58008801f) (q (ReplayFast.packedGroup 2 0x17c000800b0006001400b8a5f15e200b45de8279025e2a7a001c0010006004400080030016001c00b80b103f20024000800f0b5207b4006802d1351003600d80ef0362044c0068b93002613645d9808d00320082009c02f0036282c72c8b59011a0722007c001001e37340168a12801f000400b8009805a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31082 : (runProg 6 (evenMask 217) (s31082,get4 s31082 0) p31082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h76 h82 h84 h90 h93 h94 h96 h104 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31082 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),Z5293,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1977,(R (R Z6721 u28 28) u68 68),Z1977,Z1977⟩,⟨Z2665,Z7239,Z2665,Z2665⟩⟩,⟨⟨Z289,Z4362,Z289,Z289⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5542 u93 93),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2188 u122 122),(R (R Z6800 u68 68) u82 82),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u116 Z2911 116),Z7471,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5660,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2291 u76 76),Z6892,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3301 126),(R Z7734 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5011 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1799,(R (R Z5787 u63 63) u127 127),Z1799,Z1799⟩,⟨Z2459,Z7042,Z2459,Z2459⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R Z5437 u96 96),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z6742 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7274,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4468 u63 63) u96 96) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2222,(R (R Z6824 u68 68) u104 104),Z2222,Z2222⟩,⟨(R u121 Z2957 121),(R (R Z7524 u28 28) u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4926,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1675 1),(R (R Z5706 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2342 u125 125),Z6914,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7778,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5041 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,(R (R Z5827 u63 63) u127 127),Z1831,Z1831⟩,⟨(R Z2504 u104 104),Z7073,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z5471,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6761 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2787 62),(R Z7356 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4518,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R Z5602 u96 96),Z1373,Z1373⟩,⟨Z2243,(R (R Z6845 u28 28) u68 68),Z2243,Z2243⟩,⟨(R u121 Z3047 121),(R Z7583 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,(R (R Z4966 u93 93) u96 96),Z621,Z621⟩,⟨Z1735,Z5729,Z1735,Z1735⟩,⟨(R u126 Z2377 126),Z6933,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3439⟩,⟨⟨Z788,(R (R (R Z5234 u63 63) u93 93) u127 127),Z788,Z788⟩,⟨(R u117 Z1900 117),(R (R Z5867 u63 63) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2566,Z7142,Z2566,Z2566⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4218,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,(R (R Z6783 u28 28) u68 68),Z2159,Z2159⟩,⟨(R Z2850 u63 63),(R Z7445 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1504 62),(R Z5626 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2259,(R Z6868 u68 68),Z2259,Z2259⟩,⟨Z3116,Z7614,Z3116,Z3116⟩⟩,⟨⟨Z675,(R Z4984 u96 96),Z675,Z675⟩,⟨Z1759,Z5759,Z1759,Z1759⟩,⟨(R Z2426 u63 63),Z6988,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3517⟩,⟨⟨(R u65 Z856 65),Z5256,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1948,Z6089,Z1948,Z1948⟩,⟨Z2633,Z7193,Z2633,Z2633⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5300,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R (R Z6726 u68 68) u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2697 116),(R Z7250 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z293,(R (R Z4368 u63 63) u127 127),Z293,Z293⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5550 u63 63) u93 93) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2198,(R Z6807 u68 68),Z2198,Z2198⟩,⟨(R Z2928 u104 104),(R (R Z7491 u28 28) u82 82),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4706 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5666,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2295,(R Z6896 u104 104),Z2295,Z2295⟩,⟨Z3319,(R Z7741 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),Z5015,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1814,Z5800,Z1814,Z1814⟩,⟨(R Z2475 u64 64),(R Z7048 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R (R Z5453 u63 63) u127 127),Z1100,Z1100⟩,⟨Z2042,(R Z6747 u68 68),Z2042,Z2042⟩,⟨(R u117 Z2755 117),Z7287,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4475,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R Z5588 u96 96),Z1355,Z1355⟩,⟨Z2226,(R Z6831 u68 68),Z2226,Z2226⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7535 u82 82),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z559 12),Z4932,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1695 65),Z5710,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2347 u125 125),Z6920,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z7791,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5055 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1844 u52 52),Z5838,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2509 57),(R (R Z7090 u82 82) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨Z88,Z4098,Z88,Z88⟩,⟨(R u7 Z1141 7),Z5476,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z6766 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7384,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4542,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,(R Z5609 u96 96),Z1385,Z1385⟩,⟨Z2247,(R (R Z6851 u68 68) u104 104),Z2247,Z2247⟩,⟨(R u121 Z3060 121),(R Z7590 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4970 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1744,Z5733,Z1744,Z1744⟩,⟨(R u126 Z2386 126),(R Z6941 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3451⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5238 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u117 Z1911 117),(R Z5959 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2582 u52 52),(R Z7153 u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4251 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,(R (R Z5510 u93 93) u96 96),Z1177,Z1177⟩,⟨Z2164,(R Z6787 u68 68),Z2164,Z2164⟩,⟨(R u117 Z2855 117),(R Z7449 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4618 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1516 62),(R Z5636 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2269,(R (R Z6877 u68 68) u104 104),Z2269,Z2269⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7656,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z679,(R (R (R Z4990 u63 63) u96 96) u127 127),Z679,Z679⟩,⟨Z1763,(R (R Z5767 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2431,Z7013,Z2431,Z2431⟩,Z3531⟩,⟨⟨Z917,Z5261,Z917,Z917⟩,⟨Z1956,Z6497,Z1956,Z1956⟩,⟨(R u116 Z2640 116),Z7199,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u53 53),Z5310,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),(R Z6733 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2704 116),Z7258,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z297,(R (R (R Z4418 u63 63) u93 93) u127 127),Z297,Z297⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2210,(R Z6811 u68 68),Z2210,Z2210⟩,⟨(R u57 Z2941 57),(R Z7508 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4729 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5673,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2316,Z6901,Z2316,Z2316⟩,⟨Z3328,(R (R Z7754 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5028 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R (R Z5810 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2486,Z7055,Z2486,Z2486⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3955,Z35,Z35⟩,⟨Z1106,Z5457,Z1106,Z1106⟩,⟨Z2049,(R Z6751 u68 68),Z2049,Z2049⟩,⟨(R (R u117 Z2766 117) u125 125),Z7298,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4486,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5592 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2235,(R Z6835 u68 68),Z2235,Z2235⟩,⟨Z3018,(R Z7542 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4952 u93 93),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1703 65),Z5715,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2356 62),Z6924,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,(R Z7808 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z770 12),Z5210,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u116 Z1858 116),(R (R Z5846 u63 63) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2541 121),Z7103,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z6772 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2809 126),(R Z7407 u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,Z4554,Z387,Z387⟩,⟨Z1392,(R Z5615 u96 96),Z1392,Z1392⟩,⟨(R u12 Z2251 12),(R (R Z6858 u68 68) u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7594 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4976 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1751,Z5741,Z1751,Z1751⟩,⟨(R u126 Z2393 126),(R Z6961 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3458⟩,⟨⟨(R u1 Z817 1),(R Z5244 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z6015 u68 68),Z1925,Z1925⟩,⟨(R u116 Z2587 116),(R Z7166 u104 104),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3738⟩⟩,⟨⟨⟨Z247,Z4322,Z247,Z247⟩,⟨(R u20 Z1193 20),(R (R Z5519 u93 93) u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2173,(R Z6792 u68 68),Z2173,Z2173⟩,⟨Z2878,Z7457,Z2878,Z2878⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4645 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1555,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1555,Z1555⟩,⟨Z2274,Z6884,Z2274,Z2274⟩,⟨(R u62 Z3191 62),Z7701,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z687,Z4995,Z687,Z687⟩,⟨Z1779,(R (R Z5773 u63 63) u127 127),Z1779,Z1779⟩,⟨Z2440,(R Z7022 u104 104),Z2440,Z2440⟩,Z3575⟩,⟨⟨Z954,(R (R Z5267 u63 63) u127 127),Z954,Z954⟩,⟨Z1968,(R Z6713 u68 68),Z1968,Z1968⟩,⟨(R u116 Z2645 116),(R (R Z7210 u82 82) u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2018 71),(R (R Z6738 u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7267 u104 104),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4434 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R Z5566 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,(R Z6815 u68 68),Z2217,Z2217⟩,⟨(R u57 Z2947 57),(R Z7516 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z545,Z4922,Z545,Z545⟩,⟨(R u1 Z1663 1),Z5691,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2332,(R Z6907 u28 28),Z2332,Z2332⟩,⟨Z3339,Z7769,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5035 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,Z5818,Z1823,Z1823⟩,⟨Z2499,Z7062,Z2499,Z2499⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4066 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5462,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2083,(R Z6756 u68 68),Z2083,Z2083⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7333 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4506,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,(R Z5598 u96 96),Z1368,Z1368⟩,⟨Z2239,(R (R Z6840 u28 28) u68 68),Z2239,Z2239⟩,⟨(R u57 Z3032 57),(R Z7561 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z605,Z4960,Z605,Z605⟩,⟨Z1723,(R (R Z5724 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u62 Z2364 62),Z6928,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,(R Z7824 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z775 12),(R Z5224 u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1894 u53 53),(R (R Z5856 u63 63) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2548 121),(R Z7130 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4206,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u71 Z1163 71),Z5492,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,(R Z6776 u68 68),Z2141,Z2141⟩,⟨(R u126 Z2816 126),Z7419,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4586 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5622 u96 96),Z1461,Z1461⟩,⟨(R u12 Z2255 12),(R Z6863 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u116 Z3105 116),Z7605,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z657,(R Z4980 u96 96),Z657,Z657⟩,⟨Z1755,(R (R Z5751 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2402,Z6976,Z2402,Z2402⟩,Z3508⟩,⟨⟨(R u65 Z849 65),Z5248,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z6043,Z1937,Z1937⟩,⟨Z2613,Z7185,Z2613,Z2613⟩,Z3757⟩⟩,⟨⟨⟨Z270,Z4334,Z270,Z270⟩,⟨(R u20 Z1200 20),(R Z5533 u93 93),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2183 u122 122),(R (R (R Z6796 u28 28) u68 68) u82 82),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7464,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z484,Z4654,Z484,Z484⟩,⟨Z1564,(R (R (R Z5652 u63 63) u96 96) u127 127),Z1564,Z1564⟩,⟨Z2282,Z6888,Z2282,Z2282⟩,⟨(R u126 Z3201 126),(R Z7713 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z696,Z5005,Z696,Z696⟩,⟨Z1791,(R (R Z5778 u63 63) u127 127),Z1791,Z1791⟩,⟨(R Z2451 u127 127),Z7035,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3591⟩,⟨⟨(R Z967 u84 84),(R (R Z5276 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1973 u104 104),(R (R Z6717 u68 68) u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u116 Z2649 116),(R Z7222 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z976 20),Z5295,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1981 7),(R Z6723 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2693 116),(R Z7243 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z290,(R (R Z4365 u63 63) u127 127),Z290,Z290⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5543 u93 93),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2189,(R (R (R Z6801 u68 68) u82 82) u104 104),Z2189,Z2189⟩,⟨Z2913,(R Z7479 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4691 u63 63) u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5662 u63 63) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2292 u76 76),Z6893,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3302 126),(R (R Z7736 u28 28) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z704 u94 94),Z5012,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1805,(R (R Z5788 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2461,(R Z7043 u28 28),Z2461,Z2461⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5438 u96 96),Z1082,Z1082⟩,⟨Z2032,(R (R Z6743 u68 68) u104 104),Z2032,Z2032⟩,⟨(R u117 Z2746 117),Z7275,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4470,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5584 u93 93),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2223,(R Z6825 u68 68),Z2223,Z2223⟩,⟨(R u121 Z2961 121),(R (R (R Z7526 u28 28) u82 82) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4929,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1689 65),(R (R Z5707 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2344 u125 125),Z6917,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z7779,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),Z5042,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,(R (R Z5831 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2505 u104 104),Z7075,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R Z6763 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2789 62),(R (R Z7357 u28 28) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4523,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,(R Z5606 u96 96),Z1375,Z1375⟩,⟨Z2244,(R (R Z6847 u28 28) u68 68),Z2244,Z2244⟩,⟨(R u121 Z3048 121),Z7584,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z629,(R Z4967 u93 93),Z629,Z629⟩,⟨Z1739,Z5730,Z1739,Z1739⟩,⟨(R u126 Z2380 126),(R Z6936 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3443⟩,⟨⟨Z799,(R Z5235 u96 96),Z799,Z799⟩,⟨Z1902,(R (R Z5868 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2570,Z7145,Z2570,Z2570⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4226,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,(R Z6784 u68 68),Z2160,Z2160⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7446 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4602,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1509 62),(R (R (R Z5631 u63 63) u96 96) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2260 12),(R (R Z6869 u68 68) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u116 Z3117 116),(R Z7623 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z676,(R Z4985 u96 96),Z676,Z676⟩,⟨Z1760,(R (R Z5760 u63 63) u127 127),Z1760,Z1760⟩,⟨(R Z2427 u63 63),(R Z6992 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3519⟩,⟨⟨(R Z859 u82 82),(R (R Z5257 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1949,Z6335,Z1949,Z1949⟩,⟨(R Z2634 u52 52),Z7194,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5301,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z6727 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2698 116),(R (R Z7252 u28 28) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z294,(R Z4376 u93 93),Z294,Z294⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5553 u93 93),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2204,(R (R Z6808 u28 28) u68 68),Z2204,Z2204⟩,⟨(R u57 Z2938 57),(R Z7494 u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z519,(R (R Z4707 u63 63) u127 127),Z519,Z519⟩,⟨Z1614,Z5669,Z1614,Z1614⟩,⟨Z2299,Z6897,Z2299,Z2299⟩,⟨Z3321,(R (R Z7743 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),Z5018,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1815,(R (R Z5801 u63 63) u127 127),Z1815,Z1815⟩,⟨(R Z2477 u64 64),Z7049,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,Z5454,Z1101,Z1101⟩,⟨Z2044,(R Z6748 u68 68),Z2044,Z2044⟩,⟨(R u117 Z2758 117),(R Z7293 u82 82),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4478,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z5589 u96 96),Z1358,Z1358⟩,⟨Z2228,(R Z6832 u68 68),Z2228,Z2228⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7536 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z561 12),Z4934,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1698 65),Z5711,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2348,Z6921,Z2348,Z2348⟩,⟨Z3384,(R Z7798 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5056 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1846,(R (R Z5842 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u57 Z2516 57),(R Z7097 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4100,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z5479,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z6767 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7398 u82 82),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4549 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,(R Z5610 u96 96),Z1388,Z1388⟩,⟨Z2248,(R Z6852 u68 68),Z2248,Z2248⟩,⟨(R Z3069 u127 127),(R Z7591 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z647,(R Z4971 u93 93),Z647,Z647⟩,⟨Z1746,Z5736,Z1746,Z1746⟩,⟨(R u126 Z2388 126),Z6942,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3452⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5240 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u117 Z1914 117),(R Z5971 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2584 u52 52),Z7154,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4252 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z5511 u93 93) u96 96),Z1182,Z1182⟩,⟨Z2166,(R (R Z6788 u68 68) u104 104),Z2166,Z2166⟩,⟨(R u117 Z2863 117),(R Z7450 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z436,(R (R Z4619 u63 63) u127 127),Z436,Z436⟩,⟨(R u62 Z1520 62),(R (R (R Z5637 u63 63) u96 96) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2270,(R Z6878 u68 68),Z2270,Z2270⟩,⟨(R u62 Z3181 62),(R Z7688 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z680,Z4991,Z680,Z680⟩,⟨Z1764,Z5768,Z1764,Z1764⟩,⟨Z2432,Z7016,Z2432,Z2432⟩,Z3534⟩,⟨⟨(R u20 Z922 20),Z5262,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1957,Z6519,Z1957,Z1957⟩,⟨(R u116 Z2642 116),(R Z7202 u82 82),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u53 53),(R (R Z5311 u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),(R (R Z6734 u68 68) u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2706 116),Z7261,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z298,(R (R (R Z4419 u63 63) u93 93) u127 127),Z298,Z298⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5560 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2212,(R Z6812 u68 68),Z2212,Z2212⟩,⟨(R u57 Z2942 57),(R (R Z7512 u28 28) u82 82),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4730 u63 63) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5678,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2318,(R Z6903 u82 82),Z2318,Z2318⟩,⟨Z3333,(R Z7755 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),Z5030,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R (R Z5815 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2487,Z7056,Z2487,Z2487⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4054,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,Z5458,Z1112,Z1112⟩,⟨Z2052,(R Z6753 u68 68),Z2052,Z2052⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7307 u82 82),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4488,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5595 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2236,(R Z6836 u68 68),Z2236,Z2236⟩,⟨(R u57 Z3020 57),(R (R Z7547 u82 82) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4953 u96 96),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1704 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2358 62),Z6925,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,(R Z7809 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z771 12),Z5215,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5851 u63 63) u127 127),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u121 Z2542 121),(R Z7123 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),Z5488,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6773 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z2812 126),Z7412,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4562,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1393,Z1393⟩,⟨(R u12 Z2252 12),(R Z6859 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7596 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z652,(R Z4977 u93 93),Z652,Z652⟩,⟨Z1752,(R (R Z5742 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u126 Z2394 126),Z6965,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨(R u1 Z823 1),(R Z5245 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z6029,Z1928,Z1928⟩,⟨(R u116 Z2589 116),Z7167,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3750⟩⟩,⟨⟨⟨Z267,Z4324,Z267,Z267⟩,⟨(R u20 Z1195 20),(R (R (R (R Z5520 u63 63) u93 93) u96 96) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2175,(R (R Z6793 u68 68) u82 82),Z2175,Z2175⟩,⟨Z2888,Z7458,Z2888,Z2888⟩⟩,⟨⟨Z473,(R (R Z4646 u63 63) u127 127),Z473,Z473⟩,⟨Z1556,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1556,Z1556⟩,⟨Z2276,Z6885,Z2276,Z2276⟩,⟨(R u62 Z3192 62),Z7705,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z689,Z5000,Z689,Z689⟩,⟨Z1787,Z5774,Z1787,Z1787⟩,⟨(R Z2448 u127 127),Z7023,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3577⟩,⟨⟨Z958,Z5270,Z958,Z958⟩,⟨Z1969,(R Z6714 u68 68),Z1969,Z1969⟩,⟨(R u116 Z2646 116),(R Z7211 u82 82),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),(R Z5431 u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R Z6739 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z7268,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4450 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1317 90),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2219,(R Z6817 u68 68),Z2219,Z2219⟩,⟨(R u57 Z2948 57),(R (R Z7517 u82 82) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4923 u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1666 1),(R (R Z5692 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2334,Z6909,Z2334,Z2334⟩,⟨Z3341,(R Z7771 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),Z5036,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,Z5821,Z1825,Z1825⟩,⟨(R Z2501 u104 104),(R Z7068 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4068 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),(R (R Z5463 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),(R Z6757 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2772,Z7335,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4510 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R Z5599 u96 96),Z1369,Z1369⟩,⟨Z2240,(R (R Z6841 u28 28) u68 68),Z2240,Z2240⟩,⟨(R u57 Z3033 57),(R Z7568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,Z4961,Z609,Z609⟩,⟨Z1724,Z5725,Z1724,Z1724⟩,⟨(R u62 Z2365 62),Z6929,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,Z7827,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z776 12),(R Z5225 u93 93),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1895 u53 53),Z5860,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7132 u28 28) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4207,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1165 71),(R (R Z5493 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R (R Z6779 u68 68) u82 82),Z2145,Z2145⟩,⟨(R u126 Z2818 126),(R Z7434 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4587 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,(R Z5623 u96 96),Z1469,Z1469⟩,⟨Z2256,(R (R Z6864 u68 68) u104 104),Z2256,Z2256⟩,⟨(R u116 Z3106 116),(R Z7607 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z663,(R Z4981 u96 96),Z663,Z663⟩,⟨Z1756,(R (R Z5752 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2403,Z6978,Z2403,Z2403⟩,Z3509⟩,⟨⟨(R u65 Z851 65),Z5249,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1942,Z6055,Z1942,Z1942⟩,⟨Z2625,Z7189,Z2625,Z2625⟩,Z3758⟩⟩,⟨⟨⟨Z285,Z4342,Z285,Z285⟩,⟨Z1202,(R Z5534 u93 93),Z1202,Z1202⟩,⟨(R Z2185 u122 122),(R (R Z6797 u68 68) u82 82),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7467,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4666,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1574,Z5653,Z1574,Z1574⟩,⟨Z2285,Z6889,Z2285,Z2285⟩,⟨(R u126 Z3202 126),Z7714,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z699 u94 94),Z5006,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1792,Z5780,Z1792,Z1792⟩,⟨(R Z2452 u127 127),Z7038,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3593⟩,⟨⟨(R Z968 u84 84),Z5282,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1974 u104 104),(R Z6718 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2655,Z7223,Z2655,Z2655⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z982 20),Z5296,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1984 7),(R Z6724 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2694 116),Z7244,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z291,(R (R Z4366 u63 63) u127 127),Z291,Z291⟩,⟨(R Z1231 u84 84),(R Z5548 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2194,(R (R Z6802 u68 68) u82 82),Z2194,Z2194⟩,⟨(R u116 Z2917 116),(R Z7480 u104 104),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4692 u63 63) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5663,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R Z2293 u76 76),Z6894,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3304 126),(R Z7737 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z705,Z5013,Z705,Z705⟩,⟨Z1808,(R (R Z5795 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2463,Z7044,Z2463,Z2463⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R (R (R Z5442 u63 63) u96 96) u127 127),Z1088,Z1088⟩,⟨Z2035,(R Z6744 u68 68),Z2035,Z2035⟩,⟨(R u117 Z2748 117),(R Z7283 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4471,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1341,Z1341⟩,⟨Z2224,(R (R Z6829 u28 28) u68 68),Z2224,Z2224⟩,⟨(R u121 Z2962 121),(R (R Z7527 u28 28) u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4930,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1692 65),Z5708,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2345 u125 125),(R Z6918 u82 82),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,(R Z7787 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5046 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,(R (R Z5836 u63 63) u127 127),Z1836,Z1836⟩,⟨(R Z2506 u104 104),Z7078,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z5474,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z6764 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2790 62),Z7367,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4530,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1376,Z1376⟩,⟨Z2245,(R Z6848 u68 68),Z2245,Z2245⟩,⟨(R u121 Z3058 121),(R Z7588 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z632,(R Z4968 u93 93),Z632,Z632⟩,⟨Z1740,(R (R Z5731 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u126 Z2382 126),Z6937,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3446⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5236 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u117 Z1903 117),(R (R Z5872 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2579,(R Z7147 u104 104),Z2579,Z2579⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4242,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,(R Z6785 u68 68),Z2161,Z2161⟩,⟨(R u117 Z2852 117),(R Z7447 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4610,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1510 62),(R Z5632 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2261 12),(R (R Z6874 u68 68) u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3120 u122 122),Z7627,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z677,(R Z4986 u96 96),Z677,Z677⟩,⟨Z1761,Z5761,Z1761,Z1761⟩,⟨Z2428,Z7003,Z2428,Z2428⟩,Z3521⟩,⟨⟨(R u20 Z868 20),Z5258,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1950,(R Z6411 u28 28),Z1950,Z1950⟩,⟨(R Z2635 u52 52),Z7195,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5302 u63 63) u127 127),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z6731 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2700 116),(R Z7253 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z295,(R Z4380 u93 93),Z295,Z295⟩,⟨Z1235,(R Z5556 u93 93),Z1235,Z1235⟩,⟨Z2207,(R Z6809 u68 68),Z2207,Z2207⟩,⟨(R u57 Z2939 57),(R (R Z7496 u82 82) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,(R (R Z4726 u63 63) u127 127),Z535,Z535⟩,⟨(R Z1627 u28 28),Z5670,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2308,Z6898,Z2308,Z2308⟩,⟨Z3326,(R (R Z7749 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5020 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1816,Z5802,Z1816,Z1816⟩,⟨(R Z2480 u64 64),Z7050,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3939,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1102,Z5455,Z1102,Z1102⟩,⟨Z2047,(R Z6749 u68 68),Z2047,Z2047⟩,⟨(R u117 Z2761 117),Z7294,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4480,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,(R Z5590 u96 96),Z1361,Z1361⟩,⟨Z2230,(R Z6833 u68 68),Z2230,Z2230⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7539 u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),Z4935,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1700 65),Z5712,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2351 62),(R Z6922 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z7799,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),(R Z5208 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1847 116),Z5844,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2535 121),Z7100,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4102,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R Z6768 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7400 u82 82),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4551 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R Z5612 u96 96),Z1389,Z1389⟩,⟨(R u12 Z2249 12),(R Z6853 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3071,(R (R Z7592 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z649 u93 93),(R Z4972 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1749,(R (R Z5737 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u126 Z2390 126),(R Z6952 u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3454⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5241 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1919,(R (R Z6009 u68 68) u104 104),Z1919,Z1919⟩,⟨Z2585,(R Z7158 u104 104),Z2585,Z2585⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1187 20),(R (R Z5512 u93 93) u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2169,(R Z6789 u68 68),Z2169,Z2169⟩,⟨(R u117 Z2864 117),(R Z7452 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z440,(R (R Z4620 u63 63) u127 127),Z440,Z440⟩,⟨Z1553,(R Z5638 u96 96),Z1553,Z1553⟩,⟨Z2271,(R Z6880 u68 68),Z2271,Z2271⟩,⟨(R u62 Z3182 62),(R Z7690 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z683,Z4992,Z683,Z683⟩,⟨Z1765,Z5769,Z1765,Z1765⟩,⟨Z2434,Z7018,Z2434,Z2434⟩,Z3572⟩,⟨⟨(R u20 Z926 20),Z5265,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1959,(R Z6533 u28 28),Z1959,Z1959⟩,⟨(R u116 Z2643 116),(R Z7203 u82 82),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R (R Z5312 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),(R Z6735 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2709 116),Z7262,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4422 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5564 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2213,(R (R Z6813 u68 68) u104 104),Z2213,Z2213⟩,⟨(R u57 Z2943 57),(R Z7513 u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4731 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5679 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2320,Z6905,Z2320,Z2320⟩,⟨Z3335,(R (R Z7759 u28 28) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),Z5033,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R (R Z5816 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2490,(R Z7058 u28 28),Z2490,Z2490⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4062,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,Z5459,Z1118,Z1118⟩,⟨Z2053,(R (R Z6754 u28 28) u68 68),Z2053,Z2053⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7309 u82 82),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4490,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5596 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2237,(R Z6838 u68 68),Z2237,Z2237⟩,⟨(R u57 Z3021 57),(R Z7548 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4955,Z599,Z599⟩,⟨Z1706,Z5718,Z1706,Z1706⟩,⟨(R u62 Z2360 62),Z6926,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,Z7819,Z3424,Z3424⟩⟩,⟨⟨Z772,(R (R Z5221 u63 63) u127 127),Z772,Z772⟩,⟨Z1871,(R (R Z5852 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7124,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4120 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),Z5489,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,(R (R Z6774 u68 68) u104 104),Z2131,Z2131⟩,⟨(R u126 Z2813 126),(R Z7413 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4566,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),(R Z5618 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2253,(R Z6860 u68 68),Z2253,Z2253⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7601,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z653,(R (R (R Z4978 u63 63) u93 93) u127 127),Z653,Z653⟩,⟨Z1753,(R (R Z5746 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2396,Z6968,Z2396,Z2396⟩,Z3503⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,Z6031,Z1931,Z1931⟩,⟨(R u116 Z2598 116),(R Z7174 u82 82),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3754⟩⟩,⟨⟨⟨Z268,Z4326,Z268,Z268⟩,⟨Z1197,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1197,Z1197⟩,⟨Z2177,(R (R Z6794 u68 68) u82 82),Z2177,Z2177⟩,⟨(R (R Z2899 u52 52) u64 64),Z7461,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4647 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1558,(R Z5650 u96 96),Z1558,Z1558⟩,⟨Z2279,Z6886,Z2279,Z2279⟩,⟨(R u62 Z3193 62),(R Z7707 u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z691,(R (R Z5001 u63 63) u127 127),Z691,Z691⟩,⟨Z1788,Z5776,Z1788,Z1788⟩,⟨Z2449,Z7024,Z2449,Z2449⟩,Z3579⟩,⟨⟨(R Z964 u84 84),Z5274,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1971 u104 104),(R Z6715 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u116 Z2647 116),Z7216,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z5432 u96 96),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z6740 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7271,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4466 u63 63) u96 96) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5574 u93 93),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2220,(R Z6818 u68 68),Z2220,Z2220⟩,⟨(R u121 Z2955 121),(R Z7518 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4924 u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1672 1),(R (R Z5697 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2336,Z6911,Z2336,Z2336⟩,⟨Z3372,Z7772,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),Z5037,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1827,(R (R Z5822 u63 63) u127 127),Z1827,Z1827⟩,⟨(R Z2502 u104 104),Z7069,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4072 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5464,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z6759 u68 68) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2783 62),(R Z7338 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4511 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,(R Z5600 u96 96),Z1370,Z1370⟩,⟨Z2241,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2241,Z2241⟩,⟨(R u57 Z3034 57),(R Z7578 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z615,Z4964,Z615,Z615⟩,⟨Z1726,Z5726,Z1726,Z1726⟩,⟨(R u62 Z2367 62),Z6931,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,(R Z7843 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z777 12),(R Z5229 u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1897 u53 53),(R (R Z5861 u63 63) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7133 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4208,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1167 71),Z5496,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z6780 u68 68),Z2151,Z2151⟩,⟨Z2825,Z7440,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4588 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1470,(R (R (R Z5624 u63 63) u96 96) u127 127),Z1470,Z1470⟩,⟨(R u12 Z2257 12),(R Z6865 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u116 Z3114 116),Z7608,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z667,(R Z4982 u96 96),Z667,Z667⟩,⟨Z1757,Z5754,Z1757,Z1757⟩,⟨Z2405,Z6979,Z2405,Z2405⟩,Z3512⟩,⟨⟨(R u65 Z853 65),Z5251,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1943,Z6077,Z1943,Z1943⟩,⟨Z2630,Z7191,Z2630,Z2630⟩,Z3759⟩⟩,⟨⟨⟨Z287,Z4350,Z287,Z287⟩,⟨Z1212,(R Z5537 u93 93),Z1212,Z1212⟩,⟨(R Z2186 u122 122),(R (R Z6798 u68 68) u82 82),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2908,(R Z7469 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4670 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1579 u63 63),Z5656,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2289,Z6890,Z2289,Z2289⟩,⟨(R u126 Z3207 126),(R Z7723 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z701 u94 94),Z5009,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1793,(R (R Z5782 u63 63) u127 127),Z1793,Z1793⟩,⟨(R Z2453 u127 127),(R Z7039 u82 82),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3594⟩,⟨⟨Z969,(R (R Z5284 u63 63) u127 127),Z969,Z969⟩,⟨Z1975,(R Z6719 u68 68),Z1975,Z1975⟩,⟨Z2658,Z7227,Z2658,Z2658⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5297 u63 63) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z6725 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2695 116),(R Z7248 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z292,(R (R Z4367 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1232 u96 96),(R Z5549 u93 93),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2196,(R (R Z6803 u68 68) u82 82),Z2196,Z2196⟩,⟨(R u116 Z2922 116),Z7483,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u12 Z500 12),Z4702,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5665,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2294 u76 76),Z6895,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7738 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u7 Z707 7),Z5014,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1813,Z5796,Z1813,Z1813⟩,⟨Z2472,Z7046,Z2472,Z2472⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z5452,Z1098,Z1098⟩,⟨Z2041,(R Z6745 u68 68),Z2041,Z2041⟩,⟨(R u117 Z2749 117),(R Z7284 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4474,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1353,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1353,Z1353⟩,⟨Z2225,(R Z6830 u68 68),Z2225,Z2225⟩,⟨(R u121 Z2963 121),(R (R Z7530 u28 28) u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4931,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1694 65),Z5709,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2346 u125 125),Z6919,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,(R Z7788 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5050 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1842 u52 52),(R (R Z5837 u63 63) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2507,(R Z7088 u82 82),Z2507,Z2507⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4086,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u7 Z1139 7),Z5475,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R (R Z6765 u68 68) u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2792 62),(R Z7378 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4534,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,(R Z5608 u96 96),Z1377,Z1377⟩,⟨(R u12 Z2246 12),(R Z6849 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3059 121),(R Z7589 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z638,(R Z4969 u93 93),Z638,Z638⟩,⟨Z1741,Z5732,Z1741,Z1741⟩,⟨(R u126 Z2384 126),Z6940,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3449⟩,⟨⟨(R Z806 u76 76),(R Z5237 u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u117 Z1905 117),(R Z5957 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2581 u52 52),Z7148,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4249 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5509 u93 93) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,(R Z6786 u68 68),Z2162,Z2162⟩,⟨(R u117 Z2854 117),(R (R Z7448 u28 28) u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4614,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1515 62),(R Z5633 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2262 12),(R (R Z6875 u68 68) u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7639,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z678,(R Z4989 u96 96),Z678,Z678⟩,⟨Z1762,Z5762,Z1762,Z1762⟩,⟨Z2429,Z7005,Z2429,Z2429⟩,Z3528⟩,⟨⟨(R u20 Z877 20),Z5260,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1955,(R Z6495 u28 28),Z1955,Z1955⟩,⟨(R Z2637 u52 52),Z7198,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5306 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z6732 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2703 116),(R Z7254 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z296,(R (R (R Z4417 u63 63) u93 93) u127 127),Z296,Z296⟩,⟨(R u57 Z1248 57),(R Z5557 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R Z6810 u68 68),Z2209,Z2209⟩,⟨(R u57 Z2940 57),(R Z7497 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z538,(R (R Z4727 u63 63) u127 127),Z538,Z538⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5671 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,⟨Z3327,(R Z7750 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),Z5026,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1817,(R (R Z5806 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2481,(R Z7054 u82 82),Z2481,Z2481⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3947,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z5456,Z1105,Z1105⟩,⟨Z2048,(R (R Z6750 u68 68) u82 82),Z2048,Z2048⟩,⟨(R u117 Z2764 117),(R Z7297 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4484,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1362 u28 28),(R Z5591 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2232,(R (R Z6834 u68 68) u104 104),Z2232,Z2232⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7541 u82 82) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4936 u63 63) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1701 65),Z5714,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2354 62),Z6923,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7800,Z3386,Z3386⟩⟩,⟨⟨Z758,(R Z5209 u96 96),Z758,Z758⟩,⟨(R u116 Z1852 116),Z5845,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7102 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4110,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5482,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R Z6771 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7404 u82 82),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4552 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,(R Z5614 u96 96),Z1391,Z1391⟩,⟨Z2250,(R Z6856 u68 68),Z2250,Z2250⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7593 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4973 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1750,Z5740,Z1750,Z1750⟩,⟨(R u126 Z2391 126),(R Z6955 u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3456⟩,⟨⟨(R u1 Z814 1),(R Z5242 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R (R Z6011 u68 68) u104 104),Z1924,Z1924⟩,⟨(R Z2586 u52 52),(R Z7163 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4318 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1191,(R (R Z5515 u93 93) u96 96),Z1191,Z1191⟩,⟨Z2171,(R Z6790 u68 68),Z2171,Z2171⟩,⟨(R Z2876 u127 127),(R Z7456 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u12 Z453 12),Z4628,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1554,(R Z5640 u96 96),Z1554,Z1554⟩,⟨Z2273,(R Z6882 u68 68),Z2273,Z2273⟩,⟨(R u62 Z3183 62),(R Z7693 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z685,Z4993,Z685,Z685⟩,⟨Z1773,Z5772,Z1773,Z1773⟩,⟨Z2438,Z7019,Z2438,Z2438⟩,Z3574⟩,⟨⟨Z943,Z5266,Z943,Z943⟩,⟨Z1960,(R Z6535 u28 28),Z1960,Z1960⟩,⟨(R u116 Z2644 116),(R Z7204 u82 82),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R (R Z5418 u93 93) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2016 71),(R Z6737 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2713 116),Z7265,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4423 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,(R Z6814 u68 68),Z2216,Z2216⟩,⟨(R u57 Z2945 57),(R Z7515 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4732 u63 63) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1659,(R (R Z5686 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2323,Z6906,Z2323,Z2323⟩,⟨Z3337,(R Z7765 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),Z5034,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z5817,Z1822,Z1822⟩,⟨Z2493,Z7059,Z2493,Z2493⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5461,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2054,(R Z6755 u68 68),Z2054,Z2054⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7322 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4494,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5597 u63 63) u96 96) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2238,(R (R Z6839 u28 28) u68 68),Z2238,Z2238⟩,⟨(R u57 Z3022 57),(R (R Z7557 u82 82) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z602,Z4958,Z602,Z602⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨(R u62 Z2362 62),(R Z6927 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z7823 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z774,(R (R Z5222 u93 93) u96 96),Z774,Z774⟩,⟨Z1893,Z5854,Z1893,Z1893⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4194,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z5491,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6775 u68 68),Z2136,Z2136⟩,⟨(R u126 Z2815 126),Z7416,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4582,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5619 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2254,(R Z6862 u68 68),Z2254,Z2254⟩,⟨(R u116 Z3102 116),Z7602,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z654,(R Z4979 u96 96),Z654,Z654⟩,⟨Z1754,Z5750,Z1754,Z1754⟩,⟨Z2401,Z6971,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u1 Z827 1),Z5247,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1936,Z6041,Z1936,Z1936⟩,⟨(R (R Z2611 u82 82) u122 122),Z7179,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3756⟩⟩,⟨⟨⟨Z269,Z4330,Z269,Z269⟩,⟨(R u20 Z1199 20),(R Z5532 u93 93),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2180,(R (R Z6795 u68 68) u82 82),Z2180,Z2180⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7463 u104 104),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4648 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1559,(R (R (R Z5651 u63 63) u96 96) u127 127),Z1559,Z1559⟩,⟨Z2280,(R Z6887 u82 82),Z2280,Z2280⟩,⟨(R (R u62 Z3194 62) u64 64),Z7708,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z693,Z5002,Z693,Z693⟩,⟨Z1790,Z5777,Z1790,Z1790⟩,⟨(R Z2450 u127 127),Z7026,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3589⟩,⟨⟨(R Z966 u84 84),Z5275,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1972 u104 104),(R Z6716 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u116 Z2648 116),(R Z7217 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R Z5433 u96 96),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z6741 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7273 u104 104),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4467 u63 63) u96 96) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2221,(R Z6822 u68 68),Z2221,Z2221⟩,⟨(R u121 Z2956 121),(R (R Z7522 u28 28) u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4925,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1674 1),(R (R Z5701 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2339,Z6913,Z2339,Z2339⟩,⟨Z3373,(R Z7777 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),Z5040,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,Z5823,Z1829,Z1829⟩,⟨Z2503,(R Z7072 u28 28),Z2503,Z2503⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5466,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u57 Z2091 57),(R Z6760 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z2786 62),Z7339,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4514,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z5601 u96 96),Z1372,Z1372⟩,⟨Z2242,(R (R Z6844 u28 28) u68 68),Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z7581,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,(R (R Z4965 u63 63) u127 127),Z620,Z620⟩,⟨Z1729,Z5727,Z1729,Z1729⟩,⟨(R u62 Z2368 62),(R Z6932 u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3437⟩,⟨⟨Z778,(R Z5233 u93 93),Z778,Z778⟩,⟨Z1899,(R (R Z5862 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2560,Z7141,Z2560,Z2560⟩,Z3710⟩⟩,⟨⟨⟨Z194,Z4210,Z194,Z194⟩,⟨(R u71 Z1169 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,(R Z6782 u68 68),Z2157,Z2157⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z7444 u28 28),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4590,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1472,(R Z5625 u96 96),Z1472,Z1472⟩,⟨(R u12 Z2258 12),(R Z6866 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u116 Z3115 116),(R Z7613 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z673,(R Z4983 u96 96),Z673,Z673⟩,⟨Z1758,Z5755,Z1758,Z1758⟩,⟨Z2423,Z6986,Z2423,Z2423⟩,Z3515⟩,⟨⟨(R u65 Z854 65),Z5252,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1945,Z6079,Z1945,Z1945⟩,⟨Z2632,(R Z7192 u28 28),Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨Z288,Z4358,Z288,Z288⟩,⟨Z1224,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1224,Z1224⟩,⟨(R Z2187 u122 122),(R (R Z6799 u68 68) u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u116 Z2909 116),Z7470,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4671 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5657,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2290 u76 76),(R Z6891 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7733 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z702 u94 94),Z5010,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1794,Z5786,Z1794,Z1794⟩,⟨Z2454,Z7040,Z2454,Z2454⟩,Z3596⟩,⟨⟨(R u20 Z971 20),(R (R Z5291 u63 63) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1976 u104 104),(R Z6720 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2659,(R Z7238 u28 28),Z2659,Z2659⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31082 ok31082)
