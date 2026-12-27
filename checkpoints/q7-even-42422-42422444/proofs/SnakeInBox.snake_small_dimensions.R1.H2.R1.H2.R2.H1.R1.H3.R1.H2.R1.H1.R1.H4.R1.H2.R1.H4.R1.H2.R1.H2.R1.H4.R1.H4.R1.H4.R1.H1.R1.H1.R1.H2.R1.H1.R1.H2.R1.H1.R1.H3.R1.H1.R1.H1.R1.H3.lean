import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7516897291) (lf 90117) (lf 90117)) (node (lf 11068532865974057410572) (lf 8265006130714777223212) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1008921229322158224) (lf 6124994647185017716744) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2105593)) (node (node (lf 1269899) (lf 954875276826345496) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 981884780365398070) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 909804095509102604) (lf 6510321693) (lf 6510321693)) (lf 3162407)) (node (node (lf 115459056910483) (lf 8412634117704157593628) (lf 115459056910483) (lf 115459056910483)) (node (lf 125908377247941) (lf 1008916274136924232) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 936859778536783892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490145)) (node (node (lf 12819095703) (lf 119860189937736) (lf 12819095703) (lf 12819095703)) (node (lf 59928820162629) (lf 1026943867054456918) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 999906875724562464) (lf 7315742797) (lf 7315742797)) (lf 9060614168))) (node (node (node (lf 1204359) (lf 774704900767711256) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 918828889097732140) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879316) (lf 936823494652723208) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17248821441)) (node (node (lf 7527046280383705464964) (lf 1117012562409111576) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35738356260913) (lf 1116992771199991862) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332690034775) (lf 7305793435686459179020) (lf 53332690034775) (lf 53332690034775)) (lf 3309885)) (node (node (lf 100066162565254) (lf 981870488190664732) (lf 100066162565254) (lf 100066162565254)) (node (lf 927851487757353094) (lf 8265096220299510841420) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13208400238713586335814) (lf 1044917583901622294) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3408241)) (node (node (lf 87046201075363972919787536) (lf 14227783764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 130305886822541) (lf 9150593986731289870426) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 7305793449980110340134) (lf 131407076245678) (lf 131407076245678)) (lf 14228185172))) (node (node (node (lf 4630683653) (lf 14630469656) (lf 4630683653) (lf 4630683653)) (node (lf 11216124835161333678096) (lf 8412697176895033917484) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711950549) (lf 8560181037701221892104) (lf 16711950549) (lf 16711950549)) (lf 3260681)) (node (node (lf 1433735) (lf 119857237147676) (lf 1433735) (lf 1433735)) (node (lf 97322144410151951708749891) (lf 954868681233039424) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1008928926708908190) (lf 882787994900283412) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293511)) (node (node (lf 14698143899) (lf 119858310889516) (lf 14698143899) (lf 14698143899)) (node (lf 12101532526851584983048) (lf 1008918474234003532) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8781695141208057757862) (lf 7305793441184017317910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3187075)) (node (node (lf 1417349) (lf 125358956118106) (lf 1417349) (lf 1417349)) (node (lf 14966989007) (lf 1117018059967430756) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7674737344151785357360) (lf 811059) (lf 811059)) (lf 917515))) (node (node (node (lf 1122313) (lf 100062672109592) (lf 1122313) (lf 1122313)) (node (lf 12282290327) (lf 7822284278442500816950) (lf 12282290327) (lf 12282290327)) (node (lf 12765570287405265141786) (lf 936825693675880460) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277079)) (node (node (lf 9731940489) (lf 9150359765465805717532) (lf 9731940489) (lf 9731940489)) (node (lf 55530505183301) (lf 1008911877164236864) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821457) (lf 936839987327189012) (lf 17248821457) (lf 17248821457)) (lf 3539285)) (node (node (lf 120956816408716) (lf 12214730806) (lf 120956816408716) (lf 120956816408716)) (node (lf 1663051) (lf 981901274113589332) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 7305658335394219212826) (lf 128108608659657) (lf 128108608659657)) (lf 9059893259)) (node (node (lf 8486322024707295297670) (lf 136354877866086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843385361) (lf 7453115184498247565320) (lf 62127843385361) (lf 62127843385361)) (node (lf 974935) (lf 8191291225207982391364) (lf 974935) (lf 974935)) (lf 105560632983563)))) (node (node (node (node (lf 155659) (lf 1026940568519524363) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 864785693971841068) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 7305586267904576503816) (lf 6107603027) (lf 6107603027)) (lf 761917)) (node (node (lf 42334217805837) (lf 1117004865827602456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564735) (lf 8265123229802647207990) (lf 1564735) (lf 1564735)) (node (lf 105180088500219139439820828) (lf 7305658327697637818380) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3162411)) (node (node (lf 10182728842672787832836) (lf 8043735265026314502172) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7822338331541218279556) (lf 1117002666804428872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418583777348) (lf 1044957166320730132) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3424613)) (node (node (lf 53328528793629) (lf 13422641224) (lf 53328528793629) (lf 53328528793629)) (node (lf 100344827939107644646129676) (lf 1117015860944044118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 999910174259494944) (lf 7584194605) (lf 7584194605)) (lf 1035913685262712860))) (node (node (node (lf 1335435) (lf 954848888546885656) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 8043735273822407524396) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 7231916385199915925512) (lf 14295916741) (lf 14295916741)) (lf 3252619)) (node (node (lf 647199) (lf 1117015860944044056) (lf 647199) (lf 647199)) (node (lf 1441187619047702560) (lf 900825485704495168) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690001951) (lf 7674755338759085572108) (lf 53332690001951) (lf 53332690001951)) (lf 3375425)) (node (node (lf 18143619768329) (lf 1008892085954936860) (lf 18143619768329) (lf 18143619768329)) (node (lf 1035941177349128326) (lf 981896874993303628) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 7305658333195195957270) (lf 131407277777063) (lf 131407277777063)) (lf 3539313)) (node (node (lf 6644097059) (lf 126458065109076) (lf 6644097059) (lf 6644097059)) (node (lf 8707854109071898132620) (lf 119854284488794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792527921232) (lf 8560181054193896308774) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 15033491552))) (node (node (node (lf 1155205) (lf 868376) (lf 1155205) (lf 1155205)) (node (lf 105564995960976) (lf 8412724198492798189612) (lf 105564995960976) (lf 105564995960976)) (node (lf 15034122440) (lf 1071978766232436744) (lf 15034122440) (lf 15034122440)) (lf 3195149)) (node (node (lf 1695919) (lf 10469851164) (lf 1695919) (lf 1695919)) (node (lf 15235326147) (lf 1008911876090413120) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051153) (lf 1044917583901540372) (lf 53332690051153) (lf 53332690051153)) (lf 3162443)) (node (node (lf 18143888236565) (lf 11543593004) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512069) (lf 9150611993433217990732) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 8560172038198548529174) (lf 1908841) (lf 1908841)) (lf 3416479)) (node (node (lf 56628540137507) (lf 136354072559706) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714443) (lf 74774642589704) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 7305793463174249873470) (lf 2023635) (lf 2023635)) (lf 16643981323))) (node (node (node (lf 9740205138888510980100) (lf 981890277923356696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135801968320663) (lf 864791191529979958) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 675616912067182604) (lf 122610245001371) (lf 122610245001371)) (lf 3522841)) (node (node (lf 14026940553) (lf 864776896133988380) (lf 14026940553) (lf 14026940553)) (node (lf 112713432342723) (lf 1035933474525855808) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 1044931877552914452) (lf 7181475939) (lf 7181475939)) (lf 3490135)) (node (node (lf 2214846487) (lf 116561118134336) (lf 2214846487) (lf 2214846487)) (node (lf 120410416455883) (lf 1008922872280514644) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108541542600) (lf 7674737332057157451802) (lf 128108541542600) (lf 128108541542600)) (lf 85770966892568)) (node (node (lf 10994466657705893576714) (lf 7527091331768779194412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 101553901350691461298454544) (lf 74768938336264) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 1071967775276744774) (lf 7986667575) (lf 7986667575)) (lf 1008918473160097803)))) (node (node (node (node (lf 548883) (lf 123152416636939) (lf 548883) (lf 548883)) (node (lf 15906218125) (lf 8043681230626878980140) (lf 15906218125) (lf 15906218125)) (node (lf 14698586323) (lf 1071939183813246984) (lf 14698586323) (lf 14698586323)) (lf 1941725)) (node (node (lf 95118293082253) (lf 125351037157400) (lf 95118293082253) (lf 95118293082253)) (node (lf 11732417495893667069982) (lf 9150566945342316298294) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853149) (lf 7231916387398939181068) (lf 14832853149) (lf 14832853149)) (lf 3522861)) (node (node (lf 30238650343447) (lf 981870486714236956) (lf 30238650343447) (lf 30238650343447)) (node (lf 47834058006599) (lf 8486529204579442917448) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 7305604289999667413014) (lf 15906709733) (lf 15906709733)) (lf 3457383)) (node (node (lf 53328528777241) (lf 13690912844) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713566560397) (lf 1117019159478976598) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 130855843004448) (lf 15906676941) (lf 15906676941)) (lf 11543085063))) (node (node (node (lf 1597603) (lf 1116978477548142616) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 8560145008904202862600) (lf 47834326425623) (lf 47834326425623)) (lf 3449251)) (node (node (lf 1187975) (lf 136347495825432) (lf 1187975) (lf 1187975)) (node (lf 12953575601) (lf 8412634137495366893632) (lf 12953575601) (lf 12953575601)) (node (lf 6376054863) (lf 8560226075896518934540) (lf 6376054863) (lf 6376054863)) (lf 3506497)) (node (node (lf 1261025489527668744) (lf 1116978477548781596) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 40136939708425) (lf 1117004865827684428) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 7231916392896497319958) (lf 131407143526567) (lf 131407143526567)) (lf 3252619)) (node (node (lf 1400995) (lf 14630469718) (lf 1400995) (lf 1400995)) (node (lf 5436465227) (lf 9150612004428334268512) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 8560226092389193351210) (lf 974965) (lf 974965)) (lf 15301959780))) (node (node (node (lf 73735) (lf 918828887084204056) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 1026915280154820652) (lf 1499191) (lf 1499191)) (node (lf 136354475966664) (lf 76967961591820) (lf 136354475966664) (lf 136354475966664)) (lf 3244303)) (node (node (lf 2214731789) (lf 7084324429206577840156) (lf 2214731789) (lf 2214731789)) (node (lf 14161633475) (lf 1116998268757917760) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348640) (lf 91262015504404) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178833)) (node (node (lf 33537319477261) (lf 109963377180726) (lf 33537319477261) (lf 33537319477261)) (node (lf 13490512009) (lf 1117004865827897420) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642343) (lf 7674755344256643710998) (lf 66528037642343) (lf 66528037642343)) (lf 3539325)) (node (node (lf 10847144912193109417990) (lf 15033303136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712209) (lf 882787998188994582) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 7674737351848366751806) (lf 958565) (lf 958565)) (lf 94565516541963))) (node (node (node (lf 900799099506311300) (lf 105560632983576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2040001) (lf 8412634131997808754742) (lf 2040001) (lf 2040001)) (node (lf 990912328639266970) (lf 7453160222693544607756) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391773)) (node (node (lf 1543675923) (lf 864776897476165660) (lf 1543675923) (lf 1543675923)) (node (lf 125907840311491) (lf 1116998268758130752) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181459491) (lf 999903577189629972) (lf 7181459491) (lf 7181459491)) (lf 3473755)) (node (node (lf 4228112411) (lf 125357211287616) (lf 4228112411) (lf 4228112411)) (node (lf 927853687049044106) (lf 1117009263874359380) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630362445917470794) (lf 891809487940616224) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 112159246352408)) (node (node (lf 783720904639398026) (lf 819749697295401004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085556937) (lf 882780298318872584) (lf 123709085556937) (lf 123709085556937)) (node (lf 136356019617974) (lf 1071978770661621834) (lf 136356019617974) (lf 136356019617974)) (lf 1035944471588290644)))) (node (node (node (node (lf 1138821) (lf 125351842578443) (lf 1138821) (lf 1138821)) (node (lf 3288719399) (lf 918828887755554860) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 792708304429383688) (lf 14698569875) (lf 14698569875)) (lf 210014640521278)) (node (node (lf 112711552835717) (lf 1008926169741606936) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292335) (lf 8486529194683838267446) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 7305766414088694906892) (lf 14832804045) (lf 14832804045)) (lf 3277107)) (node (node (lf 84023517438318590189256710) (lf 1116978477548617756) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217821735768226848774) (lf 9150620998433449492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 882787994900365334) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 53330676293657) (lf 126457528238156) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912724033677) (lf 8412724223781565628506) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040902862) (lf 7010555472807673069606) (lf 16040902862) (lf 16040902862)) (lf 12886007872))) (node (node (node (lf 1409359877) (lf 13422362648) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 94565114232876) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672326) (lf 8191237149027105013768) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3383707)) (node (node (lf 1302667) (lf 109961632350236) (lf 1302667) (lf 1302667)) (node (lf 1597507) (lf 954868679890862144) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 82465519747092) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 10671595675) (lf 109962706092076) (lf 10671595675) (lf 10671595675)) (node (lf 57729796874309) (lf 981896876469731404) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 1071953478404145174) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 15235113123) (lf 868438) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 1035953266137808996) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 8560145030894435418160) (lf 974947) (lf 974947)) (lf 1106026))) (node (node (node (lf 1122439) (lf 1026915279751708696) (lf 1122439) (lf 1122439)) (node (lf 11437512784544503578646) (lf 1035922479812231212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287955625001034) (lf 855760899175251980) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195157)) (node (node (lf 5435957257) (lf 8264916049926136627228) (lf 5435957257) (lf 5435957257)) (node (lf 55530236715075) (lf 981890279399964736) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101321437) (lf 114354578259988) (lf 15101321437) (lf 15101321437)) (lf 3391829)) (node (node (lf 85837127663780156267462668) (lf 119858981978166) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15638077641) (lf 116555346788436) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 1071978767171960854) (lf 62129454227529) (lf 62129454227529)) (lf 3441023)) (node (node (lf 819750800901554310) (lf 15301738596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750395977) (lf 5682227753418909384712) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 1071978769856315454) (lf 8121147495) (lf 8121147495)) (lf 981890277923356679))) (node (node (node (lf 221195) (lf 1008916274136809496) (lf 221195) (lf 221195)) (node (lf 1556634) (lf 8265096208204882935862) (lf 1556634) (lf 1556634)) (node (lf 6241869901) (lf 7305604284502109274124) (lf 6241869901) (lf 6241869901)) (lf 3211553)) (node (node (lf 5570224147) (lf 7822320292945868685340) (lf 5570224147) (lf 5570224147)) (node (lf 112713432342661) (lf 954873077937373256) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007363) (lf 936856480001851412) (lf 15504007363) (lf 15504007363)) (lf 3342687)) (node (node (lf 6375858207) (lf 136352327729216) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 1035947767908483158) (lf 1679437) (lf 1679437)) (node (lf 1630361895557480490) (lf 1044939574134423584) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 123154362794008)) (node (node (lf 33538393350157) (lf 7527136367765052981292) (lf 33538393350157) (lf 33538393350157)) (node (lf 1008921229322191048) (lf 999873890375335944) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 206716307161204) (lf 123151745466379))))) (node (node (node (node (node (lf 155653) (lf 136348502523990) (lf 155653) (lf 155653)) (node (lf 11879686315) (lf 8412580083304722071596) (lf 11879686315) (lf 11879686315)) (node (lf 1008921229187940496) (lf 6493929528659879837704) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2040041)) (node (node (lf 1400971) (lf 112155958018072) (lf 1400971) (lf 1400971)) (node (lf 4362575901) (lf 1008906378532274230) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 999876089398689804) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 46730922074131) (lf 918820093004709916) (lf 46730922074131) (lf 46730922074131)) (node (lf 117111747289221) (lf 1035937872303800392) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418583777378) (lf 999913472794427412) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3514795)) (node (node (lf 14966579351) (lf 123158724870216) (lf 14966579351) (lf 14966579351)) (node (lf 44535388872717) (lf 1035951066443415638) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 1044942872669356064) (lf 7315742765) (lf 7315742765)) (lf 136348502523928))) (node (node (node (lf 1335431) (lf 864776894657298456) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 918828889500385324) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 999873890375434248) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141303889002688)) (node (node (lf 7527046286980775231620) (lf 1026943867054456856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35738356260897) (lf 7822320312737077985344) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510338139) (lf 7453376395475658784780) (lf 6510338139) (lf 6510338139)) (lf 3244351)) (node (node (lf 819742003734659206) (lf 9150566931048665137180) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8486430125394151096454) (lf 954875278302806092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643271) (lf 130851950297110) (lf 128108608643271) (lf 128108608643271)) (lf 3441009)) (node (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132676) (lf 1026940568922259546) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695761) (lf 7674728331454972461094) (lf 62129722695761) (lf 62129722695761)) (lf 14227767307))) (node (node (node (lf 9463472261) (lf 15033171992) (lf 9463472261) (lf 9463472261)) (node (lf 864788446912544912) (lf 981879283881033772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711852233) (lf 7674755336560062316552) (lf 16711852233) (lf 16711852233)) (lf 3293449)) (node (node (lf 1695879) (lf 123155772080156) (lf 1695879) (lf 1695879)) (node (lf 13356277955) (lf 954868681635692608) (lf 13356277955) (lf 13356277955)) (node (lf 123160269275294) (lf 891795194289242132) (lf 123160269275294) (lf 123160269275294)) (lf 3342663)) (node (node (lf 14698111123) (lf 123156845821996) (lf 14698111123) (lf 14698111123)) (node (lf 12101532530700077023240) (lf 9150593979034708475980) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9076843046387410583718) (lf 7453367393773962166294) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3219847)) (node (node (lf 1876141) (lf 126458467762266) (lf 1876141) (lf 1876141)) (node (lf 16040730831) (lf 126451354255462) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 8560226095687728234544) (lf 679987) (lf 679987)) (lf 1138800))) (node (node (node (lf 40133852209157) (lf 900825483422728216) (lf 40133852209157) (lf 40133852209157)) (node (lf 16577388711) (lf 864791189785149494) (lf 16577388711) (lf 16577388711)) (node (lf 122610379350171) (lf 999876089398591500) (lf 122610379350171) (lf 122610379350171)) (lf 3293463)) (node (node (lf 11879456909) (lf 819740901605031964) (lf 11879456909) (lf 11879456909)) (node (lf 55531042054213) (lf 9150593972437638709312) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 855780690384781332) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359063)) (node (node (lf 14765236364) (lf 136351656640566) (lf 14765236364) (lf 14765236364)) (node (lf 58829979623499) (lf 981901274516242516) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835915977) (lf 7305703371390492999706) (lf 136904835915977) (lf 136904835915977)) (lf 1105931)) (node (node (lf 1400875) (lf 917610) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 7674476113383164837896) (lf 62128917192721) (lf 62128917192721)) (node (lf 974903) (lf 8560226106682844512324) (lf 974903) (lf 974903)) (lf 109958276907019)))) (node (node (node (node (lf 286731) (lf 119853881704459) (lf 286731) (lf 286731)) (node (lf 11879686285) (lf 9150449846254446313516) (lf 11879686285) (lf 11879686285)) (node (lf 6107619411) (lf 7674521149379438624776) (lf 6107619411) (lf 6107619411)) (lf 1711431637323710524)) (node (node (lf 80999653353768227677749252) (lf 116555346771992) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362592311) (lf 8412697182392592056374) (lf 4362592311) (lf 4362592311)) (node (lf 15101305051) (lf 7305676342096147333132) (lf 15101305051) (lf 15101305051)) (lf 3391789)) (node (node (lf 83418980732527781374738436) (lf 954848890023739420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8412634141899923931268) (lf 8265123239698251857992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676963) (lf 130856782643220) (lf 15906676963) (lf 15906676963)) (lf 3457381)) (node (node (lf 35736342749209) (lf 13422690376) (lf 35736342749209) (lf 35736342749209)) (node (lf 114912724082885) (lf 125351439925334) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 1044946171204288544) (lf 7315693645) (lf 7315693645)) (lf 85769020735499))) (node (node (node (lf 1597579) (lf 85767678558232) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 8265096202707324796972) (lf 11745452199) (lf 11745452199)) (node (lf 14832804037) (lf 7305703361494888349704) (lf 14832804037) (lf 14832804037)) (lf 3260675)) (node (node (lf 647215) (lf 125351439925272) (lf 647215) (lf 647215)) (node (lf 11806208975238779502624) (lf 900825486107148352) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510338127) (lf 8191264172823892541452) (lf 6510338127) (lf 6510338127)) (lf 3408193)) (node (node (lf 18143619751945) (lf 9150593952646429409308) (lf 18143619751945) (lf 18143619751945)) (node (lf 1646665) (lf 1008918473160179788) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 7674593214670058078230) (lf 135805324288199) (lf 135805324288199)) (lf 3359091)) (node (node (lf 3422904355) (lf 14227947604) (lf 3422904355) (lf 3422904355)) (node (lf 8707854107422429315212) (lf 1117012562409242714) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921200) (lf 7305703380186586021930) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 15033171979))) (node (node (node (lf 13221601413) (lf 917528) (lf 13221601413) (lf 13221601413)) (node (lf 105564995944592) (lf 1008900881645305900) (lf 105564995944592) (lf 105564995944592)) (node (lf 16644833492) (lf 1071984263790657544) (lf 16644833492) (lf 16644833492)) (lf 3244301)) (node (node (lf 7600842271574581133446) (lf 10469900316) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 13624729795) (lf 1026926274868330560) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 882790193923571732) (lf 53332689952801) (lf 53332689952801)) (lf 3195211)) (node (node (lf 18143888236557) (lf 11543642156) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027399367) (lf 1035940071595622476) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 7453376400973216923670) (lf 62129454243941) (lf 62129454243941)) (lf 3441021)) (node (node (lf 10846928735012479320070) (lf 125359358771296) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972615) (lf 891789699885613068) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 8191237178713918963774) (lf 1859795) (lf 1859795)) (lf 981879282806915079))) (node (node (node (lf 9740205143287027277830) (lf 1008911876090232856) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1107989974220062870) (lf 8043681236124437119030) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999920078253867210) (lf 7010438364923710062604) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195163)) (node (node (lf 14027202705) (lf 8043645193033766928412) (lf 14027202705) (lf 14027202705)) (node (lf 117111478853827) (lf 1035933474928508992) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 130853695258644) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 4228128799) (lf 12885606464) (lf 4228128799) (lf 4228128799)) (node (lf 120410282221763) (lf 1026937270790029396) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 882796790993436704) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1105944)) (node (node (lf 10994736874783047434250) (lf 7822239236948668891180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858317001) (lf 747672307484491784) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130791) (lf 8560226107782356140102) (lf 16712130791) (lf 16712130791)) (lf 112157300195339)))) (node (node (node (node (lf 548899) (lf 123154362925152) (lf 548899) (lf 548899)) (node (lf 1062946280693907596) (lf 8412616112101741101100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 693629111553441800) (lf 14295916739) (lf 14295916739)) (lf 17181802716)) (node (node (lf 112710479126669) (lf 126450683002904) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953575607) (lf 8412724203990356328502) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 7305703363693911605260) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 47830836387863) (lf 1008892084881113116) (lf 47830836387863) (lf 47830836387863)) (node (lf 56630687899719) (lf 1026930673720262728) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241477) (lf 747680004065984534) (lf 15638241477) (lf 15638241477)) (lf 3359083)) (node (node (lf 53330676293661) (lf 119860458373196) (lf 53330676293661) (lf 53330676293661)) (node (lf 130305886871693) (lf 7517061206) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 1044957166320730144) (lf 15906676909) (lf 15906676909)) (lf 12214919222))) (node (node (node (lf 7158066364012550996100) (lf 11543085080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 981879282807259180) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907527) (lf 7305793433487435923464) (lf 65427317907527) (lf 65427317907527)) (lf 3482023)) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (node (lf 17248559295) (lf 918839884214009920) (lf 17248559295) (lf 17248559295)) (node (lf 6376054815) (lf 1071971069919363084) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 1269787) (lf 1116978477548830748) (lf 1269787) (lf 1269787)) (node (lf 57729796874311) (lf 8265123241897275113548) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 7305703369191469744150) (lf 127008828350631) (lf 127008828350631)) (lf 3375481)) (node (node (lf 1859747) (lf 15033172054) (lf 1859747) (lf 1859747)) (node (lf 5436465223) (lf 123152819372128) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 7231979457584931782704) (lf 958563) (lf 958563)) (lf 15436144742))) (node (node (node (lf 188423) (lf 94563771711512) (lf 188423) (lf 188423)) (node (lf 30239992635415) (lf 1026915280557473836) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 747674506507747340) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 5435957261) (lf 7379472334386467536924) (lf 5435957261) (lf 5435957261)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600452128) (lf 96760244731924) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211601)) (node (node (lf 33537050976269) (lf 112162400469046) (lf 33537050976269) (lf 33537050976269)) (node (lf 14027399365) (lf 981901273039814740) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 8560199059796312801302) (lf 62129454243913) (lf 62129454243913)) (lf 3359103)) (node (node (lf 88859811120685952352403462) (lf 136354475212896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750412361) (lf 999910175803162698) (lf 53331750412361) (lf 53331750412361)) (node (lf 958549) (lf 8560181067388035842110) (lf 958549) (lf 958549)) (lf 100064618528822))) (node (node (node (lf 109960357789828) (lf 1116998268757737496) (lf 109960357789828) (lf 109960357789828)) (node (lf 16644571318) (lf 918834386655871030) (lf 16644571318) (lf 16644571318)) (node (lf 1810525) (lf 7674521151578461880332) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 3422724115) (lf 864776897878818844) (lf 3422724115) (lf 3422724115)) (node (lf 125908377182403) (lf 7822338331533634011208) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 1044939574134423572) (lf 15504023779) (lf 15504023779)) (lf 3490139)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (node (lf 981897982156300426) (lf 1117009263874408532) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1630362445917470762) (lf 999895880608120864) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 116557292929048)) (node (node (lf 1417261) (lf 819749697698054188) (lf 1417261) (lf 1417261)) (node (lf 114912724066449) (lf 891787497707831304) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 1071984268219842634) (lf 2039929) (lf 2039929)) (lf 116555346771979)))) (node (node (node (node (lf 1204357) (lf 1117018060974129252) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 8043699245025388494892) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 855758700152094728) (lf 981901281160872082) (lf 981901281160872082)) (lf 25636356158)) (node (node (lf 112711552966797) (lf 1026940568519524376) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292319) (lf 1026920777712959542) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 7453340366678639755276) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 84023517546408279781031942) (lf 8265123215508996046876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98531217821735768159698950) (lf 109958679838792) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 891795194289324054) (lf 57731273252903) (lf 57731273252903)) (lf 3506539)) (node (node (lf 87045020344130017658339344) (lf 13691076684) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 121510062301325) (lf 8486511200076538052698) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040902830) (lf 7231979452087373643814) (lf 16040902830) (lf 16040902830)) (lf 12885426187))) (node (node (node (lf 4630585349) (lf 13690830872) (lf 4630585349) (lf 4630585349)) (node (lf 62125695672337) (lf 94565516886060) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248672278) (lf 8560172030501967134728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178761)) (node (node (lf 1433739) (lf 112160655638556) (lf 1433739) (lf 1433739)) (node (lf 4765294659) (lf 8043735284817523802176) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373646) (lf 747680004065902612) (lf 123160269373646) (lf 123160269373646)) (lf 3211591)) (node (node (lf 10537361555) (lf 112161729380396) (lf 10537361555) (lf 10537361555)) (node (lf 44535120437257) (lf 9150566957436944203852) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 7674701301061115166742) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 1417379) (lf 917590) (lf 1417379) (lf 1417379)) (node (lf 6375989319) (lf 9150621013826612281444) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 7305793455477668479024) (lf 974931) (lf 974931)) (lf 868363))) (node (node (node (lf 1237127) (lf 94565516541976) (lf 1237127) (lf 1237127)) (node (lf 12819292327) (lf 94565517049900) (lf 12819292327) (lf 12819292327)) (node (lf 12765570287955625000986) (lf 882782497342128140) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227925)) (node (node (lf 3288604689) (lf 8412490002516081475612) (lf 3288604689) (lf 3288604689)) (node (lf 46734412128323) (lf 9150566950839874437184) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321425) (lf 122052099178516) (lf 15101321425) (lf 15101321425)) (lf 3424597)) (node (node (lf 10537353356) (lf 123157516910646) (lf 10537353356) (lf 10537353356)) (node (lf 14027399305) (lf 116555749441620) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 1071984264730181654) (lf 66527500738633) (lf 66527500738633)) (lf 3473791)) (node (node (lf 1035923583015338118) (lf 136354743648356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418185) (lf 630578716770140168) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 7674737355146901635140) (lf 8121147479) (lf 8121147479)) (lf 981890277923356683))) (node (node (node (lf 352267) (lf 1026930672914726936) (lf 352267) (lf 352267)) (node (lf 12752076954) (lf 954863183674900534) (lf 12752076954) (lf 12752076954)) (node (lf 6241869853) (lf 7453178237092054122508) (lf 6241869853) (lf 6241869853)) (lf 3244321)) (node (node (lf 10403111059) (lf 8265042150715703230492) (lf 10403111059) (lf 10403111059)) (node (lf 125908377215173) (lf 8043735289215570313288) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 999906875724562452) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 10671579287) (lf 112163608428616) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 119853881704534) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 130854634897440) (lf 1941613) (lf 1941613)) (lf 125353386082328)) (node (node (lf 11068532865974057410602) (lf 7822284272944942678060) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8265082710607389065360) (lf 1044909887320129544) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249018103) (lf 126452897726550))))) (node (node (node (node (node (lf 286725) (lf 1008926169741606923) (lf 286725) (lf 286725)) (node (lf 11611234445) (lf 8486367059599694495788) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 7010438362724686807048) (lf 1728595) (lf 1728595)) (lf 958525)) (node (node (lf 1663115) (lf 1026932871938015256) (lf 1663115) (lf 1663115)) (node (lf 4094009373) (lf 100063075024950) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1044912086343483404) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 46731190542357) (lf 918820093407363100) (lf 46731190542357) (lf 46731190542357)) (node (lf 125907840311429) (lf 109958277021768) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604255219359170628) (lf 1044949469739221012) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375461)) (node (node (lf 14966841503) (lf 125357748158536) (lf 14966841503) (lf 14966841503)) (node (lf 100344827885064449117683724) (lf 123152416637014) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194661) (lf 909835981346619424) (lf 7584194661) (lf 7584194661)) (lf 10470088732))) (node (node (node (lf 1597575) (lf 900805692213133336) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 9150503889449974857772) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 1044909887320227848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3187075)) (node (node (lf 647185) (lf 123152416636952) (lf 647185) (lf 647185)) (node (lf 35738356162593) (lf 900825484362317888) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690001999) (lf 7674737324360576057356) (lf 53332690001999) (lf 53332690001999)) (lf 3309887)) (node (node (lf 18143619768341) (lf 8412724189696705167388) (lf 18143619768341) (lf 18143619768341)) (node (lf 1035937878814244998) (lf 954875278705459276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608643239) (lf 7010510428015306260502) (lf 128108608643239) (lf 128108608643239)) (lf 3457393)) (node (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (node (lf 8117504253868195217548) (lf 1026940569324912730) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695729) (lf 8191237165519779430438) (lf 62129722695729) (lf 62129722695729)) (lf 1106006))) (node (node (node (lf 1122437) (lf 15301640216) (lf 1122437) (lf 1122437)) (node (lf 105564995961004) (lf 981879284283686956) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711950537) (lf 8560226073697495678984) (lf 16711950537) (lf 16711950537)) (lf 3326217)) (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (node (lf 13624713411) (lf 9150539929242110165056) (lf 13624713411) (lf 13624713411)) (node (lf 122610177917086) (lf 936831191234035732) (lf 122610177917086) (lf 122610177917086)) (lf 3457353)) (node (node (lf 8043492070650799079562) (lf 125355869110316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12101532530700077006856) (lf 1026932872340865100) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9076870068535266164902) (lf 7674728322658879438870) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375485)) (node (node (lf 1876101) (lf 14630600794) (lf 1876101) (lf 1876101)) (node (lf 13893198023) (lf 1117019159479058534) (lf 13893198023) (lf 13893198023)) (node (lf 13651122103079349665842) (lf 1071978768916791344) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 16643981319))) (node (node (node (lf 9739988966106397196292) (lf 954868679756480536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16577388695) (lf 8265006136212335362102) (lf 16577388695) (lf 16577388695)) (node (lf 122610245066955) (lf 1044912086343385100) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)) (node (node (lf 14026940557) (lf 7379562406379015110684) (lf 14026940557) (lf 14026940557)) (node (lf 55531042086981) (lf 1026926275271098432) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 891809487940616212) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (node (lf 58829174300739) (lf 9150566961834990714964) (lf 58829174300739) (lf 58829174300739)) (node (lf 136904835899593) (lf 7305793443383040573466) (lf 136904835899593) (lf 136904835899593)) (lf 9060401163)) (node (node (lf 58827026571307) (lf 16643981418) (lf 58827026571307) (lf 58827026571307)) (node (lf 101553310987325458780586000) (lf 675614712372822024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 1071984267817189444) (lf 7986798679) (lf 7986798679)) (lf 112159246434380)))) (node (node (node (node (lf 548875) (lf 119854284357643) (lf 548875) (lf 548875)) (node (lf 15906250925) (lf 7822320301741961707564) (lf 15906250925) (lf 15906250925)) (node (lf 5839151171) (lf 8191029983444245594120) (lf 5839151171) (lf 5839151171)) (lf 2105581)) (node (node (lf 81000833945388945089052676) (lf 1117009263874179096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228309039) (lf 981884781439172662) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 7453250294686092181516) (lf 14832853205) (lf 14832853205)) (lf 3440941)) (node (node (lf 30238247673875) (lf 954848890426392604) (lf 30238247673875) (lf 30238247673875)) (node (lf 8412670170696942895236) (lf 981894677043822664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789637) (lf 130857453813780) (lf 15369789637) (lf 15369789637)) (lf 3506533)) (node (node (lf 53328528793625) (lf 136352864600136) (lf 53328528793625) (lf 53328528793625)) (node (lf 121510062301387) (lf 125351842578518) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 999913472794427424) (lf 7315693613) (lf 7315693613)) (lf 85769423388679))) (node (node (node (lf 1335443) (lf 1026906483658555416) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 954857686116761644) (lf 12819226795) (lf 12819226795)) (node (lf 120960574963908) (lf 7674638242969750470664) (lf 120960574963908) (lf 120960574963908)) (lf 3318163)) (node (node (lf 81605370723245044590002182) (lf 7517061144) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1441187619047604256) (lf 8043699256020504772672) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338079) (lf 1071967771384430604) (lf 6510338079) (lf 6510338079)) (lf 3440961)) (node (node (lf 1261025489527685140) (lf 9150611967044938924060) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 44535120453701) (lf 1026932871938097228) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 8560036930209727168534) (lf 128108608413863) (lf 128108608413863)) (lf 3391859)) (node (node (lf 10699552943005631823907) (lf 14227996756) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 8707854109071898083468) (lf 1117012562409291866) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792527724592) (lf 7453376411968333201450) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 15301640199))) (node (node (node (lf 1613957) (lf 16643981336) (lf 1613957) (lf 1613957)) (node (lf 3691405347) (lf 1008900882047959084) (lf 3691405347) (lf 3691405347)) (node (lf 16644735176) (lf 675616911396077580) (lf 16644735176) (lf 16644735176)) (lf 3162383)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (node (lf 14161600707) (lf 105560230510656) (lf 14161600707) (lf 14161600707)) (node (lf 53332555735073) (lf 891797393312530452) (lf 53332555735073) (lf 53332555735073)) (lf 3375437)) (node (node (lf 15944730714125) (lf 136350985551916) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107132035271) (lf 112157703094348) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755045) (lf 7674737329858134196246) (lf 66527500755045) (lf 66527500755045)) (lf 3473789)) (node (node (lf 10847144907794593103878) (lf 126458870415456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 999876090942701580) (lf 16040714439) (lf 16040714439)) (node (lf 16510632146) (lf 8560172060188781084734) (lf 16510632146) (lf 16510632146)) (lf 981879282806915083))) (node (node (node (lf 79174032212100) (lf 1026926274868150296) (lf 79174032212100) (lf 79174032212100)) (node (lf 1581239) (lf 7822338321638029361206) (lf 1581239) (lf 1581239)) (node (lf 999920078253867162) (lf 7231799293808627335180) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277083)) (node (node (lf 936845489248239752) (lf 8412580074508629049372) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 125907571876035) (lf 105560633327680) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024067) (lf 891817184522125332) (lf 6913024067) (lf 6913024067)) (lf 3391835)) (node (node (lf 6375612447) (lf 119859653066816) (lf 6375612447) (lf 6375612447)) (node (lf 120410416439491) (lf 1035944469642133588) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355080093896) (lf 855780690384781344) (lf 136355080093896) (lf 136355080093896)) (lf 196619)) (node (node (lf 11745468587) (lf 819749695953223724) (lf 11745468587) (lf 11745468587)) (node (lf 123709085573325) (lf 792708304429285384) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 1071978770393186374) (lf 16712130743) (lf 16712130743)) (lf 112157702848523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123152819290123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 900814490588217388) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7305604282303086018568) (lf 14295916691) (lf 14295916691)) (lf 25636552798)) (node (node (lf 112711552868493) (lf 7114244120) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953575599) (lf 1008906379203444790) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 7674638245168773726220) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 47832447000599) (lf 85769021210652) (lf 47832447000599) (lf 47832447000599)) (node (lf 98530627489893313900199942) (lf 9150611991234194735176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 792716001010778134) (lf 15906676933) (lf 15906676933)) (lf 3391851)) (node (node (lf 35736342700049) (lf 123158993305676) (lf 35736342700049) (lf 35736342700049)) (node (lf 121510062301381) (lf 136347495776342) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 130856782643232) (lf 15906480301) (lf 15906480301)) (lf 12214255627))) (node (node (node (lf 1089541) (lf 12214255640) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 1008900880974135340) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 7453367386077380771848) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (node (lf 17248559281) (lf 918839884616663104) (lf 17248559281) (lf 17248559281)) (node (lf 105784551419033653416149022) (lf 1071978766500872204) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 10404368998033136959498) (lf 100067101294636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 44535120453641) (lf 8412697194487219961932) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 7674638250666331865110) (lf 135805726941383) (lf 135805726941383)) (lf 3408249)) (node (node (lf 11476983971) (lf 15301640278) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 1117015860944126048) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 7305766433879904206896) (lf 958547) (lf 958547)) (lf 15435874315))) (node (node (node (lf 319495) (lf 981879282806915096) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 9150611975841031946284) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189259) (lf 765688905285664780) (lf 52233044189259) (lf 52233044189259)) (lf 3293455)) (node (node (lf 2214731785) (lf 7822194192156302082076) (lf 2214731785) (lf 2214731785)) (node (lf 8338874188302428700867) (lf 8412697187890150195264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457250336) (lf 107756703186964) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244369)) (node (node (lf 85837127663781805736280084) (lf 116560447045686) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15638012101) (lf 1008922871206690900) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 8191291199919214952470) (lf 66527500755017) (lf 66527500755017)) (lf 3383707)) (node (node (lf 127005875298467) (lf 126459138850916) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843434569) (lf 130856782831710) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 1071965575716585534) (lf 2023543) (lf 2023543)) (lf 1008906378532012043))) (node (node (node (lf 1138699) (lf 109956934729752) (lf 1138699) (lf 1138699)) (node (lf 12819194011) (lf 9150503894947532996662) (lf 12819194011) (lf 12819194011)) (node (lf 6510321755) (lf 8559964867118130970636) (lf 6510321755) (lf 6510321755)) (lf 3522845)) (node (node (lf 1812127763) (lf 9150449837458353291292) (lf 1812127763) (lf 1812127763)) (node (lf 117111747322053) (lf 8265060189303468556360) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789635) (lf 891820483057057812) (lf 15369789635) (lf 15369789635)) (lf 3178845)) (node (node (lf 4228112407) (lf 12885770304) (lf 4228112407) (lf 4228112407)) (node (lf 981896882577490058) (lf 1008926169741606998) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1630362445917274154) (lf 130853695258656) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 9060401176)) (node (node (lf 33538393350187) (lf 9150404810258172526636) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085556881) (lf 909801896485748744) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583272) (lf 1071984268622495824) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 116555749425163)))) (node (node (node (node (lf 1335429) (lf 7517061131) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 8265060173910305767468) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 882780298318970888) (lf 1744981) (lf 1744981)) (lf 17249018081)) (node (node (lf 6346382602072256233604) (lf 119853881704472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864796144030826654) (lf 1026920778115612726) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832738461) (lf 7674701295563557027852) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 86871553228934) (lf 8412697168098940895260) (lf 86871553228934) (lf 86871553228934)) (node (lf 127007083520195) (lf 1117002666804641864) (lf 127007083520195) (lf 127007083520195)) (node (lf 56631493189671) (lf 936831191234117654) (lf 56631493189671) (lf 56631493189671)) (lf 3285391)) (node (node (lf 87046200935750735069642768) (lf 13691125836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 130306155323533) (lf 1008926170412744794) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040706222) (lf 7674701309857208188966) (lf 16040706222) (lf 16040706222)) (lf 13422878792))) (node (node (node (lf 1409392645) (lf 14227767320) (lf 1409392645) (lf 1409392645)) (node (lf 11215908654132681342992) (lf 1116987273641639980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419007622332438) (lf 7674737322161552801800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211529)) (node (node (lf 1695883) (lf 116558702215196) (lf 1695883) (lf 1695883)) (node (lf 5033730115) (lf 8265096213702441074752) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 792716001010696212) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227975)) (node (node (lf 120407060603027) (lf 116559775957036) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259970569) (lf 8412724216084984234060) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266394310) (lf 8191210135125922136086) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506553)) (node (node (lf 15369347235) (lf 16643981398) (lf 15369347235) (lf 15369347235)) (node (lf 14027448523) (lf 125351842627684) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 7674728336952530599984) (lf 974899) (lf 974899)) (lf 917511))) (node (node (node (lf 1368199) (lf 1116987273641295896) (lf 1368199) (lf 1368199)) (node (lf 12819292311) (lf 1116987273641803820) (lf 12819292311) (lf 12819292311)) (node (lf 12765570287955624935450) (lf 891789696731086860) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162391)) (node (node (lf 5436088337) (lf 8486276978811053899804) (lf 5436088337) (lf 5436088337)) (node (lf 55531042021443) (lf 8412724209487914467392) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248821471) (lf 127550328406036) (lf 17248821471) (lf 17248821471)) (lf 3473749)) (node (node (lf 14765236378) (lf 125356540198966) (lf 14765236378) (lf 14765236378)) (node (lf 15638012041) (lf 1117009263874195540) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642313) (lf 882790193923620890) (lf 66528037642313) (lf 66528037642313)) (lf 3506559)) (node (node (lf 1035927981061849222) (lf 15435907174) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192781) (lf 7231754255613330292744) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 8191246189211708604484) (lf 8121147447) (lf 8121147447)) (lf 1008911876090232843))) (node (node (node (lf 614411) (lf 1035937872303685656) (lf 614411) (lf 614411)) (node (lf 1392794) (lf 954863184077553718) (lf 1392794) (lf 1392794)) (node (lf 6510321749) (lf 882782497342226444) (lf 6510321749) (lf 6510321749)) (lf 3277089)) (node (node (lf 14161207443) (lf 8043699236229295472668) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853765) (lf 8412670170690432434248) (lf 117111478853765) (lf 117111478853765)) (node (lf 1035953273856082082) (lf 936857579513495572) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408225)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 119854284357718) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194667) (lf 891820483057057824) (lf 7584194667) (lf 7584194667)) (lf 126452897726488)) (node (node (lf 90673421238059478307651596) (lf 864785692227010604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 941365585509941392) (lf 130851010674696) (lf 941365585509941392) (lf 941365585509941392)) (lf 2040055) (lf 7114244107))))) (node (node (node (node (node (lf 548869) (lf 1026940568519524359) (lf 548869) (lf 548869)) (node (lf 15906218155) (lf 864785693569187884) (lf 15906218155) (lf 15906218155)) (node (lf 5839167571) (lf 7231799291609604079624) (lf 5839167571) (lf 5839167571)) (lf 892989)) (node (node (lf 1155085) (lf 112157300195352) (lf 1155085) (lf 1155085)) (node (lf 1423172670715166748) (lf 1116992771199778870) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 6241755165) (lf 7010510422517748121612) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 46730922074117) (lf 9150503880653881835548) (lf 46730922074117) (lf 46730922074117)) (node (lf 125908377182341) (lf 109958679674952) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382426180) (lf 130855843004436) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391845)) (node (node (lf 35736342749213) (lf 126457259802696) (lf 35736342749213) (lf 35736342749213)) (node (lf 100344827939109294114947084) (lf 123152819290198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 1044943972181000224) (lf 7584194637) (lf 7584194637)) (lf 10469212171))) (node (node (node (lf 1204363) (lf 918820090991050776) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 954857684774584364) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509764628) (lf 1071947979906400264) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195139)) (node (node (lf 385055) (lf 123152819290136) (lf 385055) (lf 385055)) (node (lf 1441187619047702576) (lf 8043681241621995257920) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338135) (lf 8560181039900245147660) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 13745439023113) (lf 1008892085552283676) (lf 13745439023113) (lf 13745439023113)) (node (lf 1035941177416278150) (lf 9150539935839179931724) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407277777095) (lf 7231871356900223533078) (lf 131407277777095) (lf 131407277777095)) (lf 3482023)) (node (node (lf 3422871587) (lf 125358553464916) (lf 3422871587) (lf 3422871587)) (node (lf 8707800064226900869260) (lf 1035947768579670106) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 7674737338654227218470) (lf 62129454063665) (lf 62129454063665)) (lf 14630838362))) (node (node (node (lf 13221568645) (lf 15435874328) (lf 13221568645) (lf 13221568645)) (node (lf 97318457409680) (lf 9150566939844758159404) (lf 97318457409680) (lf 97318457409680)) (node (lf 136354475966664) (lf 8560289124092278980616) (lf 136354475966664) (lf 136354475966664)) (lf 3178765)) (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (node (lf 14161584323) (lf 981890277923536960) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 999881586956746772) (lf 1843297) (lf 1843297)) (lf 3490121)) (node (node (lf 1286173) (lf 126455380754476) (lf 1286173) (lf 1286173)) (node (lf 114912455614661) (lf 1026932872743518284) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870067985174806694) (lf 8191237156723686408214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391869)) (node (node (lf 125355869618308) (lf 14630649946) (lf 125355869618308) (lf 125355869618308)) (node (lf 14966972619) (lf 136347495825514) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1071984266475012144) (lf 2023651) (lf 2023651)) (lf 16644104312))) (node (node (node (lf 79791760533807327459983364) (lf 105558888153112) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015642742935) (lf 864791191127326774) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 130851279110156) (lf 122610245066907) (lf 122610245066907)) (lf 3490073)) (node (node (lf 11879456905) (lf 7822284264148849655836) (lf 11879456905) (lf 11879456905)) (node (lf 55531042021381) (lf 1026926275673751616) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 936845484885409812) (lf 6913040483) (lf 6913040483)) (lf 3424599)) (node (node (lf 2214846491) (lf 112163071557696) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 1008922871877861460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 7453376403172240179226) (lf 136355080093924) (lf 136355080093924)) (lf 123154362793995)) (node (node (lf 58826892337187) (lf 16643981424) (lf 58826892337187) (lf 58826892337187)) (node (lf 101553901283135817486237712) (lf 693629111150739464) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798647) (lf 8191264204709729747014) (lf 7986798647) (lf 7986798647)) (lf 981896874993221643)))) (node (node (node (node (lf 286739) (lf 123154362876000) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 900814489246040108) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 8559964864919107715080) (lf 5839151123) (lf 5839151123)) (lf 2105565)) (node (node (lf 81000834017446539126980612) (lf 119852807929880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309023) (lf 981884781841825846) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 7010555458514021908492) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 47830433718291) (lf 9150539909450900865052) (lf 47830433718291) (lf 47830433718291)) (node (lf 1630279) (lf 981894677446475848) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 7231817313704694988822) (lf 130307766132933) (lf 130307766132933)) (lf 3359079)) (node (node (lf 35736342732825) (lf 116561923440716) (lf 35736342732825) (lf 35736342732825)) (node (lf 130305886871749) (lf 1117018059967332438) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 1044949469739221024) (lf 7315497005) (lf 7315497005)) (lf 85769423388683))) (node (node (node (lf 1597587) (lf 85769423388696) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 954857686519414828) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 8560081958509419560968) (lf 52232641470535) (lf 52232641470535)) (lf 3350935)) (node (node (lf 1187979) (lf 136347495776280) (lf 1187979) (lf 1187979)) (node (lf 1441187618913386528) (lf 8265060184905422045248) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376087639) (lf 8191291194421656813580) (lf 6376087639) (lf 6376087639)) (lf 3473729)) (node (node (lf 1261021641035644936) (lf 85769424027676) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 57729259987013) (lf 112157300277324) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 7010555464011580047382) (lf 131407143526599) (lf 131407143526599)) (lf 3473779)) (node (node (lf 1368227) (lf 136353669906516) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1026943867859796064) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 7674737340853250474026) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 15301927012))) (node (node (node (lf 1105927) (lf 864785690750451736) (lf 1105927) (lf 1105927)) (node (lf 1378131176212152338) (lf 9150593961442522431532) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 16644833480) (lf 693631310173995020) (lf 16644833480) (lf 16644833480)) (lf 3211535)) (node (node (lf 1140957193) (lf 6715389547731715719196) (lf 1140957193) (lf 1140957193)) (node (lf 15235342531) (lf 105560633163840) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457348688) (lf 999883785980035092) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391821)) (node (node (lf 18143888187405) (lf 105565330604086) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638012103) (lf 1117004865827848268) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 8560181045397803286550) (lf 57731273498697) (lf 57731273498697)) (lf 3506557)) (node (node (lf 10847144912192639614982) (lf 15033253984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040845519) (lf 114357061681172) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 7453376422963449479230) (lf 991349) (lf 991349)) (lf 94565113888779))) (node (node (node (lf 900799099506311300) (lf 105560230330392) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2039991) (lf 8265060179407863906358) (lf 2039991) (lf 2039991)) (node (lf 999920078253801626) (lf 7305586270103599759372) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293467)) (node (node (lf 1204243) (lf 8486367050803601473564) (lf 1204243) (lf 1204243)) (node (lf 117111747289283) (lf 1116998268758081600) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459523) (lf 936853181466918932) (lf 7181459523) (lf 7181459523)) (lf 3440987)) (node (node (lf 2080595991) (lf 123158187999296) (lf 2080595991) (lf 2080595991)) (node (lf 8043708269824413548682) (lf 116555749605460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080077512) (lf 882802288551657504) (lf 136355080077512) (lf 136355080077512)) (lf 109960223064088)) (node (node (lf 11611234467) (lf 8264961094718503436332) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573321) (lf 855758700151996424) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 1071984267951407174) (lf 16577781943) (lf 16577781943)) (lf 1117004866834595916)))) (node (node (node (node (lf 1106053) (lf 125351439925259) (lf 1106053) (lf 1106053)) (node (lf 3288719403) (lf 900814490990870572) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 747672307484590088) (lf 14698569923) (lf 14698569923)) (lf 25636552766)) (node (node (lf 112710479093893) (lf 7516897304) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953575583) (lf 1008906379606097974) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 1071953477733056524) (lf 15101304989) (lf 15101304989)) (lf 3195187)) (node (node (lf 84022336846697872777953286) (lf 85769423863836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217785703672605851654) (lf 1035937872975020104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040516) (lf 855766396733489174) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3441003)) (node (node (lf 53328528744465) (lf 125358016593996) (lf 53328528744465) (lf 53328528744465)) (node (lf 130306155323589) (lf 136347495825494) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307430383788) (lf 130857453813792) (lf 130307430383788) (lf 130307430383788)) (lf 12885426183))) (node (node (node (lf 872488965) (lf 12885426200) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 1026915279752052780) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 7674728314962298044424) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 1695889) (lf 105563585773596) (lf 1695889) (lf 1695889)) (node (lf 140750441922736) (lf 9150503900445091135552) (lf 140750441922736) (lf 140750441922736)) (node (lf 123710025195727) (lf 1071984264059093004) (lf 123710025195727) (lf 123710025195727)) (lf 3457347)) (node (node (lf 87421711769747) (lf 105564659515436) (lf 87421711769747) (lf 87421711769747)) (node (lf 57729259986953) (lf 981896876067078220) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 8560081966206000955414) (lf 135805726941351) (lf 135805726941351)) (lf 3424633)) (node (node (lf 15235080355) (lf 15435874390) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 1117015860944175200) (lf 5302214727) (lf 5302214727)) (node (lf 958515) (lf 7674701315354766327856) (lf 958515) (lf 958515)) (lf 15436177510))) (node (node (node (lf 581639) (lf 1008900880973791256) (lf 581639) (lf 581639)) (node (lf 65424633159703) (lf 1035922479409578028) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 792710503452540940) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 3288473609) (lf 774704903586414620) (lf 3288473609) (lf 3288473609)) (node (lf 1613893) (lf 981890278997311552) (lf 1613893) (lf 1613893)) (node (lf 1585320401323032608) (lf 108856349032468) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3375445)) (node (node (lf 85837127663781805736280076) (lf 12214517814) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490495625) (lf 1035944469373567060) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642341) (lf 8560226081394077073430) (lf 66528037642341) (lf 66528037642341)) (lf 3408255)) (node (node (lf 127005875364007) (lf 15301689444) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192783) (lf 630578715964833800) (lf 62128917192783) (lf 62128917192783)) (node (lf 991351) (lf 8560226103384309628990) (lf 991351) (lf 991351)) (lf 100063074762763))) (node (node (node (lf 106507) (lf 981894675969933336) (lf 106507) (lf 106507)) (node (lf 1556650) (lf 8043735279319965663286) (lf 1556650) (lf 1556650)) (node (lf 6241869909) (lf 7231817308207136849932) (lf 6241869909) (lf 6241869909)) (lf 3178785)) (node (node (lf 3422740499) (lf 7527172387765978988572) (lf 3422740499) (lf 3422740499)) (node (lf 125907840344261) (lf 9150503904843137646664) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 909834881834975252) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 6375596055) (lf 12885819456) (lf 6375596055) (lf 6375596055)) (node (lf 981897982089117834) (lf 1026940568519524438) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355929156955920744490) (lf 936853181466918944) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 119855827861528)) (node (node (lf 26941055131661) (lf 7379562415175108132908) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 936823494652624904) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583272) (lf 1071984269562019934) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1117009264881107028)))) (node (node (node (node (lf 1597573) (lf 10469212184) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 8412634126500250615852) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879364) (lf 891787497707929608) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249018049)) (node (node (lf 7526974222789667537028) (lf 119854284357656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1581121) (lf 1116992771199942710) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 8560145011103226118156) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 100065692762246) (lf 981870487788011548) (lf 100065692762246) (lf 100065692762246)) (node (lf 127007486189767) (lf 8043735291414593568844) (lf 127007486189767) (lf 127007486189767)) (node (lf 65427854647335) (lf 999881586956828694) (lf 65427854647335) (lf 65427854647335)) (lf 3375473)) (node (node (lf 87046201075363972919820304) (lf 136353133035596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 121509793800333) (lf 1008926170815397978) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 8560145025396877279270) (lf 131407076245678) (lf 131407076245678)) (lf 13691314252))) (node (node (node (lf 4630618117) (lf 704536) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795126800) (lf 8265123224305089069100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101239497) (lf 8191246156226359771144) (lf 15101239497) (lf 15101239497)) (lf 3227913)) (node (node (lf 1302663) (lf 10469687324) (lf 1302663) (lf 1302663)) (node (lf 5033746499) (lf 8486457142587358347328) (lf 5033746499) (lf 5033746499)) (node (lf 123160269373598) (lf 855766396733407252) (lf 123160269373598) (lf 123160269373598)) (lf 3260743)) (node (node (lf 14698127515) (lf 11543429164) (lf 14698127515) (lf 14698127515)) (node (lf 57729796874249) (lf 1008918473831350348) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 8560145016600784257046) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539321)) (node (node (lf 1876131) (lf 123159932829786) (lf 1876131) (lf 1876131)) (node (lf 14027448519) (lf 1117018059967381604) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8191237171017337569328) (lf 811091) (lf 811091)) (lf 1106032))) (node (node (node (lf 1630343) (lf 981884780365135896) (lf 1630343) (lf 1630343)) (node (lf 16577454263) (lf 1116987273641852972) (lf 16577454263) (lf 16577454263)) (node (lf 12765561280206010400794) (lf 909804095509004300) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227927)) (node (node (lf 5436219409) (lf 774704905331245084) (lf 5436219409) (lf 5436219409)) (node (lf 46734412161093) (lf 1008911876761583680) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 855775192826560532) (lf 15101305041) (lf 15101305041)) (lf 3490133)) (node (node (lf 120956816408716) (lf 126456051843126) (lf 120956816408716) (lf 120956816408716)) (node (lf 8560226109437932765320) (lf 8265123246295321624660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835916005) (lf 891797393312579610) (lf 136904835916005) (lf 136904835916005)) (lf 3539327)) (node (node (lf 1035927981531652230) (lf 15435956326) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192777) (lf 7305541231908302716936) (lf 62128917192777) (lf 62128917192777)) (node (lf 974951) (lf 8560181070686570725444) (lf 974951) (lf 974951)) (lf 105560230330379))) (node (node (node (lf 1155211) (lf 109958679560216) (lf 1155211) (lf 1155211)) (node (lf 12752076954) (lf 9150539923744552026166) (lf 12752076954) (lf 12752076954)) (node (lf 6510321741) (lf 891789696731185164) (lf 6510321741) (lf 6510321741)) (lf 3359011)) (node (node (lf 14161240211) (lf 8265060165114212745244) (lf 14161240211) (lf 14161240211)) (node (lf 125907571875973) (lf 981894675970048072) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1044943972181000212) (lf 1876069) (lf 1876069)) (lf 3440993)) (node (node (lf 14966579355) (lf 13422477384) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 1117012562409111638) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 936856480001851424) (lf 7315742821) (lf 7315742821)) (lf 9060565016)) (node (node (lf 11068532865973856059404) (lf 8043645201829859950636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1008921229322190992) (lf 675614713043927048) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018089) (lf 9060614230))))))
set_option maxRecDepth 524288 in
private def p24919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c0f8432380be0c8a091c05b0245027e03f809e813b01fc04e411d80b60472038c05900e1383e0408e0e828b02040a2432580be0c92193c05f064d39061658e40833719ec0cd4f298b22184a08fc05b023d3c9e1cc83fc8d1f1c9c347469381ae1a4a70fc6211c3d3c963108e209e4702d42cf4f218b2a0e8a194c05f06511a9632f86a28d0f1bdc352466f8cde1a1a78fc4a714653c760788125022d3c56040817f1e293c6e1a8853c9e3306bc0e34ee9816602dc2624653879a3ba2056c059008a01c2036c6530159010e021805900d9394e0228e529e2f03ac1df80ca9e2b03ac1e080ca8d031a040474f1384520922788c07b1d813c3e35c863a8c5b014403e862d1df93c363948f0b8d6a1acc1574f098cd61aea783c37907f9090e12181a09e0b2e742538b7a83a307440564e8b843a3a2a365c7430d953abe041822301950dce04283728c9b0144056864d0e8218ec03480051d1d1af60568eaf02311946056864d0ca21d04398863b0d7a0c54003806886ef02141bb4f0380ba08940654ee984663ba238ac7150e921d5c30a4f0184aa3a7277ec3b100a20afc77e4eff80a23bf619a83168c53035c1dd851b0c513bd677a80ac9df71b441f34ef98792167277bc22f0b393bd6328863f00d1195e32b80ac9de7014409481188c530cdc02886289dbb04a476e4ef18c9a02b2747ce8f03991cb63a4872d0b893bbe06380c50b3901ae028806a9ddb04a406a82191d393bae04381629dd314e42d04241854a0902773c4cb07d13ace29485a09d3b014475686f70d0e072c00780051d393ab602886430cc63aca0e8cead03a13a7e00a80ad1d3e189a772c05b03060472361c6a70d853b8e15882488cdf1bdc33746818d0202b2327c64f01593b6e76d82ae9d4b06bc7524ee18c7e192a76fc4750816128422d41e980f607a276ac5cf1da93b7602880d502d2066c08b82438cbe19ea105c0e30416090a75ec07f01c6082c75e4edb8e6e1ab22fbc5f71db3182c39a87490e8d17e62e785f88c6b18d436f4ed78806134276ac5d70bed3b4e3ab86ed8e921bb239bc7390e6d195632a80ac9da31ba4381875c8bf317e420484770e6a108436cc7490db13b3e2f084a70c313b362a68e269d970f0c2ce4ec9879e1672317c3c301950386070862e9d8f08d42ce46898e821a22728c0451ca11a1639886849d8b060412e81209d8719ec31fc7310c7d048602d81208d270154349406d81c201b2760c053015a3abc08d469380720192324c7430c9108fe349823e9c5718643a9c60b1c561d4a75fce130e093af6024809c9d5b3ab43424eb780aa3ada754c167029602b404686818c9a1d04323462f80fe010c04e462d8d8602b431786568c4b1a0434386250c5a18ec3608ea89d7719440564629815a193432886250c5218ec35e8ea99d5201a275cc7310d793ade0d281cc9d6b0afc21a831a9d67019400181169d6302141de80ca9d573aac056465f8e62197a757c65f1d5b1cc43284eab8ca6198408b46958c5a1a52754c007062d19763a0865c9d4f0194743c0ad1d0e18ea752c23100ba096c0ec466d8e3a19b274cce990d013a8e0b781169d431d04340466b8e8619aa35cc7410d713a7e3a1864e9d3b045c0328e9b8cba3a663a0863a9d2f042433c86598e86196274ac62d0d0d3a4e3ab8e918e921c52747c687015a18b432a4e8d86ae01ca745c1a503953a2611e8693815a1a4c743c7410c993a164a58551128d1c9602e8231035e0762039c05900e518ce31987249d07175c30b8e150be938661e883a28d3f175c70c46378c6e1a7a0dbc1b70b9918d631a873c9d0312040c884d08c731ccc31c87531cff175c30c4e7d8c120aa273dc1b10092071a73cc5e30c3139de354869b8eaa1a6a73ac6d90e921bf2739c5cf0bf139c624786129cdf045412c46db8e721b6a333c6350ccd39b636b86eb8eaa1baa34ec6eb0eaa1cca318c6310d3a0962735c6d70dc71d543714e67893a399a734c1b9045e07c2733c09302bd39962f48e63822a10ea730c22b03e1397e24c859106020e8a72ec6150b521d4c3aa871e9cb7133c201c7370e721bfa1fcc3f9016e100a72cc5d3080e107a72bc1b104f9395613c827d010606c411681f09ca70164073806c9ca301641ae80729c9f02141e282cb06ed393630e856e9c971a043a086929c9302cc05b84c08643017c1904e478d7e198638e86608a570c8c291c5230a561732722c60b0e121ce43a54e4383661732720c05f078a0c8271fc60308a138f61e780ca89a7128c2694e3b80b201b2037c05906ae01ba71cc495075938de2ca86129c6b0f9425fc6b90e821b421a3c3bf00be0d1c1618322897712fc06384ba9c67182c15387470e921aaa718c1c5037e00ca717c49d0c2538b623c83630b02116430586eb1c571d543a24e298b020d8c2ba4e278b9e17dc2818e258e6a1c1e3a4870683f707ec711c60b0d1e1c9c3a64e218b2a387e24a86129c3b11e41b1845e9bfb14e46fe4e1b88ea116a70cc5f71c2f185c70ac7331c271d543a94e118b9e176c2fc4e0f81fe0512706c5cb0b92150c29e823303b1382e2e78e098bba17e2703cac3050228ba702c283050a2822479c8f30502237a701c413082a00ca700c58313c537fe2c482390b5d37f60da822b03c137ee23a84a1081611626fcc2390b1207ea2fac5cf0be9) (q (ReplayFast.packedGroup 6 0x1adc39a8ed4a03f01fc0408160a03b01fc040815aa03701fc040849b02c1405603f8081202940667b58696a02f13a42815015892e057a809c6971db31cdc7c04e099db23822808c36308b1403e20484209cdf17a47374e6b890a17a408a8105087639ac210500d86c615da805c49f08b5402631985a88177084c05d80af0491401e3a98616a00b1a6431985ac8c6f177431b46318c621d6231bc2591ce618dc39f50038946116a800c63508413e0e7c186969f473e8c20f45f78b9e17da7ffc22b036a076a74dce9b022d3ff61128ff49ff7012c05041b9837217327fcc5cd037209f27fbc6ed0dfa13427fac1af03b503d607a86bc9fe708840bc8eba9fe3177c30b4fef892a0e3c3094b178ab6155c58b4fed8b0a3eea7f5c5510aaa15345894fe98aae1424712ce250be93f9e14082a89fcb13a42834fe3809a3cca7f0c37d06f6316a7efc281047238ca7eec5ab1fb718cc39d4f539ea60c527ecced308b53f5e113829c9fab1c0437a4fd3810608b406546bd80a61af20f4c1a503d13f4602680329f9f13e47e6c5ef0b993f2e0bd80fb02453f261e583269f8f15cc7e2c28903c609da125c6f30eba1bc438885710b721852107c20f01c60282122c24b016a09127e1c29304ed3f0624e809b02c53efe36b8fbd9c2618527ddc4e70a053ee620384209f63101c7d84fb7894e3b3c7dac4d11f671c043ae4fb19d9e108436d87589f5f0a247674fad8b96145a7d5c22d05393ea62808fa78e061c5a7d2c0e501413e8e36f86f49f4318743094f9f89463e7623a84d09ee715fc7b94f9b827e09f27ccc6d90e0e14042df841e9f2f120c172838888c312bc23045758afa15d27cac41108593e4e34c87110aed3e4624f8e7e9f1f0a2413c4f8789223e1a7c6c6730de93e2e37c86cc9f131bf42674f87827e11b27c2c4a308b93e0e36d84209f03175c739438787ba161c1c34f7f89ee13d40194f6f89023dba7bec6f90d413dee1e884ce9ef310442354f6588ee3d927bbc23903f93dd60d881f09ee701f403d8f689ee31cdc38b4f6f80f201dc141819302ad3db676f86ef1ed71cdc7394f6989d215da7b3c6210c253d96204845e9ec701543608eb91d2a3d8675d800b03993d7e161834906413c3e18b8f0f00d13d7602984350e62391c08d408b807a014c068808b0e5e191e32e86468117053c0454f5b84360a941484f598076035c19e80689eaf086c15286550d0e0a427aac49702c53d4e78780669ea3122c24a81450036027a7a7c59507553d3605b80b50b393d2e0ba8255022d07ae10e81a50d2618ec34481ea811f034c01f8383011d01c6022835d00e13d2627086129e8f0d6c0564f4589b60f0426145358a5e14d42e64f4388a6131227ec4fd0b990b3e16782cd0b993a6674c81cc9e83089c1588f3c9e7f0b2418442b5856a184a79ec0eb04913cee02d8181019539de73b82a69e7312643094f37844e092279ac297019538f60c28e3c8cf3067404686490cf13cce164830c9e63120c3054ee7839a004c18b45c5879e3b9a160c2c10b8938f611a8e3c9d873b0c0ce4f2f88f238ca796c38301193cae30182729e3b0efc1904f178c0615ba77fc2110c253bee018830a9de7390c0e34ef1886a046a776c6c91df53b9e11a859e9d2f3a5c0ce4eb58a320ca2754c63f00d13a8e0228e3a9d1f146c702c2bb062d37e6359860a91e70f340654755893a0572368c6d107c91d462c88e2e8e9f144c186474d8cba3a8a3a5c0e5073202823a4c60b0d660aa2164c2c9058e17323a3c23505391d160948ea28d0301dc340474380aa3a3a0e8c05503a11d060688ea88a57017c2954629843218a2316c3b70c59189602b86248e730ed4773424184360902398c3b91d691cbe0b48f1c8e57017c78b472782d23bca38ec1691dd91c661d98efe80d30144034406580a20192033c05100cd14162e885048a0f174428341cb80aa072a047c077011d04d603c8134862f015c18b408b80ee022a18ac05706290c6e02b831a8633015c18c41cf80aa073a0e9c05503a5073602a81cc8237014c08d411980a6046208bc053022d0d9e03e8366811b01dc04644238ba6108a213c5d3084d10962e984248843174c21041eb80f607aa20fc5d3083d1c4e70288f28e130a046fc45098ba21422280c5d10a01140e2e885028dcf1ce437347038e721c2235bc7490d6d1b3e3a486ce8d171d2434546718e9219c232dc7310cb51b263a08ef08d6b1d0436446b38d6a1aca348c6b50d2119d635a86748cd31ad433447018e061c02379c7030de51ba638186e88dbf1c0c36f46c78e061b1a339c7030ce50b0639382c08e231c9c38c470f8e4e1c42362c7270d891c2e393870a8cff1d5433f41ad8eaa06b237cc7550e251bde3aa870e8d4f1a9c37c42878dee0a1a127c71d049d19f638e867c8c571d0c31546278e86189a305c7510c151bd63a7860a8d6f1d1c30546a18e8a182a34cc74d0c151a5e3a5860a8b8b1cbc2e2467f8e561712244c6f509110b0635b82c0850f1a84143424f8d32093a315c697049d06b633f81ac802b18ac00a46278c4e0052745c0551d153a8e07a80531d4539a60418e689cc3020c730436f810a0dba051c07f0145028603f80a09bfb01746fe41d980ba07621b8c08506e10dd6042837483c301740f041dd80ba07720edc05d03b5077e02e81de83e3) (ReplayFast.packedGroup 6 0x10be0d38335066200dc195805b214604a48318d44834f00dc1988335066e0cac07b80cf034e072621a8774834f0eec06180b100ba016c6a28bd11a4e352430187610f0610043c08ed5092a138439d87331a3218cc06a816d0ede14643ba8433085e03e4309857b20be16ba067c32b006e0cc419a80c30162016c06783fd1a89033e5fc80f6806f03dc02d81a7006e033c0e48337199210d43ba812919b9072602c832b004a005c18480c30162016c5f2908d17f610d45fb83fb08822fd2067c6030a920cac01b80f7034e030c058805b019e0cd41fe8cc5086a1f9440187ff1daa161c086d0090e75033e01b8059034e03dc02d8be5086a1f9419580c3016201641fe87ff07b62fda01bc1a7065636fc01b8495019e043419b8cfb1a09043606180c100b216745fe40cf8c060cac289856e80c7429471f40379b7e069c19580f700b600dc21a9063198900de6df80f7034e0eec195805d00b6372c19b85450c06418c6628ce1179e05dc01b8c61073e0e441d08d01057e38fc673807d0432035c19b804f18863aec0318eb9021a0c6c00781c91d8100de19590630c060de401b8ce7214a033c71fc2b520d5033e2158e3e806f033c01b805d19c2013c00b802304321a040f98513038d151606180b10a89372e02c80c3016210045fb4dbf834e016419a833317f6144c0d38335066601645fd860303a535fe1458ff099f72f8c7a44ccf818202fc310829c9887035c10c86c90d7a18ec001806497f310d43d24bf58ffe15744014bef834a1d0a5f5c21d1d6d2f8e06180b117c52fa631c8ed497cf12541844be3872e0ff25e4cc4306fe2f8a40dc13f04f11d9623b900e8d3f175c1cc467f804a005c18685910611192e6be83351afd147e6e58f411b7d14761fe85058b2215ba218c025002e0c347948308873317d47de873283a70cac2b741a984aa374207bc0f7034f017c02c8bf300b6330c8418cd681ef0cac06180b101ee0cd419b81a71a0a342426d8400834f42ac3d4832b01ee0cc419b83352156016c0d484db0c06336406a9071179e0174670805b198a013c3ba87610f060c4c2188437062217d439980f9034e088474141a980b6340c6638cfb09be138466d907f03a60e5c1c581a9199e304c23584290e9d074e06180b107f906a606a83790732318c0a5864a81ef01645fc90ab0656426402c805d17d6016c5f280c3009e2fa40b484db17ee2fc484683b306660cb406e860301ee0c4c21884370352074c0d3807700fa01e45eb8bf517ce11a482c41d380b201745f580c10162088410c8bef1dc62fb20d3c16900da195433e8e95034d06a602c860300ba2fac5e481a901f21c1439985130a0a17d440d41a782d2074c128811504e60a7c0d040f98352069c33f40f780b201745f5805b17ca2f24027876510061a7c11082551d763b0475c801101ee03e418d851f0a3a42ba34fc05917921a7a857c5f50cfe1cca856c32b20c542ae263909aa1530cbc61b50a789d215fc28146c78d8e1cf2852c0c1016215bc2c98246821b0864027864f0caa417c3138e950a3e147407b80f9039619fc08687330bea1e0a851c0c3016210046bf50a189ce140284fc2211e0115162008d048a8315142e385409abf05a4626474f804a005c3a7464b806e0234325863f00c931e663c8d5f029a31fa63cc14f029231e22dec5c30b7a10e284ec65d022d426e1959099a0f6113a84bc05f00b6346c84ac12719ad424e2eb8614a12311a4260508f8b2a026c1d640f582de03d2609c0bf004238bc0a24bdb891a184a5eccbd917d22f5c0a58be697b32f645ed814d18252f660a7814917b1423602f805917f60ccc5f9508b88fa1342787c013000a3c3a844c05f00b601646078333181133d602f8059184a0ccc60f4bf180be2fc419a833b19e92fc602f805902232fcc1968bf0821b04440868e9ea10f164c3095085a0fa1daa841c1290ed51e267178788a103302c0928bf6a0ff049c0948cda981b016c02c8c0d184604945fc507d8f5206643cc507b817e030c261876b00b2016c83d8c0d1a3e04ac663507b84de41a283ccfbd0df541de15390758d661d7a839c491027e0572838c129025633126c7cd7f067a363a837d067061941b624d849d06111df63be90670ef541ae06080b104911dbe3be876f06261dd2834c76b0f4a04543c9506780be0174832c4f30a85418e06180b10801418600e81d88d7f190435f8335062a001c0334f5b82d63d6a82fc2190e85189631281cc82f705ec08e505d8922058a754cea90da93a360238e8c86470f34191505b816e3c8a82cc391058a0dba82bc1b703b1115e22b8134a0ab014c0bb8654a0a70b4c2e65051843a074a827c0fd0245413634c87110ae1412e38886f0a0930474135504780ba076c01480caa08b17642fa504385c641062748500a07f125c27147158afa128c81f85bf0b761c542b8503f894615f4125903c9f6311f47d8503389e640ca7d4c58509d23ea42b8503d88ea128c22c503b89d615c217fc5950136084a176c2ed05fe00ca7f3c28b1fcd1c8e38187229d333a6403450398b9e120480c50378dc610ea81ac485020a3ee2819c5610a2d40c60428081092211ba817d02f18e60dec636502f86fa0dfc6a2502d9faa1342815cfbd0d4138262e78e08a053384c30b50278dbe107a812c4832031408e24e83a8a043))) (q (ReplayFast.packedGroup 6 0x67606180c10162180c79e90a50802137c15a410b82d203c4085865f0cf606740d0814f053e3cf46484187898e05a406a80b1002e061c085865f0cf606740a38eff0139042e0858f4b0a3d07ae0b480d501e21a4c10c863b0c7e1974750872706260c447b041e989ba184a0d4c2af09ae1c043584187818602c47934119804a005c1cf86a6821705dc21a811881ef049c3b540cf819e0cec19e8dea819f376c19f8dde801f033c00790970ed5003e01b80cf00720cac02f805d00b604ac07b8187035207a4053816902d634a46a68d3306760cfc3498d411a9e18ec31e86031d4219643a7841d0216003c07981cb0c6e1e0a0f4c0cf006e04ac195805f00ba016c0f58da71a9a370434982190ec607a20f5c0cf006e04ac06a803904a61d020d4c1a904a6033c19f833b03d6061c01b812b01aa00e4195823d01e205a474b4253898e19e211ec05f00b6009400b8d411a9e180c83680628353061c07b80cf006e017c02e805b1b4e3534078906b053e0ac40d48edc83d7061c067803702561da20f4c16901e204ac06a8039009e18ec31e86410cba1b2432c867d0e4e042c0ce841d098e129483d8446830f03dc067803702560354058805f00b6005c0a3814f0292061c6a68ca51ad205a404e81f31d7a016c02f8d4d00ba369c6e086c70d263c0431d8dd10d1209d40f48dae830f00dc0a78147019e04ac06a805f065602c402e805b009e005c19d833f0a8a07ac6948c6f1a82353c04f809d073e180c1c881f300c6352c69986c700fa0ec4349863b0c861b2434a8187047907ae0108147017e00dc067833b067e15140a2814f00be0cac058805d002e07ac6448da11b52027c1c883a10ece184c06180bf0e9e144c2148e4d098611aa0f5c169006e03c405f81470042033c19d833f0a8a05140a7812b01aa00e402f832b009e0f4c5e58ca1194e180c3b3806319261b1c349871d1e0218ec31e825704a6326432e82750e4e322c03d81eb05be1b24206836509de0b023b3c025002e123c353c42b06110f4e06780371d7a0f4c36380b1002e027c04e8595017e00840a2848f02d20cec09580d500be0e442348dbb1bba184c38e84cb076a3c0412886a71b92333c3b343d38d8e02c400b809f013a165405f8021028a123c0b4812b01aa017c30987710d4e0ed41e983b107aa379c26e88128ee301ec03e8dad04ea3c046e746c780be0864110821d1b6a09d46d546a782d204ac06a8039009e3a9a2a2c149028e04ac06a805f0162017402d804f002e31e46b08d111aca027c0b4839f07220e846b38e3f00fa0ec46b1869304323a1a07bc32b018602c407b84008a3b3b8434940f781ee0cac25ac4df0a8903de067803702563d543b480bf028e008402f8037019e03dc63c81450916053c1958f4917c6328419e8ca709b6180c28e40f7828e02c400b809f092a0cac2a240cf80be016401b832b00b6302407880f7183e04940b481190cbe19ec06784b5187a137c36380d10d4d1b1e26f84c700b2017c02d8c0902d204940ce814f0d4f15145ef44b5898e016402f805b181205a407881250232197c33d86650d4e02fc0588021002e03740ce8147029e05245ef8c15013e02740a28f510b2a114c30984dd187e0ed425a46798996426a046c14f01190b7e03d81a50c4d0236068808c834f009400b849317cd03de02c805f006e016c60480f7024a307a07bc05900be069c06782df092611043c185db0cf2137461f8781095e03dc3bb82d71f2919e602c805f034e30f430986790ee20f6c3c046798af61e0c2ed85910f021dec3bf855d086313a471342df8656113416f86030c3a12542188bf28687053c33c41a780b2017c02d8c09006e307c09281a700b2017c62083430f0617f43c085530ab21df216fc7730656017c02c8025002e1dc418482df18650d0e02f8059085e31020d3c05900be307c2a4803700b2017c02d8c09024a0f4430181a706850d0628b85cb0859033e067803681ef15742fa86c70681033e02c805f00b63024195844f20f6418c61e8c1f024a132c3bc40378656030c05880f70802033c01b8be499cf030c060859e97f3017c02c8bf5983a30841968c1e97e7017c02c8bf1186630f419c8c4097e32ff461d832d18892f46309849f0a3903de067805f00b203dc5f9454589c22fe430940f7806e033c07b854508822f44282843517e92f465f88bd097f3030c058839d07f92fc62a2844101ee127c01b80cf19ce2fc4195851c8a8b033c01b80f700b601642a2832f17f2301a2a2c32b019e15142264ce789be2f92670c05b00b2301c662c32d18152ff619990a897e300dc067861309c22f9602c8bf117ed147630686110a3a138a5e8c0cf00b22fea086c10d1da9151602c860317f51416195805b00b2301c196832f1816303c26f84e10c06147430940cf8a8a033c2828bcf89c2137c3094505a15a033e282833b019e017c67e47ff84aa1c723a0cec300c91516282833d019e017c02d85451a9e420c6c3454581ee0cac30185450a3b030c058851c8a8b1844306849f09c6113a282c05f006e033c02d8d41210635f2217c55d0f01069e36287830e763b52067c335066203dc01b805b019e2fe46a240cf885e13840678495066e0cc401b85450c260cc401b8337034e04a46c18603019e0cac28245458656016c6a486030a0a184a219c2190e81) (q (ReplayFast.packedGroup 6 0x117a31ec6a11f261bac31e467b8bb213bc33d477d8aa22c5c3be8758979715448224bbf85ee40ca5ddc5511d052e0e099827896973a4458cc7210b512c462578b10962f177c30a4b11862637b2436c4092079204e2048f650fe339b420f47e5895e2e0a2fcc1050bf1100e2018ed48c7318e47394521862614822bcc4eb0af11e262ab869e8f073b3c7d9908a8f030be41d6477f8e221d6c30b477d8e6e3b523bdc51b0d3d1de60c982de8eef13a43b747759f4e140a3b9c57d17811dc62ba857d1ef91dbe2eb8e268ed31cd42fa4767832221b23b0cf710ae91b1e2ac86c68e9f064c0aa474783262bc23a0cbc70b0a2efa39cc5df0a411afe06c86be8e6301547f9472f82ee3d72316c0d90c59111e2bf8446885f176c217439587a20e5238ec33717f9115e0b984568d8f15fc821424b8afa092a362c54d162d034e0698f2c8d4f101c73544618816118234ac4751f091a4e06e87388483036c120468980ae1cc2269c47509a518de24886368a3f123428f41a78762069a085c17f0215023601e808c8cff1274847467d8afe3f920bdc0fb02f519ee2be903a8cf3152c7f6465f851639e232cc1850e8d192e029872e8c870dcc1b88411058a10b231ec5bf08bd18de09f846e8c6b0f2c7af462587ba133a2cdc07d0ffa37ec4054599846e0ada2a2c6351c21147e09f81ea8a3b06bc0ec450f9c4607f2282c22503bd13be7b88e72839f3c3c0e744dd8252427a26cc0d709833c3c31244b5834a4142206c4770819111e1728fe4886f10dc22385870b0a2d12223c437177a162c5a644378afa16042bf8b46886728b42c48b6e885f101c21e440d890a120c47e43098ab20c221fdc5ef06490f4e2c28fed0a0613a45a5439f8ab2154c2ae8bba872b0cd4067438d8bde13cc29e4365931a15444c3434581ce0922101c27d040639521a1c985061315744ed42c18a9615642ab8b18857b2c547f58b1084a706c40e341eb882211b20f4c4fb006507261618f1c834f0af41bd8366833b149c1914119836a3982085c3c7212103de2cc80c90b35018e11281da8073162c28040378b16389a007c05b00b203dc00781a7006e2ffc19580c30162100419a805b1a3900de0d3805b01ee003c01b832b00ba072401c8331066a0cdc09581e906f2046408590631a56355c639860300c6023428e8d3482170de4195805b00ba013c308860f091e304c0858395071a349c6a48c6d1a1e350c0ce8077076e10cc698410b89320cac02d810b0e9e355a08cc1e9065607ac08c839b021507ae19580c3016210041bc812b01aa0cd402d80c3017e0174027810b1a560e841c88e3f1aa234d403e83b7057e0864349863b0d6a1b241b3816d08a613046aa41e986560cdc19a805b018602c4012801707f6042c1b28d5683a712740b141c980b203dc02d81a7215a302c12987a8834f03dc00780370656069c0e483310072137c26d84e1098e016c06180b10c2612d45f18d191a8e31b406a812b02da3c1c1a141c9834e03dc0078bcf06562f8c28241a780b6016407b800f0656042c0e48c0b2112180c160800f01ee042c0e4805b00b2302c844832b034e184c2898e4c8393003c07b805b066a3474838876a8217016c6708331066a351207bc00f00be03dc0e983310216192c184800f03a60cc419a833701ee042c6f18603065601746d18037024e013c0f581c91b7a378485284d903d10c2600781d3006e049c195830882170cac06180b1021610020c3c4990859042e01b81d3024e1d840078337066203dc078832b0182017402784c709c2136c26f834501aa07246d281eb030e042a0e4c03703a6049c0e4800e868b01740278d811ad6360c0bb83bb086a06746218d6e83a703dc01b800f065601640e98125068a0e7c20684e109b6137c1e9440d81ee00dc0e9812517f10f4e6118c1d065e2f441e9439f868a0cac227434580b2180c1e9832f1839074e007832b03a60c26206844e83a703dc007805903a61e0c3018bf10eea136c21a8c39065e311a0e9c00f085e1dd421a8437073103de01b80f70612180c2a481d305ae0d14362873b1daa1f1a19ec4770812107a184c1d3001e00dc1cf833d024e0cac02c844706122f8c6104447818602c402c84dd08023082184c12706560c242158612861301640128017061a0c2433f84ef088e419c2fe844c89df180422884dd89c23082223c05d00b20f4c223851b182d111e3f881050f110f4e02c8c24867b003c19e83d3088210321e9c33d0bfa0cac0078025002e0f4a19ec32b089a1e0c195833d089d0e7e195839f098e113c1cf84c7006e0494007840d839241ea1cfc037024a003c1958025002e1de41cf85fd08820f4e837876e873f00dc092877906561e0c226833d867a003c3ba8301086a10dc3bd855b07310cf6007832b004a005c18484410eea1e0c21a84370623185470a8e7283a700dc0e981250ed50b06287856e83a7003c18882c1066a33d430183d307a2397c0e942c1801e0c44215839f05820c04309860103a70cd40e98cf485830cf416043d3802e0cac012830b0a2633d21cfc0c3004a0e3c1b8433d801e0cd467a800f004a0cac00b833d06cb144c185433d86220cac1808e4d1fdd0c46195874f066a33d216fcfd509ad0b0600782c10fca10d484d42c187b20f6c409425789b6130a11ec16901b61af20d0c2b10539) (ReplayFast.packedGroup 6 0x4264012907b09ee42b64c78fd5135913de18381c509ee128c23a90a90dfa133c1e88e550266400c37786db038a159419e82d71caa145c09d81390c2240640b1804306be17f416742f18b22395409d81c5060e13dc28b82f11c6142ae251847d0bae3dac37787591b52400a854c6ed200604cc72a4889944a2adc140902d0332222280cc1bf2031429625786eb08b5428e0cc902ca11706648454e2d850238b280cc26f060e00cc80c80c1053a09da84dcac7050228ca84cc0250891425e37786db067942465b182391451423e20584a11cc9423608c908984b609da7d5c27d1f5609e2841c5df16051c7e11c85aa8def1bdc38f4f0b9e161d7a83fc94320ef08e44b7506f835e150a7e3c7210e3e3a4470986150c3616e47e3506d8e421c7c7488e130aea3f1477550678bc61852831c3c706e13f6e11c8f6097973d447ed8bcaa0b304cc0ae44ef89de15ca829c1e304f935260cc82ae96433524590505184720aba72dce5b1ce541362048e1a96bf102470e4b21964211fc23a8b1e96432c8423c8b5ea09313cc7e64f939f2616042c18a1aa00710248015009a01216042c18a1ca0132cfc2c78a4a89ef13dc27a9008886710cc2be8583145d41162c485f6860b12742c8801f012e0c146115043878e130a813c4071a4d204e23b8812a03f15744255019a04e40227f9c3210a810c1e04080291c450096012830705e60c0424d81bf1fe517fe2e79018804b126c7ca849b004a407c24d85910bfe1d4234ec69d1c1537861b18de0a04f03040f84025804a126c80fc42d203e104c20a8e31038a02c480940258b22126c216844f203e172c20984150a2e0d641d180251c61404e0508162a01f0204041827aa01300cc7fdc13b1c453fce80f816302ba3fec09d80b100653fbe35086eb1dbe117c44a836311053fb65e3823914b9308e61183aa9fd7088c0f84f2f9d7a2cfc5d98a4b173a2b7c11c8f2e9fcb38941354e6984ee39a42e64fdd858a0dc27eac3630e293af675e85810b0615f45114fbd89d63f1c7f84faf9f5e2ea42c18a449f5f15f42c48a429dc33b842c1857d14bd3eb67d685810b0628927d6ca5d0b1e2d3a7d3c4a71872424a7d1c239158d083e3068049041e0ada72ec5d70aa239727c9ca430b1e2cda7c7c4a7158d3e1678382891e1f41dc30b4e2986c638a4775857103c60a242df827b02663872541cf8506c63c3c54185e31e3a2b227c2caaf17ca29ba2ffc42d0bfe3eb23b8c36308f21dc434c86a103c61c44709827705123baa7bec57d0b0629327b4c4af21253d867ee8ed49ebb0a247834f518aa216a27a5c5430a7e3d261e683209e83061413c4f2d8b222efa793cbe5051641da6f0c4750d421bac34c871109461a5481e81330b7e16ec2bb8e2b03c6378278ec4af0c293c3e54b8a890aea3bac2b881e3051216fc13d8d478266117a541c5751dd6078c1448d471505311e2058c469e0f17b4780c27704f2046409c813b20912a0e1458a8908c22a0a775c5710b72185a346c2390d1a3bac100468f8d1e1abc1534ee38d6e1aac15740e181c20d7a770cbc70b12297276ec47d08ea2d8276dc4a71d011ce618987389d7b3af45a6858f14b53b36240847f12053b0e37786e71cc93af62c3858914413ade37386ee9d2f3a5c2c4858514a13a5e5de858d14b53a1e23f8475166d247e2408475123d39b67098fae8e9f12043a74c138946304a59ac47f08ea2cd2735c28b1d9d39862f784fb0b99391625784a3171138fe71f8ba108f624aa71fc4750902248a712c11904ed379e2e585c91bcd0c0e24c83029a530a046944303812e0c0c1d64e2384fa09e411681f0955b11d423f8aac9bdb11d44604de783aa151a6f0c28904f52e062578b809bbf04cc13e4ddd9dae39ca6edc2d7085937462e790129b9f10b46e5c2d70cf9372614c8276967b2cf4483847f12552cf624384811685240659e847f090224026dfc48711852cf659e8487124936be24684111b5b01342164dab89461bbc3ac86951b5339fc6d3c1331f1d36961458e329b4740ec7498ff09b4317b42e64d8794ee11d453c4d818816289a6bece5b1da935be2bf8e25208135ae81d8e93162d35a62c686b69acf0b8c6b2d0410e1b409c3864d6385ca349a6b0c4091a4d355e1728f989aab175c14090189a970a0437a4d4988ee120c23e8b329a8f04cc13d4d3583c62f9a652cca50e1934ce25386149a633dc42b84d2b89ce17647664d2983320b7a3c1c4a70f05349e2e98fa29a330a247154d119f8a185a687c1150dc219a409640a38092028a682c2d120a533d62bf8cf499f70a4c13c4b45968a16342c58a20968b29442c78b4499eb160c2c08a1e83ff388c0ff409f8092027a670c1930e91333e1458a7899670a2c1544ca58dbe109a650c419028611b264bc4a72059324616583c506e1322e13b817d02893226274857f18e739142814c6f89d215fc8264c6d9966325c2d38cb69147064c0c788a2988f12bc22c4c3f8bc212bc7154c399f66133a611c377077a0eb23b3c76711d93076063829c982b12bc5c24c13894e2dda5ffc7170e0641025fec5db20312fe676a8bcb0aba270c5df898097bf0fcc0654025804a2f7a5f9c2890c312fc676d8e7297cf15fc7b44be58bc60a2c30b4be38272057a5efc0c306ed2f4616983768c7b1b7c38645b38c7a16cc2da85772096)))) (q (q (ReplayFast.packedGroup 6 0x2b34437840b0aee39941378a668aef178425186e50dd21bb43ae8edf1b4e1862264c3d7032e0634274896706c61b74264826f14d113262518025032e29846b58a4b04a2178c264849b02ba04cc34a86f10de61c443ae85771f8a1862264c865157e04cc2f581b887af292c56c818d8ba200940cb8a4b031a069e012819714c2292c264847509460f5c3278a2114720f740d3464f894611d438a836310a21d7c50c43d787ae1b2a264c4c9143611fc3ed44c98c9e11fc74384c916521784394464f8502193c35b86ab0fb10f5e09983d704f1134e1ee82de831b2ab45308e5d031a134c566880f034f069c26781330df639b413c44d38e2a0d8c4b3418d831a27fa0cbc0250556065a266c7210eae16ac150861a87af0a247ef41f589d216ac0fa87751c5108061b082390502174430586910402021c34c870b0cfa0b5c69a900485573a5c2be85830afe294a0cbc7550266292c01282ab1826065c5738ba5171a178476f86f30eba197c30c8f5d1539065e155802514961d540998c1307ae133423a84d30d9616c42da81971c3513366098a4111362ddc140823903321784785861487af304c56581a715a90aae3aa813314960aac76183d7099a28ec522885b1dbe11d40cc8ff6899b3b0c269860908ea21545198a430332178427484cd0c2a1d5c3ae87070e0213542d3850289a73b0c3ed81a710a6066443887570eba1bb4380900309a6289c1ef8443141d21c632f861b1eba27b23edcec310aa28cc3afc1990b5f178483c84d087af3b0c4fe81a713fd0aae2e887550266292c1eb87db08ea271c23a8281047213242d7888f099a06642f18a811e0e0a2430d9075055516be26485e10b5d16b67368f06899b11d430a875b0ebe18cc35985ad07be1334155828905163c1c6c3844314d516be11c847505021ca444e8edd0332110c2d78b0c8e5308e41408fc70c2a16b43af84cd0d664142264c239099216b439486b30fb11f6e14086b70d421d5c37586cb0fb6197c4388edf1c362a142dd8d191e0d21c6851889e8fb7128c2538b7c8d970a0435086eb0d6e1d5c35587d90d96193e11c82810d6e1d5c3558d490c9e223a3ecc2390502352473c43d787ae11d44b646cb9c3616ec30a464f8bc218521ebc3d71cba2b3c56c887108163b7c37786f30dce1d747328ecf1eba29a21ebce5d093a06340d38acd04de397453190670eae1c1c37690031c3621940f2c4051b9d069e2f08edf032f1bcc3ae8614831b39743ec8ac715ae21a43ed85e109d218543ab875d0e0e3a443808e290ae2134426781e5031a065c1eb867d0c9e1b2c0d345af8ab20f7c2d74d8788fa361a761c4a31e3d39e625184a7111d39762518f8e9c5b08e46e2477f8efe38a627485729c333fe47114dff892204fc7c384711e82410a1c9c491027e3eac7a0846f0726057a2d7cf0d0b5d10ce11c8dff08660a9a70bc55912c9352e2ac897c9a6b0f441d2486590ca2aea694c7030d1933d675b843a97f32b541408a4097bf0fac5ef4bbf9eca412c2b848f380be23ca409c1331dbd1b761b182e5067a204c36e81330e2234d413e4b6d85920c2a5a2c2e5204d298667a8b4490cb29844328ab90837102c20d41b99c4609f401681b8883712847618ede837300c420d81b895db1744644463d85ca0cf431e8508804b0094525c13f1ca9203e57683dd15651b7e2c18d4a8d5f385c739461f8dbe1cf47c044338c661aba178c5db1ed9083e07e811e804b0bc42c89099177e009410789cf1efa10ca27bc3611c3110ce2eb8f6b0e2e1d647de89cc85e300944df8025139e083c2eb802520123dac37787170eb238a44ca402585e2164484c8bbf041e009421989c5094642ac5b7877d16d910ce2c88bbf0866268c7d7859108fa13dc5fc87350e663a447098fbd138510ce2c88bbf05ee127425190ab086626b438a836107460f4472e89a885e3083c01282f1138a42ac4d542f1804a2c8410782f109ee39e47d389b089ef2d8c2eb889f1ce61cd4399873d0db21b8c3808b7d080e129c7dc843b060b049426842f1804a083c85590ac841f4264012820f060a2ed44078b670aca174c178827114962b7c1408f2f051609bc54a4305841e426427b82f70ea20c142c8861f13c913de10784f71756128c0128b71169e3b745e383dd21523e2227bc0251dba13dc5b08a431f262cdc2e9889d17520f74694827115ad13de84c8025094641ec4d5827109ed083e10789bf041e426471682f70ea20c142c8861f139138b61078e2d1391401611c8281200938b60128b21134609c44e38e2d1cf30f744c94e2d8ba625047c987710b5a1c847e386b7094e426a3b8c23912d9083e84c820f0ee20c144e985910ea20bdc30fc5650c3e40623b8c20f13a600944d282710ee1222614490290dad1dc64e889950ba640243b88943050225ba107c889041e1d4430f80250895083e01290b11c5a42c44449099041e128c23a871506c642a43ab906704da29d2107c4a31f5a11d45a8836310da35ac85486ef178a1d5c36d84a3067a0b5c819826d0c222a840b18e790512083a858c2711113426444482f70ea20c142c886230aca406672a8517027604e427a9018a15f0a048514889804a42bc4448e2d964e0d8c38a8b72911342bc2518e2d0ba642bc7d684a308ea1c541b188889c5b10242e98af114be38b45a850af8946) (q (ReplayFast.packedGroup 6 0x4cc1278a2703ea15642228af8849f1784257840b03573f6430a401584e20052079c13f04f20a5414b8636802b00941558753146a0944783828905320a6c31b896d002a2dec52184070502349c1718445161900562e884e90b5a1f2c3e68a330bc2101c30b87570db23a44396841f084238a417382dd01e606ac12780148b5b0a042d68b7d080e349c1718445161d28d601284971f420e4c15585d112da28d45218a8d17520a2c7ef4a35804a125c7d083930ea625644b685d1146a16ec203909b0516401a51ac025146a29143728445142128d61408d2705c6009422289808ea7009424b8fa10ba21d4c78382990536268c31bc307004a04fc7118e670046032c1b484b70c6d1d4e1c98a29157629dc140875317c928ae515847708f22c9a515cb6509062cea442cb7115de2d3c1408d628fb72dfc5a28b3a8dff10246c0469d8812102c5ae43f58a9607d21f6c3f507da032a1c8c4af110907968258e1c804b079401286fe831b126c208813f0a3e11c41e38390804b1f6c34e849b031a079401285d7182639cc3998e130c320a2413b8e7b02c528863928e24943f0a2c302467d8b9e2ff20c6c1e5031a00944ed46438ae2412c22e4391893610b40b083910c8507a627c81e8865f15fc3ab87590e0e1b9c80b832f0cf9221620586f5187e1bcc1448b8308b507960f28885139d28767308032910b22142bf84e90bae389c2ab81e513a128662578a3493ff11dc20489f1895e219221cc5d7027e124413c827d0512078c21c42ef85de10b24f4c5570edd226e026830b111f00c40e34885831a07944e948718bc2045432f886b9da210ea432c7350e661bb47098da908b521860f18e911c5118e62eb863890ab086c06f8e888dbf3b3c76c8758887339cc39a87331d22384c5f38e7f06c2127c237432f865e10e234ec4111bfd07963ed80250936395409f86df03ca09b442a8e5502660bc44dc84a305e211d4432840508b61a744ab48558bae39cc39986e30e6a1c1c4e2867d05ae256442089b1085a129c2028e6483cb1b7c72a813310aa128c24d82f1127e0bc423a89b90b1a07944b548558dbe395409f85d71ce61ccc7098d3313611b7e36f826d10aa3954099886090cb10b416b804d0cfa071c38281b11c86384c13b85d517e521860c6884d12c6106c4de46df90aa06344f2818d1caa04cc24d84a308ea1f644bc894d03cb174414086df0d2e1bcc38181e508b5216608e8ad10c0a0a247f248559caa04fc0c689c890a72b441408a3c90a32b6c1408a46901f0a7411a82310a81111e1728ca5088d1f6e0c6844a8fb316342bf8a5c8eeb129c5bf47558aae07d62c685d1191207d43aa87208ebf2ffc71447558e0e405a394c5d10de61bd4140894c834f17a408a8cf508b506360d3818d0dff00944e541a7834e06344e746e98afe17441008c6e8dcb15fc365c5591acd193e2cb8612834f09c40d346058bc2102c2578fd90c3116d60168ffa8b5b17447ef41a7949615fc2e8818d034e16d424d85ad0dd209bc30245b5834e292c0c686e50b6a04cc137896f0c9e28fc50e89ef146a0d8c25784611da6197a327c9bf0c9e0a042bf85d10dbe1a64379870b0cfa0b5c21684051c3a1b2c22d46e5834e292c0c686e904de1b92374ca3f143a1b7451546e5831a292c0d385ad0afe174430246cb895e2caa302cb2105021a8437c8e130dbe1bcc3728fdf15061d522d6c6051579069e0c6849d034e16d409d8139023a09bc2d641a7893a292c0c686cb04de39540d38133147e28ac4f78a3517ca102423b84af1fb1069e0c68a4b093a1b2c0d38e5502721ba413b81e30dfe1ca43aa8477199d1d561458a888e531ca45ba8a8911322e7c08a8239048a34ba394c47716aa12bc0cb46ff850215fc2e886990e2238a2374c4bb05120a7411a82270dd21bfc23b8b5516d212bc71646ff96ea2a2444c8b9f0ee2045469c46e9850215fc2e886a11c263f7c372ca97173e2e1c257865e8d972b4c5648abd08ee10242f084af0c2a1d5c3768691a0b2116a327c99508f226fa2d6c443048a250c2d689d1050215fc3468703202e15644c145ad94ca2b24570886b1c2e41dc08a85ac8c0b2b4c36e8aae8b6b126c0ae41978afe065a2d6c6031a6d0636138818c8aef3ed430c41a79f96047c0168e22832f38a4749861a831b0094525819714c2063459a81a7097616b43028c130c9e1a442da86cb11562e2c2bb8e6504de2a6a365c5b506c635ac81e8bd30de60dd416882d30eba17346d0865f0bd62a62348c0251496065c530818d166a069c2d686051826193c36586e88c9f2cb4442840b0aee39941378a708c0b2ddc609889b033240b426885b50dfe1b9c732826f151516b65728ab115aa0d8c38a8ae6834f0094525818d17f218140cb81a715ce0a0450f8a510dca21620d3c18d032e292c01281a715ca2ac47ea8ad487af3b3c15184d0831b0634012819714c20f5c32785d10d2216b4374828110b51ba625184750d6e37843ab88950cbe3b3c7ae88608b5b128c23a81990d960a043728a39081615dc73284d10b5a27c2372c19909460d8c51d84751fee37ea365c199094611d48164691894611d4348888310a2178420582811fde369c7154691894611d40cc90af1432102c2bb8e6509a227a42d6c5ad0df5193e525818d138d13261408df91fcd0f5e1eb84a30992) (ReplayFast.packedGroup 6 0x11e425783911d6e11620d3c13f08e103ce05a80b30539024e2748570802b00540128497060e395409c813f01e609c431082ab0c2609b40b18a210092071c01881b1036609dc144859707420b9c216843f0126127c2e481a717d1024e21f8289092e058c02481c70046165c78b82e70126127c2628e3d0796150410086190eae1c1c4f28455202e2c7416cc54f1789069e2a4854d0ab63d2c4c340f3802a03cc0d382ab004a125c21f8f1704be3b543b787350e6e139427484e70e0e142416b842d0b92104c780825b1e962ba45e18a5705021a3212fc55b0aae262a079c0f30029069e1c9801501e609bc4f283031caa04fc079826f004a0aac09c81330b6a125c21f8e4d02c601240508f19038e02d405b803103620c842ce830b04ee1504216828904be101416c832f08f2289455b8b51034e2bda197c4310c0a0d8c59842d995b6214452382d917590c0e012801501e609bc72a813f13920e4c30682ab092e138421f83031c9a3c640e38031036206cc13b828904be17347a58429065e0e8c1b084af1b462e42218c43108bd0e4e1c980151caa04fc01280f3027213141e583cf093e125c309859704de0aac21f8f1702c6025c1d08f19038e10b42a081b104ee0a244f2832f880a11545e28b1d172e17941978b1688ab0b0480b8ebf0c3510c639488588727009424b86130b2e0b9c0b142d985820b62079c025088209ca00ac431004a0e4c3108015092e184c2cb80f30bae26ac4e2847708123dac3778621092e05740b1813320160b9a1c8c4af072110e6204840716f910c621c839304da009424b86210c2615fc00a859708aa10c43278615091227ca327c57f0c9e2912218c45504da009431084310d1e11dc3aa89608d1f15fc547864f8aae16667418f6105121662218c455004a18842188615881211dc2ee8e7310ca074c24f82e6886317742bf8431138d1156136857f004a188422a8a2f13d6155c705873b0c661e2424f85a907a240fa22ac26d0afe11542448a7c88ab268c30a8e0b0e6a3a444d684e90afe1e2422a85708c2b1d544d64439887200522dec479131d16b62f7853e87270aac00a8a4b07250fd65b1847916490e4e1c983f508ee271c23b848913890fd62d683f5129616b42e88d5487eb155c2e883f48b5b25dc2ab848915ae3b542048865095e2b32266c49f080e398a218c55708610e4e4d584e9072613345148a2f0aae1e2476a84551a61133626689ad0aae3f6a266cac30913155c3bb43938ba20e4c51789fb0aae0fd68108e8305423d821c9c5d11aaa1d5456143918816398a173c4970c260e7481f42dd8e0e2c620d5c5e305160b720d3c559047207d41c985aa802b009400a8a61034e06ac0fec621092e193a0d5c1ab149628ac0fe869d0ba20b9c36e888514b90b9e5128b31156e0a041fa41fd90a21f6a0d5c5d116ba28c45628281035628ac1c88b6483572dc45ae85e1027e09e413e828903c61dfa0d3c025092e165c7d04015802a07f40798025092e06ac5b88b95175612bc13688af034e2a7a0d5c1fd004a18843ec84890d3a0b9c5cb8b5d08ee1b2c58483f1207e127c23b826d1caa080409981aa85cf12bc2f087d904da133423b82e6899b223453f811506cd12260798b6516fe101c012862104da2284548811506ce127c81f83f108990d9e2f0886b0c29069e23b840720b2069a0fec7d90ba20d9c5b88a5d172a2bbc14083f503fa2eaa1fac477072107f67f68a5d05021f640128497027e09e413e828903c6057c043868f03f90d9e3ec85d1004a125c4d78a4b139211dc1b38af114be0fd45cb436788ee0d9c2f082e686cf28f456888530dd10b7611c8f0e840317842f18a86802b09c400a82ab040211dc4d58477004a26b427484770ba20b742ac83930b5616a41b386ff144e178425786150eae1d64383872d0dce410419685bc86cf0d9c11c8ab887273f1c22a906c86cf1784257840b065e185216ec477088a2a8c57c8a0d095e08e47e38d4b0b550b6669490168403009424b8fa10402005415589c5004a125c7d0820105b2271c012844505ba0b8c36385590ebe1c1438381e31c261c8413b85ab0512185c2f08fa314650b763048aa715fe28442f082391e4e3e1453542d986f2131c0a3848916a62aec5b186b52122111457d85590b561c847e3906d0e0e12c482082d906cd080609f839304f206e614c829b0c6d00561388015055608042e880250b5a06e42ea844505ba296c5038a151472156417184af07223e6426642dd881217443e587cd05c604cc20f888904f106e62e885ad0812114c0dc81330ea61f3450a82dd14711f3620485d10f960b8c6b0841f05021b5c8528acc8f972aa41fa8b048ea7111401245ad958228b41fa8b5885bb12bc17187f108b5080601282ab002a0b7410087530baa17ac22285ad05ce28ea2d6c4090ba216b41718d611aca0a042a78aea8ea70094155801504020b7422981b9026611143a98a3b14121814144828b1e0e27ca3a9c5d10b5a0b8c6b0828112ed16b65558b0707eb0a041c8420185ba102401286cb040217542f582e707ea111450743f587ea1114581420185ba102436584e908a6009424b81b9026611145df824f154a080450742dd8ba20b74703839116b50b7616e85d50bd60b9c51383f516ad0b9e257824f0c2a04cc3ab886104f90b7622980250372))) (q (q (ReplayFast.packedGroup 6 0x1c660b48c508d73379c730401182ea18fc0298b95043e315431d86b90012004436482210436314c62b8e5317ae3ffc28c85390e323172329c17500a62e5409480070e4e18ec31f86b90cba045c0088c670ca631741d98719043e146457d4727972a1c9c62d82c900ce0cac19a833f18ba31942968324800f05d40038003022e19947fe86c30a321c645ab4bbf98b205ae0b58c50975b08d45bf81a08c5f08a43174bab81d202b25cac0dd18a12e46195835d06ae31947478c5a85973bdc62a419d877631741dc8c6718be0b2c0ce44dd89ba31425c5cbd7170f04a46284b83892610b218cc43506312dfe7778c6696ef09440ec4b75879a0ca20e7c3370a36073a5b8c33501b12da61198c6696cb05a40b58b5d989a099c62c4b5798ba2d5629c8c6696a717146334659856219625a7c12902452d2e21a8122968b0d2c6304b3b80b2039c065421f80f6087c75d4b3585923f42596c05d00ca00d601a81af007600cc1648c5a965709846264b2981f63b92590c32d18b6011c19580728247048c6264b1989363e5206cc0d900d12c3e06f85a707d12c3603d8bee9613315413a8c4e82cb05940b68f4518c52c1e7288bd6960b036c628452f88d2393a0c1c16d18a10186630851904322c0c3738061046e19341d983b518ba319c631805f18a203b471e8c590ffe31340c1852e960700040058e988a5f14bc581811d01fa3f32581d04f0a69059e627816718a12bee7ff8c5495f331440b38fcb189d2bde24e83a295df3f8467c4aeb95d634041bf8c6095d70e0c1bd8c5e87cf0364754837b07cd06a6141848103512ba60a082788ef30a0c3bc4ae784fa05f413b4adb95c22b6a572c47d090222f2570cae10332064445b4ae192de063c4614adb908620dc0c9881e95ab178484148d385020a0c4694ad1866a0cb461d4acf81ce02b2566c5db0809134e23f84d295970f7426b46f58b222b2a0aac6f50ce60552565c49906021e22564c5d320552b162458612958716547174abf8b123f7a067c549066e033a55ec40b08b5153663c854c8ef312043bc4abb9d720c5a344c6891e12115a55cc5910a2d2ade2c084870d6d2ac61d683a905ae0d847d44aad955a2abe0f78276955b00cc0a18278923f247c493847b17392aae2be85fe95530a1424086b6954f07b413b4aa58b0a3fa2551c13f19f52a762f7826a8c8716041b184790c851196168846506ed2a6e7cc8768953307bc13e4a97803a3bea548c281054d05fe0bf8f408a43154c2904a8d80a22a3206bc0d701b6037c6104a8d80a6015c604486b880e178476784a710d52a2e0248fa49513102c8084a83879e3b1a540c49b085929fe10c851b002505362e984850d6d052653f814d029231f253fcc77029e35722a6cc5d19ae052c66641df83be276c4f3854b13c1077e0ef89d90aa227520efc54d0aae277a0dbc1df03b6098c0db4a7d80560c2a535cd09086a33fa1c5c38b14d529de2298144942716242c28a1294e302cc06383fc94d70ef47ee446b86c211aa533c01b14cd29a675782769423060c090475f94221d7c5f64a67805e0c2a121c1690486045a037c04700dd29960748f46845706d411581d894c714740228867816a38ea3a1c3c505960ca2009cf63062e003600680130e8520ae25388670332064c415486790ce06444744a5f890a17fa52ec4a11f390f9e1d883e694b7155c2c28a538ba217dc2dc8c7294a30a0c6594a4b89320eb242ac3b502f22152523c179051a290a33ccff11d7e19e2521c0df076a3a22520c4e90e16140a51ccb4b0ae128d602682c490db21b47c04a3380b609e407d803289b3086426c4a2b8b0e266a514c1ed0049289e0288ef494430edc15f83148c8f05dc778408d811a191c3254a11825604a465e41eb891a07aa507c0d700d128363018d20940f016c6068a0719b604a46634a07824e04ac68f46318bc218c4767440f88fe1ada078c0f1081e10ea312c47f0c4922be1988de2914311f46ee488d824e04946124889a00217d2442c4831cb121b639a86d91cb1117e279805f00ba117a432c2fb2065193e29c864e8e9f0a0c3a7445581361152049c57f0125069e24881a690c315fc71448598c4240fa429c57f208110c6248843090a3014c75543a782d63d5a1d2c3a70c220e92393c33b0076019a35fc1290d7e0cd433087270022000c7a947f18ba235a230cc4cf1f6618623edc4790d2d1f666c6837d1b111f360c9848109a11f2e3e58bc70b0e2d3a3e5c57d0b022d423c4c07f010a0eaa3bac5c902011d7e095812518051d5629b85cc8a8717bc2a1467d88fe19f23a9ce450eea2e823a5c033027609e2394c4a310c91bfe84b886c8ddf0c041d646e985e6104c21646e78102020c13e42df8b1e0f6423f82de858b021416246dd82760582218c13d0861034e0238072807f192401f80d2858b0b140194137826e057207ac43501e91b2e2e7902086d70dac1d146b5985a36f41988dc08d5f03f42e6404b80961d2a347c2f113851a36007879c8c9f08cc0ed46158bae1aba188c5d70621181602a8c428bd316ec20f45b58136408a270c4a7094626c2244c4971f4108062eb820088bf157c2f5854288ab12747a7436586ca262a048c09102bd10c620c846c880b173c8124393852a3cd2197c4971ecd0c1e7ba82768607351460383351a810b9e2f4840b06c6) (ReplayFast.packedGroup 6 0xad42ca824682170ff424a840081eb00845ab40a58dce017c5bf8bdf192101b61dd8c5d069a0672031c0eb0c5d01561d78b7f04ad009e119823518a61ffc62c402196fe009c010802f00aa31340528c5d00c6313c03683af07760edc1d98c6718c6317c630846906de042c62883ed07e208cc114823518a6315c62c8bab0ffe2f5a036c063189e0154626821501de00840138b7f00da318c07a83c118ce05bc1e780cb0462318478a80e918a2315c5eb8129047908c662883c118ce05bc0368c63046203d41de8c53014a317402a8c4d00a6085400d81690d7e3aec5eb8eb906350f061e08c6701ea0ef46298055189a08540778235045e316462a817504aa3c421e0cb05078103d60368c6301ea2c1411883c198ae07461148c6681eb0154626871903a231640368c6307820ef46298063189e085458680f4878314645a941d1814a317402a8c4d077a314c029821504aa319c0b78ebb0c7e1a140e8851b062631942298b0683a308541de81d118a50ef65b48c6700c6313c07f802d0ea908c6010802716fe03345ca80cb0782318207ac27518a901b607a8c53005a08c41de8b0518ae0894036851903b50ef60528c5d01de0154626823102ee10d410a8ec102de319a118c0f518a6094401681d996d2076207acc6701ea05be0318c4f005e05ba07ac0f518ae08a42d08055189a05dc0528c5d086a08540778ec104a209545d68c5881eb01546268177014a3174029821500362c1407a8bd718a208c432b86c306372e44039423180f631540318c4f014a317402a8c4d01de09d462c82550c8e08b63528f5a81eb2c140318c4f005e319c07a816f80fa317c1e4814306ed03d602a8c4d042a05dc0528c5d086a03bc5c386bc801b3d8c006831a80c7018c62b8b05045a319c0998ef704f9018e633806318a60154626816f00f2029462e821501de00840138b7f0452168411680cb167603ac5eb8c5118c204a41d980f510a2318c12882550cb23162116cc6700aa31340b78079014a31740298215075e0f241e783c30cae317c6318c610d860afc21a8bf3062907762e28c6282e33bf462f406d814a317402a8c4d01de00840138b7f019a2e540658c6107820ef4631872f18bd018e016806d02e22c140318c5682e304cc036822d005a1194118822518b2315c0ee817088cb01b45e9422d814a317402a8021004e2dfc1d783bb18ce318c11980cb02021064774406d80da31940d0c52918cd05c602a8c4d00f2014c1d38c5080db04cc0528c5d00aa3134010802716fe15240b882330b4201b41d783b3019631845f780e918a218ec5eb865d0e8a094428e406d80aa0294099854902e208cc2d08531189a05bc03c8c5d00a60854077802d16fe01b4330866b0c8e318c1e784c508323f340ec41718eea14f42e5810082cf03fc29940a580aa313438c8055189a02942958c5304aa31640b881670a32094410a8b7f045a11940d08c5688cb11945eb817102ce146410a802f160a319c1e6832106562c0c326422d844e08b462b8c55160a2c32295cb5502cd11961a8801b00e5088e1a8807282e30ebc0b88c610762119462f4171805e0ebc3374167805e1c9a052c457005e0c8411186610c820d445eb80a518a6059c62b8349069e05c462d446580aa0ed4631852f08ca04020b3c02d044a19b2052c35117ae088c33086410cc63a5419582150a561cac62b80a502cd1cae195821508a7114c034452b941e114e00281ca84470154626871900aa3134077811706a22e2a0b3c055189a014c10a802f0a560894113822318a6316462a817500f6114c75d8b9502cd19be1a583208a570154626821501de00bc010802716fe032c3958b3b019a31845eb8c51025205a408b88510cc201e40008641189e019c07f832b067e14ac632466d98ce14e40ed466b805a2dda29acc5102523a72229c6851d6a12d20eec25103b905c67ac8c6482cf2d14190413584aa072a02ac02f18ce05c402a8b7518b901562298c670466314c02a822f18aa3a2c1288bf880ab114c633823318a6015407d8c4f0452315c5828167019201e410a80ef005e1a0c342866b026a3aea0b8c45318ce08cc629822f18aa06941148c57160a08d462c80c901f6313c07e82150a3214d462e81710cde07320b3c0fb02cd114e63384530b3914ee62e8457879a319a229c53b18a6114c1d7805501f6313c03c821501de319c1e783c918c6317c0b9806d0cda115a229c5a118cd05c60b8821501de00bc5868135826a0edc229837718bd1686010802716fe03345ca80cb0786318229dc2610b4114ce299853b0b992fe65bf812097df31840748c5117ae04a419b806a97a700b40ed45a1805a076210ac21518cd099e5fc811a842b2f4c10a80ef005a16841e183cd079e0f246308c5d18c6317c5f781e104a22fcc1338c4d086a191c5fcce471441099e0168bd3042a2fbc0f080fb04ce09e25f9c33516422f5a5f7c5a1079a31741e48c5f057e0f3c63183c318c22f4c05580ef0a3214a46328333062e1aec33584570d1203fc62745a1842a2f4c01685a10eab076c344c5310ea916860178bd3042a03bc5bf80fd083203fc6268377189e317c2d085190a72317434484c518c52fb67af8c5c97a7314c101c21d18aa086462b822118b209d41014bc582f22be412e8c5896af2dfc08e4afb823a3132393cb7518cd)) (q (ReplayFast.packedGroup 6 0x18fc28c8f59068e316a02acc67008e317402f83bf16fe1b9c0658235177d009e07a8c4d008e317402f803500262f5c5bf8c6700aa318c1da83b918c2317c758802718a101560238c5d0c6a316c030805518c101860098bd70152011c62e803500c6314c1d8833b18be01843a1404780de3184023816518a1011e0378c61006a018c629821900262f5c58280710a32319c006804707760852038cc6700de318401a806318a6004c5eb800d0a360cdc3da84d90c520852037c30f006a018c629821900262f5c5828b7f00e20cd41d98c67098214640378c55010608bc065805b189a039c3b180510d923aec51386510c761a14002806b022a072a073c17502463162037c06318a6004c5eb803504320ecc582833509821464633830f00e200840378c59046a039c0918c4d1e760204627817304c5048e0bb81dc81cf018c62981a500f60ecc0098bd7066a00d410c8b0500a200845bf86c91d76194431d868500d6072c08a8afa80df018c62981a500f60ecc0098bd7006a0864582805100422dfc0b58ebb0d0a09240e5406396d2018c630805d16fe1b9c06583c318cd018e02e801317ae2dfc0318c650dce0cfc065806f08ae317463381af079e0f240f08c6318be094411e8b2b086a099c51080030d8619145b8406f80262f5c632833f006a169c0378c5d063e262a037c51900262f5c19f80350b4e319c1e783c918c6317c77e8eb90daa1a4c628406383423fd201ac01317ae315c01a8c6500de018c62982250a5a05b2036c12318b1018e62b806f00be2dfc03184571d5d018e0738c61172a315c037805f00c600d4632801317ae01445bf8c5500f608745f58e9503a201b406583af079619546318bc520aa3132036c06d0f6d039e0c18c5680df00d4073817118ba018c5bf8c61043e317c0378c5501063abc7818c530482016c626801317ae1c643168221044501be62e806300262f5c630821f18be3bf43608e9500de05bc629821d096a073c316825115f231320b7c171006a31945bf816f18cd087e630821f00dd0926128812384aa048a120cb7f20d63aba10fc17116fe02147818c5318ba018c63382290196016c62682cb039f0ecc0098bd7172a01441588c59177e095410f8685096905c662e80c904920ebc031803500262f5c0e78c5318a2035463383cf079205c46318c5f1d7201f43988223856231620b8c01317ae00341e4817118c1073e01a8c6503423ff2085c10b18a1060e01a80e7801a319a037cf1318cd018e28c80f718cd00d601a851900c63ff46294063806a1b9c5bf851b18ce317411488f2806b00d402d8c4d00262f5c5c3876a806b00d46334047866e130201ac6e700262f5c5bf8063045231840658b95067e0ebc1e683c918ba317c77e86c10d863a5432280351ffa011c629403596fe1b9c0318c6100262f5c1e48c5f079a317477e86c30c8a1b0474a83af067e2e540238c530a6e03640098bd7004200d2023c01317ae00845bf81cf00d609445a78c50802709a428c8013008e01bc62b4047862a004c1348519044631746338e5118ca1b9c02c8b7f07660ccc2d382410466032c1e4818318be1b5415f8aba8027004c6298e5118ca039c62b80e918c2088c62e8333076609a428c8059004209fc58786d51d720c5c12b82bf18b6317c02381af058909fe0748c61016e31445bf84c70996130c6314013844631747288c6501d2318419983b301ce315c06682690a32314410c8013056909a61118c5d1ca23194628831b18a6146c13f80cd01ce03a462b8c61056a08641d98333002709a46af801284ff088c62e8e5118ca0c6c629851b18ce1b9c628805916fe0d341208c5700c608a413f8c610196317c1d98333079e0afc6318317097e1a4a120cc530446319c373805916fe090406583c300e23182120ce5118ca088c62e851b18ce3144117823518aa31645f58e4b04810d361118c5d1ca2319418d8c530a3601bc62b85a7062901be1118c5d18ce394463286e718a201645bf8063045209fc63080cb18be2e541d98333079e0afc631831709963ae436a83e500de3f8218dcc6704663fd2111c04504450c565328c60856b08641d983330a362c3c36a8eb90d0a3b9a13fc3c904522cea134cc510042132c131cee518c5095e1d9832d1c09060e62883b3079e318c7288b2109962c3c632407198ba314c10c8057172a0ebc05b802116fe319c1e483cf18be318c03e82bf17e6060c00986550d923aec28d8e950c763ae4632831516960944229807117ad08f60bb817916b905b622b816d16fe411a118c3cb0c6a08c47e48c5b06521d0c1a7803b0056317c632823d18ae169c1f3423d96fe05b4781423186560cfc632852d1f91067662b825b18b20674040827e833b06745b28251160a00847ad86a30d0e18fc7568b2d04d231320cec129165505b62828c5101d63184085c25104c2096c1318c4d0ca63162030c3d1160a0182036c52718cd003600680e917ae042c62b8c65078605b46298219160a067428c852718ba0d64301856f00da1304198851318b501b6036821580aa318a0cec00d07863c8a0b6c0b51d6500361e18c6516fe06740858c57043231946288b05078600845bf83590c0610042b684db0a32149c6318c5d00da05b4006843515f50676629816f846614a4823410b98ca0f0c075822906b20ff408580eb1e7a) (ReplayFast.packedGroup 6 0x119614582830e910ec61d983b11bd1116e022845a88bb279c4a6823912f1116e43381da823705a43258a6b023509861308a6288b311fc6df4457975e129c5c643bd877a24142408b4088a715841c6444788320402200c0b3018e10021c0c38106f615c2219ce0b1c2a2f92201c487090623e21fec487110107de6d88cb103ee370a1f6c2e9061d0f9e3a784811f190556141815487cb0f945a4858f14a90f962c6858b14490f3e2c282308033006453e43c987be1de21bec37d07621a021e2c48119c10f0608081e8877b11fc2438928877333744468d20876f36442d38d74875f265c2c2899c87532edc3a38932874f162438f42498b1609220b8c55302e104d6110813486330eec18c439f8bc234ca199c33315a10e462be8572870f11e4544401589fe00521b7c5951ce10dae1028e7a85df1264177434d87923bda1a4c48d1ef10d1e2bf877e867f0a0421943378b9e182a193c57d1dd5036e06d83a6864717841c8431b8b1618f218ac483088d0c3e247836a85bb11fc1c342d985860b3421642d395fe129c58541c99c8207241d442cb892a16441f882c185ee0e8a15fc47f05ca2a6a15ec4031d010ad6267845907a20d8457b41a9832606a213fc47f159509a624f851e84cf2b0c0124225894e08920cdced71c210426240823081e3101c2ed847d1ce6228439a87330e7a1b6437187011f72396421d80f1099e01040b481250212037432d819a844b064c112416b8b0e05aa131c5d31f05095620486908493120c6ab40e78ba6039a120c105111108f614285890d2d08c61418696845b121408285451f71089632f907514a1088e0448156843f10446d78ef2843b15f47b042178ba2174c57e42158b1e2aa2101c58505ba214a053c479014d07fe09f8e2283cb0d8c0f2857083c3126c0b141dd890638aa0ecc13f0989074614282831401073e61b837d186907368178d42836b0b3c19041a59f9e28720d0cc8506fe360a0cec2cf0649060e20c84171c6105de23a84a31fee116a0b9c1730a96154c4c24173930e15644ea41718a9e2762003c007073e05c42ad8555177105c61cf8bc109fe0e7c16c416f805a006c0e3416d808a01ca0b5c3dd0b51059616983748247271427489c0822f0b9401c410b8c1e0eb207ac5bb090a3e0a073c48501cd03ae11c8a9081cf04147c140d987e238e2055cb79094e2e6a054cd591892049c68540a786c6092c22e40a58b0a152c27385a90e461402038c4110bae10b416b8d6e80df0a142c78089090e07fa036c1f3004901ae20589f080cf12bc188406585ae0d8422a40638b922a0416b850880c30d4c5404055880e0b94241841e80a305fc821404785ea113a013c2810fe100862ca80248027039404e40118b2a16d2006c3b502f21b22004c60f02c5001e15e86c505822c72001c00304a2011c0108c52800703d4626801317ae31440948003004e03340038c5701da085c10d800918ce315462c8c5d001a0cdc03582750c761d346274007800e31640238ea518a5001e01380eb18c2011c62980f5189a004c5eb8c510252000c05580a7019a001c63380650c76004484e40478406000a004c0030436316410b8c5518ce0864629825b1bf9000e0018013008e009c076805118be002462e80b5014a3902028c3b90429011e0288003015203d46268027019a004c5eb80eb18c2314463383b5008e04a46318c530cb2427c62c4051800602a407a8c4d004e03340098bd704a2014429a8c5280a3002462e802700262f5c0238c6101d631440ce81b50c9e319a023c00918ba004c5eb83b518c6319c29c823080130ecc1dd821518c1000e07a8c4d00262f5c5c380f5189a1c64004804718a6015407a8c4d004e03340098bd700a23a9c001885104a20082023c0f5189a004c5eb8b87001203d462680550e32011c62b80f5189a009c06680b700262f5c02886c91d763a9c302863b0d0a001403581cd06560c4c28c832718b9011e004804700ab01ec03c8b08808f03d4626802718a205a40758c61019a02dc0098bd700a21b24753863b007601ac62d833517d9002607a8c4d004e03340098bd718b205d462881290012427c6294009801200860d781d88013316401380b10042011c629805500f601f462a8c5f036a002451a8c5a80130154004800104a203d46268175004e03340098bd700c2315c0758c6118a20cec0948e9b00cd018602a800904a203d4626817500262f5c6288129045a045a02ac25100aa009c066801317ae014463080eb18a20e9c62b40558026009c1e880ed0026042c5eb404781ea313462c8175004e033400984dd17ad009e01380f50e32313201ac2c30641009e02a8c61004e011c62e805f006a018c629821900262f5c582802116fe01c462a806f18b600ec19d8061144e18ec03e800b1d42317c0e583c504a23f4c036406f80e231540418027008e317402f803500c6314c10c801317ae2c140288b7f058601bc75d807d18be0f14065822f18cd01be0238c5d00de0c84023853a80e301546308027008e317401a806318a608640098bd7160a014403d8b0d1d76146431f806118b60b0c037832318cd01be0098bd700aa318431f806118b6011c1a48c5c80c300ec19d80d880ab009c0238c5d00be00d40318c530432004c5eb8b0500a22dfc1df8c67001a1b9c065822f18aa01ec02a8ebb161a))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc3d08001000a049418a83b70d1a002c02d87350db20ec406080bf080e1d947dc842309060b5c3d3879f07e219fc31b40058d1a002c21f87a100021e940878115076e176c18a879900b61cfc359873d0cce1cd436c8733000a173c00784070076041c3d9806101f204d4341862b009e04d402e868280c30c5400087b30f32003c1db800500b61ccc39a86d90e7a199c39f86b30f4a045401d8107080e043c2ed85cf009e0ab410c80f903961a0c315805d8e5a13b43b186268077176c09885cf06ae3ee420382210c1203e421181cb055e00ec750863b141d016e7398e110bb21fea005c05b0f321ea40cc80bf00020edc2f983b10d1a030c22580610f4a0174208800a80b71e643d4819900020edc3d28e110e7a1c0402e843500b6135202ec05f00b2425460f405b876e1ea43cc8199076217cc3d28e110e7e1acc0008113017e112c24d815d000a1a3400780c300b20ecc21a819b140e182425e8467055e10b406b835514fe223466e400b897a10d4503400580020014094805d00b20c546738c26800b000402e8005024e3342002c05d00b2305a000c05d00b601640008c01000a04ac65d400580ba016c6898001862a1ecc1db868d00be016c02c85d91ce61cf433383bd00023024097851b1822303c1ac83551816301c1d9804105761a343cc81990f5210fc0c58195076e39cc39985cf0162016c02c804f0ec61e943d08f130206101c3af80f904323a7a000c799077a06640c58195025600041db83e907761dea000c7a900023d541d840018f521a3421f83b70f321764739873f0d661cd436c800b0002001401d8069044208641538609084e1e82034c3b70be6013c75d86850632072a005c3b70f32003c034863b1d42082c513800b0866072a105c0c100b608641058cbc87d3017c02d8cc2877b0c5406180c100b6167c69143b7862a1ecc3e3868d088a110c842805f00ba016c225826f20d2344c68d851b14190ec63c283b10d1a0edc3d484450ed61e943e3822d0f410ede3cc805b098e064c225826f20d21dac3d0810519710ec6346843f0f52110c3b587a520fa1f1c3c28481094e066a18ac00f0f3a1ee41d8831508be1eba1d8c79907621d5c18a826f17ca1e4a18ac3150f8d0ec62bf85d100be003c18a83b100b21c1c36c8e9110c2078c1db87a9088a10fc40187f700aa1fbc1f88dcb06bd0ede18a83b70d6e11f43e384430f410ede26383150f320a0c3d287c70f0a41ec13e84a1027e1e9a18ac5f3062a18521d8c7c70ac61e721d4c7b30ac21e721cac51b1ba90e061458782857f162c15f437d890a396212ac47704a90d5e70887350e7e1b643598e7d1f710d0e14486148683101c08a9036866715f42d4431984a209ca18ac28900ba016c54e82728613139c2a58500854b104417a818684bf104470741cd8bb617743e941a1823631144578dea82370e541998c40823316441808499068103be17b8ab8819b0e042d440af923612bc489408f811e097c1a189d8811f279c184898c811700f40b6405380ee01f463d403d835e116c01e826d14c500f60d7835706ba394c05783d11d4a14640e6832b008a0164807827704f208ac099816704a217bc1378e3b008602cc05b80cd02320e9408d838d0a7a0ec478c84e509f207a40f9874b155a03bc0458437098a014c2eb8e730e6a1c1c376803d087e0ef42ff808f08ae2ef45c68ba5070e2d1a047c3150506232a01ec4370896131c1f486d50da63ae432481a10a0e023c12b803d193106865de8ba516d62d7c5a3405387a217bc29e85cb074a094428c805306f9022e115838d1e3217bc29e84f9155a1314045411b8bde14c434483af1c06383c7aa844a81170f441d2822b0bde094428c832b035e0e3429e8f1909f207a40f9874b155a03bc1d4843f133e014c4588b7317822f1c152893280a70ec4029808b023606846c5411b823619943618319194e11a46e9408b87a2169c1db8ceb011631b2029cdc51b2a37dc0298dd887530f441d2875307522d0c5da8bb7014e2e821d4c99f07a20f741d487d91905114e03d807700fa32321e0c49f06210c56121876e854b041418a42438aae25da0d2c5f3089503a6701842c815f011471d80e9019a02dc05980af035e0d5c1ae8a6304de09b42f782510086394c7528519039a01641a883c10896380c540842d209217340d28689091a3c640778d9104862f4426281f310560a940458cae878317bc0d784c71eaa090c2988689075e383c13c42438bde094429e845303d23c6407781f31b22090c68342a599fa340c3978d00848704940458243193a0a9464a43af8b9a098620c8417006507361308a6304de298c75280451c7602d47fa80e9016e02bc0218e5306ae06bc02c8119074a05d40e68e0306fa267a0e6c3570086011471d80e900b2394c53180af016a02dc7fa8ea5039a06bc08c8175074a02cc4cf837d01fe00cc20b844b1eaa05121bec5ef0b9a41242728997075e27a44ce411986fa04641b88f2d1e321654109437d85a23f3a0b3c31d02ce00ca0e6c0451c763d3402c80451c7602bc05a8ff514c6073472885ef1e3507362e583c082eb40bc0e68c710706354206dc59501b1014e2d382a512ed00f6029803d18fe324c651807d01b500f60ba805308d235c466b8d85043600f41be446980ee014c06d808b19c9046608c8aad06ed) (q (ReplayFast.packedGroup 6 0x13742eb82ed062215444e18067136d0c464dd8067138d0bb627681c506ca06fc17681c30dce122c0c18f670a0a39cc39a8e91063e154421a88c70622127c218431f93be1364188903b093e11aa0b3c8cb0aa2231a01ec517031606942f9844d0dce152418f81d50a2a00f40e181c502ce395201ec1d7071a00f41f7859c8a53173c4a589ad1376267424181610d2e0a047e189768a2f062c27985ef0dce06fc0e283550a2e268403389a28a2f062c2948549038a06fc79685ef0dce13cc1aa851705ae187c19e89b1110a264a295c483167114a62f7818b0a9206fc37384f3038a0d5428b82d70a5615744be89810a5225fa295c9c7135a26ec294c47710d913764d4855113590c7e27985ef20ca14fc18f84dc8a4f407c41c4521931e121c45e43bf890622ea0d2c3bf06ca062c2e786e70a92069417d81c3037e07140e685d704da39cc08c800500022a0439a8ebd0c2211cc35b85170e26171c70c85510266273434789b68a0b14144bb4507908e154442545058aa225ca276c9e30aa2277226fc4df0aa2273423e89a889bf274423e89ac89b338044a544d79786160c52c436589ae17cc1b244d78aba15544ef43bf831615242f784f309b2062c1df84d7034a152427982fb0bde0d7c18f84df09ba14fa26fc18b034a13cc37381d5038a08fa26ec5ef1dde3b1c02c8a9c89b3011471d808b1e9a14fa26bc5f3089d11460eb859c877f15240c583bf0be6114479683ff1e9a0d2c1c643bf877e0f0c1c6445189e615241fc8ab906021142176c6e70a920884176851685370a6c23e847f131d0a6e14d89a489ab10a42e644cf85020a0c46d44c185123e42207c58b081d12a6018801f038d0f061e08858894b2e045cc42a988ee120c4c9429b88fa120c4ca42999caa009412f4243982a3c1211fc1cd1f9900f601e835e845b0a6414d80ca82f705ec13c42238bae11d42518e5a83530efc0da418b8be6062c0ef419b8afe278a0c5c1a90aae17cc047818b033607ae21f89ac833706a42ab89bb1096384411688cb0336096c40d89ff138d066e2f783430979062e0d485570ab613044e889bb1096062c1368242831706442ed84810f821ef411682831c2226b439a873d0e7e066c0c58bf10ce21c04359849f095212944e384d7055207ac06f821b026608fc1118eec898306a42ab88cb137609b426040f1894e03c2260c1a90aae274442589770332384439e870114ba41cc4e34435831e0a0c242843481cf101c07341a9835226d221acbf10b4a17fa0d4c5f3011e10d40d488c5108a12fe11684be886b26d42f9808f0352384421a84bf887e269a21ac7331c26176c25f8435103512fe4ff89c0897b12f413c41a98352272a25ec17b04d512d60ea8542888f04f422341a988d206a2250c47d094e3efc7dc4469866e185402789c0866f128c18841a993962764462826d12e206a419b4467894e0c4219bc33712e1117e141814c8847023c211445b8e66384c39a8e9108ab344443044039172121c4bd41318262100c5794423930a3b543998e130e6a3a442eb842304ee10d614486168847078c4308988883f04fc40d805f030a3eaa1f4c48b1ecd0ef614287f085a70b4c25184af16010ede04d849d02bd0ec608a8630820f127408340d781ae284c58943af890217da1d4ce650b8639ba0d4c5a50b4606a219bc4810326173c14183370ef21acc2d382ae87270e4c243848115e90e4e47d847f11ed0df62168415082607041bdc1bb00650d5e5338352802f005c5e4837b07062f820bec229056d05160be815c81d305bc0a24001800203a21aac001075d059e000816684c3000413041838002060a0f4c00103d10d4e0008b348633000451a431580022ab2176c0011efd0b160008a68858300043a542bf80020b1215dc001072509260008bde84430004176421980023f4a105c0011c79073e0008e30819700040654033800200ca0e6c0011c05072e0008e0c832b0a0c0c782ae831712840cd41618bb63daa0aac8d311ca0a144fb41359c6e0052098c485090623da089c48305ca0afc2dc85bb0e1a00e2087c2490ed1041e04d845502c20d846a340d78b1a15fc50a40c38b0a2902060c18f02a902fe1e8849f10b102c611c893880bf070402f406182e6262a02fc0011f363e1c0f7826080b707542d640598d5e047200bc1cf17b900060008271002d015627585208047101c13140178d1a005c3e3802307a2000413687930bba382c39e870106a6112c3d48059090211d402a40598f4a1ea43e3876b09ae396c0c884a100ab1e1458c87a6802f1f1c011868d0f4a1dac70887350db20fc43cf80010c4202c400b84df087e1e8481a80550f0a1ebc84390128047000402f80590d1a1f1c02d862100460d7c21f82d70f421e942038e110e6a1b6420f837d08e6120c3c286130f3e0e840e9402380b61f1c346832b00461ebc1d480610f3e02fc24587a70f7e1ee41b1867a817f0004034c6210a22184a030c00100bb164470f40238d1a1f1c02d80010c42005c01184ff00ba12543098595038d01762a480010f3e017413681cd1ade1ee202ec2e5087e1e8202dc7c7000209b43c9876b1c161ccc39e86e30e02112c3d287a9018602fc2618323094e1e9c740851f0f09013e144881a80771644160400f9dfe3d52005c4070dc900162468f9480031dac3d2868d0016) (ReplayFast.packedGroup 6 0x2a2a0f5c84b119626ec70887350db240d40f5424d921a3ee448b41ad85ce051c2a8855702c2013c304823d065600f44ae85dd035a07cc0f3829f0c420a1c5618845087e1b044cb89a71ce61cd439986d90dc626d408a84071cb210ec21782db07760c5a0f3c5f3007a09ca0d6c557007a25742ee816105ce125c027823d128a0a044b886211ece211421f8597134e0fc481f83c1136a127c1a040f98d76189c0f384f1049a03e40d642e78aae013c30482e70bba231442282ed134e041473987350db23ee44da42ed847a10fc0b0c1610a9e0584173410785ae041a0cdc905050a288a0c5c90d050a28ba0b0c6e70316212c4e88e0b0e661cf434d86e30e0226ec84789c71db60584465418b8dce155c4e588451c161ccc39e869b0dc61c044da908f13823b6c4628161804a206c02f8289093e0ea2027c03d009e066c2a8895f007a08f40cd804f05da15440c58161087e3cb44aa89530906164a0b0c03d009e066c2a8895f007a10cc02782ed047a3cb426b819b0aa2062c2e7869702c2255a219c2ed047a0bec0cd85510316013c01e86e70b9e019c4ad88b512be20d40c88f2d09a6254a176c04f03360b9e2ab803d12b9013e21982ed009e066c2ab823d05ce272c23a847f13820a944cb4433847a10fc17643c19c2226d2176c2ed009e066c2ab82e7134e155c23e89ca85db013c0cd82e70aae08f44d38485090623144cb83f108660f044b842e7809e17740cd85571556275a027c2ed047a0b9c17d8f2d033615440c5804f0dce019c22c803d0b250bb611e82e71e5a013c14d823d033615440c58e0885cf066c2a8823d0316013c4e685dd0dce137c2ff82fb0902019c0b3418b8afa27747968554809f062c11e843f08ae17740cd823d1c120bb479684dd134220f44d5898f05ce185402789a289bb11dc2418993009e1852176c55109ba211c23b8483138626642c882ec88af08f470483391e5a059c24284dc859b11dc295419b807a152c2d0819b059a126c11e86e708ae10dc15585ad85ea0df222bc23d059a115c4dd89d10bfe19f423a899d05ea00144e345a18dce066c166823d05f6019e0338a8088af115c166452f827e3eaa1a0c3410e65101640e8f7310310b360cd82cd135a153c2ee852f13a211f420285ff1f820aaa297c52f137510162a785dd086e10144ce452f9096153c11e819b1c161ccc37185dd0be600f420381150876127c29783f110b209ca297c437159a2672166c5d7047a0b34796818b0bfe267424189ac859b13742a785dd03160b3426fc4df0bfd0b362a785dd007a17cc0c585ff090626742c88e1f04e5069e24b8f67038a070c24b8f2d0a2a05740d380ff0396073a0d3c4971eaa057405080e5008602cc05b885906be131429781a6839700c416681ca89d71254794419b833613ac11e82fb037e071437381cd0b4200f42a5818b0bfd1686239842c89d7066c0c5823d0bae16840b38f2d09d617fa2d0c5d70336062c2d08a5f09b916860cd818b047a3cb42758dd0831708f42d081c30315168679681c31d79066e42588cb0b42066c22bc43f0479066e2a785dd13a2120470585ff0e7a066c38084571d01168e2bd8f39086d16862eb88cb135a12142ff819b13b1164e2e786970e6e38442ff85dd12ad0da62418826812b123c2ca83ad0746026404a836905760c522b0c5610b2622ea2cfc47511fd164e23c88c08ac3121c23d89928a7714ec4858483120514ee2428487164513ae275853a8aab15f4515454f807a25822a5c5db0bba2a122a2caa7019514ee5928487121914de0c78464853b09dc573829c894b304c252453184f209dc09c8a29019502ae05584a30fc9133e267853111d903863a180e08a5311ac45b82811165149e29388dd050223ba293c283050a2812290c1431c4513be45a82851269135e26b8a6f090629e226bc47f08fa29b222cc459132a120445d440385161b7a1dfd06f03950d9676689268673148424283be84d3135c57289a4847b0d942f98269047a070c211423d867214a42a482690be6108c11e84ef0a4e25ec4c4897f05ce41cc4c043398a9214a413485f3084608f420182690a6e0ce42ee84ed0bfd14de49c828511710ce6277826984d2070c19c42df8b2a3ce2134c2df0aba14a401e8549067214dc11e896113c6267442589bb12ee0a2c173863904d2271a29ac48708f62ce216fc52905be124c37385351ece165c29b86e902ba04ec0e745399dd2138a29bc5351d7a15744ce85071196121c6e845358aba156c294854913b208f6279823c85bf0ce40e180250a920ce429484f3047a15742e789d10a4e26744a585071196064416f43398aba156c4ec40cf819e1c746198339187914c61428a028a5317cc22645178b2239c2283c8cb050a252a282c9f3050a238a276c4ed1636160c50b44ef807a2542276c57d0b122852275c4850906241226bc48508fa230a235c285050624da183c0c5052e0c1a21ac0010926113a18fc50d09a9062e0c5855109b10c4602481628317062c26b423d86022ae20d2cab50b1e28220c5c57d0b12295a01ec1a5007a062c21f83648317062c01e86e72092019e2098415039d00f601e85d70316019c2c985910af6173c26e84ed037e0c442a88947136e26642418f6b047a1d644638f6903fe270a188c9df0a5213ac0f184ee80cf00f40d2818b0a0e))) (q (q (ReplayFast.packedGroup 6 0x15345ec83310292000c106814b199507de09381f704190b6619d83351b7504460888bf6848f2bac5778cf6841b33541988cd683ef04ac0948cc10662330a0dec57f0afa2762017c02f0619068e0d183d907be26720d1c9d107b62652034c3cb1091012e0b6827100d2113402583c100d21134025844f1f82126c7aa826d0ade0cbc1d0839d05b2033c17780151629012e034844d089e3d54310849b0346019c0e181c50096028428a84e3016602dc5ed84c4834701a4226849b089e3d5431086e703463bfc44d41a3893600141be8311151614e4050406982da01a20b3c88d181d01a612380690872059c1388433037a0c040d181af808226320d1c4ed12f624e44c688b9090e0a1436540698872059c0df8247152e126416b8271011e06c40dd826d0852115c721857b072e0e3c1d080690baa114c2fa87350e0e0584047856f036206bc016811f0346007426b894513b226d4422895d0a3208340fb811507c20f546968d371d060a3c82f424784e2059c0df856f005a0c0a0b3c27102ce134c219416788721b9c123804d039a10ac13884d3011e115c2bd81c70b2a059c2ea80690bea1cd438381610e66384c39d863304da299c08f830b05862a3422786211dfe081c18c845303e60a7c1fa89d689af1cec38787350e0e135c850885313b9135e4ea89d9136a01544eb44d3848e145422bc2710872113c2158f6687eb0d0c4ec43138e66384c8494247848e09c421c86e7086a071400d8303887209c42278493011e09b416c842d0716047c07b8303107234346ad812718950c0e136843904e2113c24982d9085a0e2c07b831280d30a7c03483f4848f09c422b843881db0c0c076824688670bbc4c64247998a3022106c56f038e3c64018824704190f2e421883b10963f54420417b9d8a05ea1dfc20504f90c6e44588ab113a0c6c4434349911e0c32196c6e706a90c4e6258de5066237ba123c0c904523fca106c1c7048e00c405b8f4d1fe50686614832d1855033e06781a081db0cec1988d4c80d310e4138844f01da01a41a48493041a09b416c842d082a047c189838b8b9617241df434980d20d22189c84d137a258c18981151a9d0d2624983490a2a3d9a1a4c38b092609b4310808f0c260e5c538812109b60d2442689bd12c610cc08a8d52862726f418989e080d301a42b740ed887209c4227849302da09b422b80ed041a068416cc42d05b217242e5832506423d2c064851c841b1b9c04781bf038a0002076c4930c4203b4161832104170f2c27140ed8c42124c309851501d905f619a8df481db124c0b686210c26134c0be8e210422083400c84e301da0adc1058ea50a8105f602684930c423c642a084e3150605f476444d38c4209b42698e210be2059a269c26d009a10a40e385f11c85115e2b7844f00d3124c034443984e21132219c99f06c62722217c55313c10fd64ba827113c90b8e2e986990e160b8c28085bf1a4d0b3616683f4858311fc23c84871235039637a8301093216443748c23009200040de809d016e03941bb8e5e81eb11ec23c88fe8177230c23d89be808f011c002408381ea17da03fc08300fe02ea083c1070679051616081450065108e180800488431ba40e743c18602019a1ddc283050220821d4c9d70b0a278a1b4c57f0eed0d960c88a00828b04ec0a28faa84571c941158276857f19fc15f8010868715f410e8e83212621542d4434187be0cca193c48506d10c5e141828111a90c562c18aa88613167c47e42218442228c3b38adc85df17cc211405fa062017a09ac49d0269019e80d806680b713ec02d42ed8b0a0c22029c07900a50b9e20982ee856b11d415a42c585760b1207ac5b101e90ae62be8a3883cb16040f2424da01e28ca11ed00f062901562f28054844323b44168199124907ae1428a2c83cf208c142884e834f27f414288e8833727ec14288e683172d640358b6081b30ba406c40c39daa030c39d416783822db20b0cddb0a11040e5ac8115111503e623d8487166d013e7668365090e2cfa020c1610386013c303804101f2153c4f185dd1ce61cd43998e911c263ef44ef40f9847a079c0b08041009e3a141428167007a15444af89dd0bba0094310843f0ea226a44cc8e730e6a1bb407c834304f103e6099813f16be270a020c03d047a05840f386e70a9201040d380250083088401e823d02c207147968519009e1b9c282819b03d610fc0df818b1c46382c09987350e661b6437682e7028600cc15c804110b6237c81a8a3a80831b8c2ee804f0c1208f419585cf050a24bc417878f0f1a245c1268407022a396421d8041020612c421780f9062d0b9e304843908420b9c142810510b50b9e4978b5f1241088601e823d02c2079c37385490442069c0128221807a08f40b081c509e6013c37384ef0bba07ac21f81bf050e388c173814304c20884019831d05aa39cc1b087350e661b647488e1305da0a1416d883285db23241938fc50ae90b9e027803d047a05840f5843f037e388c099828709de17747968e730e6a1bb41738285106617e44a042e7917623245af88c083d708f40b085f303d6112a16dd035127d0a1e45e8285127907ae0e286e705f6219430881bf000106b62f9827282c306b42a7816103ce18842eb823d109607ac24b843f135a39cc39986e313760454203843b093e3d5442c83f11dfe) (ReplayFast.packedGroup 6 0x3cfa098c04b04e6070c09880670c0211243a88497038a091c05a90128263012c13986030c0217f40b6819d037e07140e18131019e0dc41aa844886e3110407283f88263012c0e181bf038a05542768393089204c41aacbcf0a160d52098c1c309d6028c09881bf038a012c0c08e23048e04cc064835509ea142c1b88ac5081e21d4127887686ab17341aa84fc872703dc220800501ca0e4c25d82d3085d0cfe4198837067e212a207c01712f50ff666c8c21024e3472159c87b056621f21d5c03d1d050d064a2823913b10b2e4258833047220da120c4a30481015625d82cb1192230c45f8055118d0c6e7cf8e750ec906962aa81a4859726ec4ef898b1622271a070cf2d07e20b2c2c882f701c238e2188c5f50e7618cc19942b585ae0ad202ac55300a90c3e26c85890afa252217cc1df0ace117412282f8861325e414188cc85f303dc6e342b9909a274c4668edb1379080e2e8840e82ef10240bb40118cfe004416b83610dfd0196101806505710bc62c2858d12950b6641d82e510790b066828374857b293c42e819111c10ace43a887910fe17442c2825884ff161416c405580aa0d0212cc5e504b1004e0248012839339040e483aa80ab1bdc02a4259894e40aa07ac2c101e907f640f847b108103d618480f50621026604c82f901b5025e24e80970f0104de0d6810f8082025413f81fd026e096427f843709be3b543b787350e6613a436c86e3021d096624b86211dfe4172087c4ff063609640878a73165e0c8c59b425994f62d641918b60826f07f40e081bb0096025412c901b09360bf40e68001026e0b5c2eb81211ade2a94223810102660bc212cc27f1daa1cd438390a70b4107f613f809509fe07f412c427f8be6025413f8f250096112c24e901b0b5909fe12c8621026a025212cc025012907ae2a3834f0a7d040e2e58b82812b06b40208ed50e6a1c1c85381eb1daa1cf4380810300962324792809505ea096448f89cf04fe128c03582bd112909fe44e8edb16f50966373804b0b2a09fc12c4095812a175c159830f16c214ac445430fa1562712159cb9d16ce17e445240958dce012c2ca836f04fe0fb404a82f905660c3a13fc6e700960fac1f982bb15d2151212cc3ed012907ae76a87350e0e429c4a48ed50e6a1c1c8538ed50e6a13fc15585d109ae07ac27f82ab009610fc76a8735050a05344d541eb8b8a3b520c5c5d708b502ee05d84811bd9040e27f818b07fa07ac30384ff0316040c2eb8e2709d22cfc2338b2e83d713fc081825903d6294a12cc4ff086d07ae3bb804e831701040c5858b0206175c76a80370e7a13a438081eb119209642d8862504fe129c0c8889484b306ec0e086e7039a3b5439a87070e661b8c54a88a5170a0c8c5ce848d02c10906253891083d7162c76a87350e0e1424172873d0e02040c2eb803709d2167c5b38b59094e18920c5c1030b16173c2eb8ed5006e1cd427484d68207040c1fe81ad009610fc08184370bae389c2df84e91646240c1208886820706b402085c70bba012c2c580370bea170427487350e0e1424172853b14a607ac21f87330d3617740c583e9040e09dc144810304b107ae025843f03d6242a29dc43f0a75171e025858b0bae3b5401b873509d21c1c284843f05ca29ea2e2c5d708b62322212c2e5084916ee2438a5287fb155c4ce4327864e0ff441445b989ce1ce2184c2c1061103d623a80f48b6b188427143e785060f9a2ccc57d0b31107e373841e848312141204071891a01c2178cbb317260bc45d445b1976624bc4568edb172516864e7899b022626aa2cfcbb3169a044c5b7459380d62d62087c48305ca17a4087457f85ca14222aac5890b0e27e22a7c58f1671153624b815c8a970f7c11145399ffe4222158cfeb056209da295c4a30579137626e821e8a33250c23e893c87530b2427841bd837a0ea2287c8cd133e02244a6450590960f7441d430f847a0ba418743c585060f1227ece23018a383a27bc27d15ce03a2278ce4309f904f6248813d02b90bf680d837d05fa0bac1bd44df887e012a26dc4db12e1137618f806689b7259c4b7811312d1135e4a489cf15522322211c58b1649039621180e489a7124c37444c5947a022459842d98ab20b8a0d0c6b505b20682187c5950dce09dc11e8ae903da092418744578e8215fc3b944539a0a0eaa21cc92d09022ec2217cbd515aa40aa177c2ef16a110ae5188b270112243a1fad07121010f863af8cd31832049c68a4197893e065a1eac19907a90f6601e86ca86670ccc27b867a87ab063c46c4335866a0f540cc892a871f306c0938d1686770cec505833b071d0f56439833511e907c617a8a4a818b03140f88ae68797053435541819f963eac0c082788783026c17480da848f3dd414e4175890e02242874017848e005c0938174877733cc18ccd3f024a35e20b3c319106104a6094816717f50ee66188d79025633ca1d0c0c918390cc6198831717810e5e64f8dd7070637321c7c28311c10c5e2c2858b16a1066e18b819a86770a1414088f4866b06440c78ae28663161c2c28b48863322a40c988728623120459941e78776079a181cd6d0b4e35da177c2e516e50a5e09c829704f108363a98df683ef1744816417d8a2615aa0a5cdef02fa312a094c3b9025604a46644111885e279a076c0ed03ee2fd409281108293)) (q (ReplayFast.packedGroup 6 0xa762c0900c827b0c0424c800080c707cc22e8ed50e6a1c1c39b82390f860a042e78ebd133a1b2c3ed823308e6271c4658063027a1082031c06100c613720f3c12904ba0ee2093cd37185e049c67440458ade06fc0e286e7008a15b482481cd089902c64c580b112c902366868cb71b2e356c0f3808c85371b9c1ab4233850a08ca052c2ed0e0e1c843828e130b0a3fc40528b171afe291c2d542958aa23d8213dc4c51231095e3ab839e848f091c221884c848f091c44b846704ad09a601e813684af091c21f88a6848f10fc42185d7048e01042fa87331c26095c1cf82fb1106225424c85911e5a0c4444942578082095c23383691129095e2eb80410bea1ccc709839f1121091e1ee847f008235f408684a7112908de498892306c6241a119c4870b1e1a5a016c02d0a41085e15d8276812f07b404b4065893a16540324211894e16ba0ecc5e1094e2b220c2c18503b1083e0f6829504f5082e2c88fc1004a0cbc0d681b98372206a086c57d0219041e204810683f73f2c508820f08d907de7e6905683cf379465b837f1be50196274809b15620f4403241dd883e206c02f8289093e06ca0d4c26900da06a20edc5e705163c3a0dbc13f076d06d612881ac836700f45f441a98a3209a47e0829a801b003436841a38b122afc7e281fa833b04ec1df86dc812f16541248097057d05a60c8831a82b7272c4da84a702b6231442281691d01056e4e589b502b605a637d8e13073d056e4ec89cb136a129c7e08625132d053e2f08f1c8217129c61c839e81bb10a418640d188c612ea059c26f001502b629c84bc815701043b7408b8afa01047b0407381e63cda030c34112e101160258272807f08cc34481b6802f3944030804514ca375c01e804314ca327401f8237002e33bc092814f1a762334004815b056e2ca44bc903f0332274a030c017007e3a341e8804500c2010c1cb8e83046e010c4cf80ab056e25e40cc89d31c421172030c5a7007a279a01fc04314ca3a34039832b06ba0d44729808b1b6e323c6d98db91b6a366406e83b30a36018412b8191007e1aea039cacf015a01cc67180b30036049408e8d2e815718340854045802e09cc72982b70c1e1834025804300122994746835d075a01140458d9b190e36646ce8cdf1b3e053c2d383831209011600b827300960d441ae8a651ca60adc0218009065601141dd80ab197e31ac69d8d2f0b4e053c46540ab824a05a40018cef19da338c06883b314fd01167e58278802f005c0228e3b02da158c04583511e9a150200bc19d02da0d4430181a904de005c0218045011638ec0d1816307761244724905b03660e5405541b399e2049469e41a980863d520d1ccdf024a34920cec19d0bfa11140568073016a02cc00e801b03b60474135800a833b09c457041719492064c5014131807a294a090c5d303b903d6253847d080e0e7c1b387570eba1b6438083051f71027e17d806680c30e0c71a825680ab012477f81c6802f047c090801b016638ea005c04b04e6015400584f30abe005a005c04b04e6002c02a80610c0640742f5809f009a06740e38f19036605c204fca810b96005a030c04b04e6002c80e805500c211242f58497045605c427d84f90b96012c0a281c1018a091c06481b5101e39a42a0406180963caa005c04b04e601542f586030c02005c2e584f309f2002c030804d06160b7c7794061809609cc30180550c02005c279800b0882172c0b685eb000a061c07a809f0352168c0d18060813f012c13980550c06180400b85cb09e6002c0c38441000a03d40b685a307f2033c03040178bd617340b8838b0a3a03240da400b809609cc02a85eb1fc611240b6804b04e6180402a85eb03ee39040da81a9016e031c09081e708e6125421b809f0262002c00b820a8017263c4cd8997133a002c4c8420b909620f441f8845001621220fbc055009609cc2f586030c020e2c224816d04561504777880f04ee39a410380a90c262f3c21b8473019e04c610b81311071079e0da81a90415072e49f896b047226ea0b8c5cd03963d2a02ac6e700a904c645c89510a6e2592030c985117225444b28adb0ba2119202ac131009609cc02a8061009a06740b88348833b06ec30085fd15860d5a030c055026215a4025827302da018430085fd033a033c0fb848903ce08447aa41f784ce0fe20f3c4891eaa0e7454540618262012c030417389360df2030c985131625444b28987051619e202ac131009609cc02a804d00c217f4799406180aa0134098804b04e605cc0dd81cd00c105ce0258273009a05c60e381b30bfa1352054c61d1c4100be00d802e80c317f41d44055826215a402582730c0217f402a844902da067403080cf0152047c090816f1c4229c2054c44902da15a40678bcf0af602a4025812902e23884193881f107a20dc422828305c505c62bd80a90096079c41e884502920b8a030c17b00c1055613b8227053901860b688390ad201840944149903e121441e40d78ba2174c4d340a982e205cc4ef4055809609cc2fe8601026215a4220816d000a067405480cf07f2100479c82df01d20e7407b814900a902a600282d30976012c0c080d705be03d415980f70151035e0aa80d7130a2b6c4c180bb03ed068e56d81a31b1e3082159c2b3104a0a0c43141318262012c13986010bfa0c7c22481c509d6) (ReplayFast.packedGroup 6 0x69e04a858b090e04c40e8828305661cf4380884f1db6069a0b8c379099e240410888db140605c403083790b9e0abc3558a610d6d08462c783791202133c6e8420387ea0ff20feca99006503ee37380fb00650766291808f02e704a40344167866a059a0b0c737056505265578024827b1f2c7e08ee0821b28f40878a3681f706c46458e56801b20240068ba4815f02ec02085cf1daa1cd407d80af021a0a1436585830485043650c8a3e81f7090425384a31d860c545bd40c381862084427819310ad030e1ea836511a102ae0c882108153406c0b9400d8afa010476a85d70116374439d83af1d061a7c10d84870c6600342d440698152030c07d884500d22bb442440a9818602ac42180710152127407d884500c616140d484751082001420882f502c202cc385884d0e7604f2061c0ab00c603ec42285590aae02c442680c3088606a2061c06301f621142ab884d04e220dc05588430b0a01a42e886b70eae20fc7358310815702ac05480fb108a01c430e8134815703ec422884909d2018c2c280ab109902a6031883b0186212408688430152110403480fb108a16142e886970e0620f436382c6821b20fc03480fb108a20ec1018256815302a4061c0fb108a018c2c280690ba221342ab8ed50e6a1cdc38386b70fb611cc2418841107a10440b040a98906110441e407180c602a442180fb108a16140348071107a05240ec883e815303ec422806300e2052441e806901522134222827f016102a607d88450b0a01a42ab86ca80e3207c07d88450ba2091c058804b106e02a42ad8ed50e6e018c2c2823103fa01c442440a9909a091c0258837103e03ec42280630b0a02c42e883c90882210a034c10d00d2091c41e4069818609a4426806904e220da034c069018609a442680a9107d01a60618269109a09bc0618269109a09c441b828110660a0c40f810d088a107c034426981f609a442240c385a6213407d884500c6030c42442d3907e09c441b841d021a181c07d884501520b6417186fd0eae0b4c222884285a7182425383d681530a0441980a910860b4c188c26f10690436059810c85c71c1c284410d809620dc14088330506207c058860901f62114426855b03ba3b54420806b107d03ee18880fb021a018c171884d038620cc14088370c422124020859885c7111408640fb862220fc171884d021a018c07d883b0b0e2b3421f883c81f720fc171884d0bb6043403183110b22125479682f7108e010407d431185c6213403181c300960b2c045884885c7076c08642c7888a02c2086c2e3021a3f04012410d80c604342be8848821b207c163883d0ba606a4421810d106e2b6c1418c97107d0436138810c85c7210c28282c70352042c41f42c7821a06ce22180b2827b39cc76a85dd007a20d2086c84d1f021cd40868843109a173c0e181b3027a207a0d9c09f089d04f641983151091043642688430352043428285d71cb6129c41f410d8b2221344218063021a02c479682f7108e010409e410d8aba0f7c0868848827b175c3be84a31082123c07dc3111091018e0318977024e03ec4b0406380c6279c025884b05c6110c4d6412780c609bc4f3406380c627444dd84a7024e0acc0d987350e7a0a243768701027a25dc3e688cb103609e440989c6827b09b4093c9bb12c204f4093804b021e2764020809f0bae0c9c2fa413d80c627442018976824f0d042f9813c80c7018c09342178dce085a0b4c10502d1037616380dc8637120c21242fd89360bf20d7c281035d0c1627d84b4819b15f406642f18bc212820d7c5891eed020e373853080c7212c031826f010504f6041884a80c7018c093c961063625dc07dc1af1095018e09380fb00c626b413789e7027a11dc4e380150416276209ec03d063625dc4a58281061e1b2a093c31b12ee03ec4a5828100c626b44ce8ebd090609bc1ec89e681f7070c4ec826f060a279a031c26f00c61f0c4f3803d038627640b985d705ae35bc4f14063892e0c6c4bb87c31296091413789e7109626ec01e8e110e6a1ccc3838e1305e2027c0e281bf00ce134c0b68033027a144c0ae80fb00c6049a178c9e71376125c4ec82f102c210447b489c686370c044f3831b009610fc1a0c9ad109626ec2038e110e661b8c13685d70f86258408781150646276421d89c7093e060c7c3431b9096020c180c4450095020e4f388cb063626b40828f810e6a1c1c04189d9012a00f4180431b93ce0c6c4f38f81064f070c4a581bf038a173c46587c30e6e08cc09e899c8637276404a8305807a0acc39a87070603429c4f14083919612140e180410a0e0c3c04141af937606bc4d6831b0cbe1d6439b8305033227447088300835f0a7c12881af13750c6e24f8305031e232c4dd84af0a3e271a182c9bb05160c144e884a7061b0ec42e18870860b0c144e3840b095e21c2182c29f04a20c1418684b90a5d0c3618289bb04a20a7c28f89ad035f06bc13943059376232c52886ab0d5a1b6439b90351c2226b4180c44113cd06be17189770516094408a886b035e2742176ce1317c90b8e4dd804b088a03d44e842d3853e0e047e08ada83b709bc0d7c445001502c6005826f0161037e14081da8163012c4c682d3035e24e44c580b101bd0b4e0e1843281bf16247b0400d81be0ed400642b3807a3b52125c24b070d041e36c86ed020d)))) (q (q (ReplayFast.packedGroup 6 0x2e411f4029805605b41378007003600bc2b7801b000e00640b6802b04de00a4067802d0786167411a822f04ed00be27985110a86033c1c681d71d9500ae025826f003200ac003844d092610b420a8413005205b400d86e7015a073c1be82890ad6046c0f3833e80531724014402d8a7a172c014cb8308990066137844e800f00a4003826f0add001e00c801b000e0c142f782c904ba013412640198052001c1328fe3003200b40dd8107075100b6026802c8053001c1378265005d009e0b380c3004e0882003c26f005217bc0038031005217bc07b40318a2a09bc01485ef02fa034c00d844f179e00ac0a5402984de00a4017c31f089900a6014826f000d00b606e8ef2800f001c0be80d302e500a6026802d1e6600b400d8029009a09bc0e3856f060900a6016801901a606ec14d810700520a24137844f05be39340b0402984de113c2ca801b153a075c0fb803f179e1494047814a8033013402580290032071c2ca807e805b0c7c016402b807a044200dc01b005500b6137844c80370b0c1fd801b005e00c40628e23005a03fc09d85cd0a1a03a2017c02f006a0f34161805b064900be137804480370b0c13786e701a60fec00d827704fa070c0dd825d06a603fc0ec83a880370b0c1fd81ef0062006c16181c306d60294017830b09320722018c6e706a500ae02c80310056007c16785ed086a113202cc26f008a016412d826f07f60c94226844f02063d2a02cc321018e09bc1fd844d089e02340818058811b09bc2268321017a39041928f4907f60944135852d0a6607540e681c5011e01240464161811e079c034415782ae06440c78ad282af21a40c9889882a7264c17289a282271dc44a0410783820732052c20704a501f680a862100960a5c1fb83ef05760b1415b407b8dce0bec0e281bf0002184443289e10bbe070c04f81cd030e028c21f80050ea638fc25d8fad00fa09b42f885cd02ca03dc6f8807b1a1632d48158153046d01f60b3845d048a35ca03dc50f179901e600480a480ef174c7984011820e004437e8f7a80eb12ac34f406f8bae062425688a0801301d403c807b0fd6002439a86cf00de07443f94009834e0022037c6cf00de01d403c807b0fd6162c03e8077087e1f8c170838507b62072037c07500f201ec3f5858b001201bc020807d00ee009c40887cf022611fc3f98ed50e6a19c43678f6f07121e2c068c2d7015101ee03a800900de0a7c0ab81ac80f301d4004806f053e06b40ab881d001201bc14f81ad0be601dc03d82b30e6a19c434581af0f9e165403c88110c463dbc717878a80f30024037829f035a01e403d82b30e6a01dc34581af0f9e1bb403e80d10f1606dc0c540d1801201bc14f81ad05661cd4383873700ea161402085cf08be08c43f9847b1016104406887b50bde1734272850105ae0012068c0750b0a0024037829f035a0acc39a845f0fe601043fe873b0e1e16e421f87e280eb0024037829f035a01d440b82b30e6a1a2c06881c30f9d01d6004806f053e06b403a81610e2d01d6004806f053e06b40b8800900de0a7c0d682110f6a01e403e881905661cd4376904900ea2034230880080eb01d40c1421180fa01ec2bc406f801201bc0d3ce730bae0022037c79b0e6a3a440d3806f0809074603e80770b163e5a037c7350dda1cdc02581c3037e0744406806f102a1f4400485cf103a009418a878e80df1f4400485cf00f601743f6806f03fe1e3a0e8c00900f201f47b28dab0fea10fc40a41a78e6a3a4403e807b0aea1eea0b8c00900fa01ec3b082b282af0acc7b88f72801305c43cd800902ae063c3b6415780120a0c3e4807900ee07447b781570f5612140d341d18ce61ac40e8879514a200220e8c26f0f9100260048786834f11043d1419b831e01a20c5c80b08c21ff2098cf9b038207bc1308dfe80131f240b881db00120092068c07700f620740d787de80a704e41db4009834e014c004826680a704c40d3807703a201f403d8c8d00a609d464d818b02c63204239819b01a232aa0cdc07900fa01dc03d8cad078632a426587dd0fd2201440882a30b0216ca0c5c1a700ee01f403d8c8d1dee32b2098c1d106e605941ba82d11b420e8413c81d1033604c40c541d1a0ba069e1df813f013601e40d387e9100a11e412787f8834f026c0c5826f026311fc09881a70fc104c603e807705ba04c436686eb0b35069e03c880d0fae287c400419b80fa01ec3ee8811102a15d4388875b17ca1f5409f85ed0581062e03e87ed0fd61c5409f87e682e309c43e4413180fa01dc03d82dd1f1615d201bc03704de278201bc131128e00dc159873f0d660a040c5828902e20a9a0c5c03705661cd4345827703c61c2409341718472049a098c1c313aa2774036c18b056500de1368972804f043c0b8813103e613fc2f9806d012a0acc39a8037117622dc0138047808e02ea0b8c171021f09b40874171826e04c40b88281116e17cc09b81710502188c01e84ff04ce136a0b8c03d035216343654131828e025401e82850b1a294c2408ed50e6a1c1c85389ce806f05c404a858b007a069c01b82850b7500de0d381711186162c6958095007a11fc089813103360a0429385d7056617bc01b821f0b7e1ca447541a782e2025401e858b1a56069c46c88dd0bae0acc23f81130bde17dc39e819b0e02087c0618ec309a1) (q (ReplayFast.packedGroup 6 0x1c1c0528095214e17cc04c80ab80260f042254095826e0acc39a8707007a429c04a406d80da04da04ac1370dce0294009803505661ccc70987371f8206ec1368099012a0034017890b08ee01ac48a402f88f6175c01785f9135500be437802f1159026609b826d05661cdc0528013035200d42f9862306de00340558099005e2b7c85589688157249c855890a81332ecc8558b6e812b123c04c8033047a13046504071837606740194035821e00d2027d07f149900d609b803d09fe02ac01a82ab0d9500d601a8025035201c409b82b30e6a1c1c01e90a7009d00d600a803480e3004c0524035818600d404a82b30e6a1b64022c07111660b6c49e4035812a049c04a803505661cec319803d074e25a201ac0ab012a16341598735029a025415985d708b6011401b85ef05661cfc35988f1006a0a2407540af88ee0f62055c0150a5102a62c5857e813f070c4a3409d90b2127c12a8097a0e6003202fcaa1153e3f5453a400f8c42125c007405b9cee39ba02cc04b000e09ca02ac1051a1e40d201dc491027e206c20f805f026212dc048822c805f17441e74027893a026c5f18f2504ee052404b401f9d221c1c27480cd10a5007604f80a48027110c1528013087e0bd4010849905ce308c04d8024802710fc1528013005e164400e81370bae01042528398803b00bc2c88069003a174400982a504e638fc2ca857b003e1adc013402f893200bc15282f50f1210b41be84f7036213f2017c07b0026175c09b82a5008217d407284a50625009e37e82b8803f18244668285021a02ac527401d97622e3c4968439015500664de81371369004e137803b04da00741f8802f003e0fac17a8499002610b41a583590b96009c00c82f8807709b400e83f1093209bc3118f39073a058a017c01d06b2046200ec01d003f165424c82f50f120df200ec2a505ce126400e802f00760ddc05b8049013e027200ec01f088602cc17a849900aa0214727835f0ace17bc02c801d009236b40f084fc80b305bc78c81e903d5015605982f509320e8c02c860d0152016c24c8055069e1ae202dc0a905ea016424c83a30c1a02cc02d805481530bd424c82e7003e110c2b381df06be091c19480c7015e04a200fc443016610fc05c82f500860e941bb801f1c76392424c835d17a2393c017801903be02a410640b9816e3a8a059c43f05ea12642168eef053102a617a80a8815f047420a842c8153010c0548595087e1644136835d004f00f42f9800503a612ec01380af1b2502a61ad81f080ef123c00640398b0a108a006c039001901761ee810a801b00344b6403984e20172006c00d138200e40e189410502033a01cc05d036601dc14585e30072076c279855f038603bc4a080d31346264c75e8281024100e601c895901520a7c4e181c3017a037c4a040a993820036006807792b200e6137805c801b00e400a800c807300e4006828b0bc6094414f8993138a0d1c0f1815505fd00e602e8039090606cc4d1403986f2017414585e300c601dc01c8559016211144df80d307ba186203bc00d05ae02a40a940398bc613fc09189c5018a00e202ec0b3038627044e4807700ba06b2059c9c900c601dc02080bd043a271203bc9c9021e27040e1800d00ee00944e480410c4216644e240779392010476a87330dc627042eb800d00ee01f413684df113e2df442c8a8f099a2d8a03bc1c3004a0032016ced50e66384c39d86330bae185c045857d0b52419c147828d0059002e003800a801b02e4006844504e202cc03b8921151e2b645cf822516f901de05c800d088601dc2c280b904e2003422280b30ba206a4460815712da11944ac40b384de02e203bc0771381003600680b31391034e27089be817b044c4e34077838601da05cc00d139101de00689c901a602e42b2844300ee3cb40708faf035202f42e989a2817b26c435b8757017a0e7c5cd40bd84b226fa03bc0d3088602e41388077124202f45b18b7d01ce227a03bc0d3088602e403b81a511d625a456380e710d101de08980d30886037405c8077143623f458f8589079603a203bc11301a602e446085870886268c03b86b301d3110c4d185d3032a3694137885e81bb103458f84871211034e05c80cf8096001c031895912da044c79340c3887e029205ec54f148902ee21f8006801b003404a805d8566175c22d89c4801b02e4052832b00ba201c48e800d1745017605281c300ba010476a87331c261cd474880b91f5e24845d48dd11f7a14d47968ba680bb06fc0e184fd01723ebc6e880bd035a158402e80ba817b070c136904902260a5401b40b98172270406180bc818b1c0c04640c3812a0acc460828304da175c22d8ad6817323040e180b8817b230414189c904e225b205cc285128102b603d800680cb019400a401189460042052c04b000e06b2047c40909460ad419e408d8e2e1d6422a407f8592114a02cc2f50749013605c80bd098500a63be81790b120a547a8821b04760ed40148290808b1614695403f807e0a241d5403f838617bc01ad08d097900c62e786b680531a1c014402f8b221bba004c009068500b60048a428057002436440298012195200dc0091d11001e00380b0803317bc2a184510a79001e0b6801904de001c00d804b005600a45e780cf1e2e070c0e281bf209213cc12281a1059603b407e811d089a) (ReplayFast.packedGroup 6 0x12c009806900aa127c00f802f0d4e008202ac00300960fc407f85b48007051c02380ff1ece15ec03480490006022404780e901c20154203815104c5000e02481470146000a047c04b00f6165a044c03b0112023a071c0f100110126025844509be007c0258445009201a4082806c8093188424b804900fa138a024c6211eaa012407182b7016e125c0c2815c80933d54180800f0c42012400d80a0826300d407e802e824700f46fd80a48243129c145830c81631564058400d88da003208ec46f0019046e238800c82330504006411386da0032088c1430019043e09f800c821b105c006410b88320032084c4910019040e246800c81ff122c006407b888601ea07ec363095e092a07dc3e90019039e68883908177041403440ab81ce01a2023c047015602ec26f8272815701b4242801e808f02ac02381a881f325ac145895681ef1c0c85340f189d2078c14e40ef832a01a2076c16900d1017e0cd87488003000402f40eb8002276a056c001015901ee000807a81d3000421540e5800204f2070c00104f5037e00089e081bb000428740d380020af2068c0010571033e0008308819b000419d40c780020bba062c001062d030e0008330817b000422e40b980020f92059c0010d3902be0008e448157000459e40a98002115a052c001172d027e0008a86813b00045c4409980022bc204ac001164d023e0008a7481170004598407580022d42037c001168501b600088cc80d70004499404580022382020c00113a500fe00087c4807b00045db403b800227d201bc001154100d6000899e8063000451e402f800226f2016c001129900a60008978804300044b1401f800226ba00ec00116e5006e00080150ea2276a004c00113c90016218800c800300140e180050052131c004800106f2164400d800d004a123c03180411daa1cec31980a505ee007c19988c880370cdc01440018052000423e8009098e009445988bb0b1e374414080f1117d000601484c7004a006c00680a5000a06fc37381c5001222f424682fb0001006e0048029003622ec0208ed50e6e36ac1b188c880370014014801d131e018c1ee822280130c3c01485d7207200240a3800500520a0c142846b0f2202940098f2d050e09b404f8e8500c601bc277807517962eec14a83e3051a006a004c009050a24ec7c0873b0c6600a4020802e801300a42408dd0800b010400289d7000a002401088c50062257476a87350052173c4cb8215006a0a7c3d6802d00c500c60028009132e00a401e82b30e7618cc017c16b00c50086014800508d1002601484c7000a3e0439a873d0db21bb43808063001223140108031001a152c047802e8063001400488c50062018c14f87ad0052131c0128aa30082275c0f9802d12b900260028f810062018c14f87331c261cec3198735037a1eb401485cf1552010400489d6806300144b88f810e6e06f401484c70be6173c311826702122312017c031016100a6002802f0052272c0e1806320fe022c4e74029835a00d403181c3007600fc01b860705661cec319825117760a541508797005224da01dc0a5006a10fc1598735007a018c0e1803b126e25a42eb8589208a05340578483116e003410589668077029421f82b30e66384c39d86330e6a3a4401e80a500c606fc0e1830f1ba200ec7968037074e3ef44a4403b867207fc00682a90b7900d67c08005006a23143d88971008a182414089450076003403589b4808b1cdc39a8005006a23142e78045086e265c3ed86b7001a120c0c689a6808b001405285cf0026269c0de86b708ee00340ee81b50372257201ac00512e2029414181b512ba0acc39a80350026269c0de814c806b00142e78997156e275a017c0a5000a018c01789cb0386250c2c48035008a230c22c82851ba101160178005139600e60e18024806b250c2c48013035237441428025118500be03480a5000a00bc0e1800f118a12fc4da40318026269a017c0a5087e010401781bf0c42018c0028030805f018c01789b90c421662017c0630c42001401780318b32275a017ced50e661b8c39a862100d200bc1288323022a00341f4848b03f6145c2bd85110db241cc05182b1008a0ce463a8d3703f200c2017ced50e6a1bb436c806904da255481a88b5092e01f404e401f918e3cb445d4005805e007c0028411082a104c01a81c101f500be01781370566007c01a87350e0e00f42c580d10a11001609b801f005e162c01e82b30e6a1c1c28482d70a0613947dd87331c26001400685cd0bde3da44db402f821e00e42ab81ad05661cd438390a7035a0acc39a8707005e00d401c85850aae2acc036890305060f4c2818a5b0bde139407c81c103760cb2036c02f165e176c01c801f006a03445524039805e01b45a6401f826e00bc01e84ff086e0acc39a8707003e140c01c802f09d2266a01cc2b30e6a1c1c01e80a8803f007c017898e803f00bc15980350072007c04a800d059a01ac5ad40958dce025200fc039006a1b9c00f800d012b2a8c01d401f88f20acc39d86330e6a00f400f8592807300f4017803905661cd4383850309ca3eec8538737006a173c0e081bb006e17bc196800d04da1f6c4858283158100be09b8095014a004c2f98035007a02ac13682b30e6a1c1c85387370b2a02641f883ed001a00bc4644099806a04dc01e82b30e6a))) (q (q (ReplayFast.packedGroup 6 0x25aa018c00f12d100be00788b6805b003c4b740018c060002014c00f126d00863008000803f003c039401b8366000200cc00f129d00560ed8000802724f42c689a68023005c602400f84e20002006c3c5117a3ec445f400784de0002002c4450001000e0cc895a80030044000807b00b1000600980c30006000400a80cd01d61744023860b0d660014022800f0002001a002c01301d6003400240138022004c005400f800200a2006c0010172033407580bd00da0a242e8803504ee078c0ba4007817a03ba002c063008e17440008abf0051000e003800184da0044025807b00260004001800f007e030c06f800d1c261be4002400f8096004400085f1000601ec2548e55060e097c278400d8df60342004c12904060f842d380628003012c00180010022004c051807b02de047c075801900d20024006800f006200ec069811518d1003e02383bd0dfa0342006c00300d90026008804b0002000c00980dc8003012c00c81bb0022004c03d80c3001203ac3738001020e07040078103001a0bac27c831d05aa0d8427485710e361c04068400d80660444006400f8002011c00881bb0dce041c03d80eb001213a400980af02f608ac00781010266190c028400f8022070400086e700f603ac00484e90026030c1bd81e9001e0bac18e82d503c60d342b985410e2e152407b401989be004600f80030032006c008802f015601b200cc019006a00dc031802d005e070c0758021009201740204021803e101c02680210bc6006401a831b0db600f2026c26d005900f60468008803300641b0802d037616540258e1f00f2002403b81c1038603ac01e827904fa047414481e3032d00f603b86e70232044401982e91e4201c41244019807a070c075802d04da165407d800901261c44020875b073e006201ec595005a387c03c402d80c6007c001806d0052000c02380bb000e00f42e98abf005900f614482790266000c023801b0ba603040344037806a120c00f401b80c615f4004400d8236418c0064007800e070c07580090152000406784e90ba2000402386990d421c44709801a803b1b6c046401b81ce17840174007838602a407585d10002011c035809905061adc34b860b0db619d401b8007003610fc05282570079006e003800100d60a0c2e88047003a02ec00d803d009a0b5c06380db010e08146ef8158809b109c00e4037838602a4000804701d6174404c806b050600dc145805e80370f146d383e6802300b4142806c801f2b9c53b827c800b3ef40044003800a1844001810f02b9000e00180050012006c0988126800700540e28001000a006c012827300fa000c42c800f016e02847aa4005812e014c00f84770ba60004012832f01ca00143508e1300ca01340a78010809b053c4b5400580020094197804d000901960328cfb000a01340728053003e174c04b847700ca09e41448005000233ec03380bd1c65019e04c8589187e25aa032c09700a6007c23b85d300020014099826d017a019414081a3024d0196127896a80a7126c3738015038a019c056807b05e606fc0258144802b000400a404d850200a200dc60d0002006a007c17f1e850016016800180120014000800f009a09d4144810f0272070c07580531fae0bfc100803506c6015630b8e930125014e0e180eb09d2001409d810f026600043738055013602cc0f28034809b001409d804d01360004007827280a3093c045404d800a043c09980010dce070c0758277001202a40f184e9016601542b9871b0de6387401a401197ca027a002c54d0003000404180010212043c002807f02360134044400580a60a24000810f02120044107809119f6070c07580c500120d840428c911df2368c15d80df02260f1c02880050b92172c0fe90610a8d014e0008027821e09e2008c0010212188c30980010212043c008820902bd0046087827c8003070c075800900a60044000807506c609f40f18be70e361bcc091401180a60004004801100de03f404e40118012070c07584e91faa022c1cf87571d22414c1c8400180820044099805308ea002400080270eae1bb476f808f0115009e25190668023128c09d8133038603ac00880270de21bb438886fd00ca026c0348009014e0264845801c80cb038c7e14027802211d4099808f0011004623a84a302660044013808b073e3b4c55e40278026113a008c13b026602040e180eb012a099c31180090526009c008801d01620192008c475002102562518095209a1bc437987110eba00244308fc50c35026e17e8006811f0d8c34a8c4701390226086810b038207f2028c109023601440064083821e0eda03fc10f0212047203cc07f0096004c03c407f8c4638dc03b82df00f3014c020806d01da007a038c1ed019202d410b8dc902aa1654109839b1c6e180431140538dce165424e809b1586070436e81bb00e20afc03f807907d60fcc04180530196086411382fe80f3012c2fd862280ab026c24e8595033a07040dd803301b2016201fc1c3007e3c940ef803f0c420024031802d01d607d409a8046807f03ac0ef8055006a018c01f81f301be012c136802100f20b94044405583be030c06f80eb09ce17440258063006a00b402a8117011310fc00f40558e0a1c1c3818e130e4208cc58b85a9017e01b2001c00300da043c72a4015802a03aa001c26d0006) (ReplayFast.packedGroup 4 0x3c4dc85e3001a01542bb8361009d000e031800b000a000c00d8031005a0bc40194003803606a400380230026174c0148585004a08e41408ee31b4a000a012c023000e004c0148025008a24d40908040804b250c00d85850ba606a400381991dc60a0c0158025119d00ae0cc828b055a0bb435440298ba600fc4a2801b035216241408da5009a3b8a009c01b0352001c01189a50332004a011c00b007200a40318039000e006400d8589006617840188407022a01640118fb9050a1b5c3708e130dc619a421d843d025a04bc25384b10966015c06a819f0cee00ac14686168073001c031803900a6016c0d5895680b7006c03180530b1200e4003805b00b2008c4aa40598036016202dc01b04720a2c02d85b7157e016600281a880a7001c0298041126a0484002804480a700e400380531e4e27b2029c00700a60a2c00d89eb05e200144f74053807217847874039800e014c02c8005007101661408283000a2362029c4c70332009400d828105060a1c277838111ad0146087810902bd013e24f84a300fd01360cc8a92809704cc0bb810e802724f44aa801301ae1322024c9b3033200ca023c9b300660f1445f400f801e03e2022c00f009d010600781ca807f003c030403d801e0e8201dc00f030100de0078344806b003c0794033801e)) (q (ReplayFast.packedGroup 3 0x4140178279001a009c00a8007003204cc016841b00650036003803b0036018c001800f020a174c00380130252008400a81a9003a004401a801f007a0f8400485a507fe099c023800d118500760038289051609e445a895b0332012a009c003001e04140038043002e004c1458279116a01440998477049e255a00bc007006a3a8a009c00b00c6000c00b831906b60c0c01b82291af500461c7812502560042007c00700160014007400d90d604947db40038016000c00281c3000e06f40ad800d001f006c01889a512aa04844d0400d803606a400689b3139e178400e8fb8801b006c06b80f5003606a4019804912ae) (ReplayFast.packedGroup 1 0x40348003001e04140068011000e00d400f80171d8a00bc01e800b00120084002826707fd00460068003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24919 : (runProg 6 (evenMask 217) (s24919,get4 s24919 0) p24919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h93 h94 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s24919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4611 u107 107) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1102 u18 18),Z5240,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z2081 u120 120),Z6751,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u108 (R u92 Z3116 92) 108)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4849 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 Z1515 62),(R Z5473 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2364 62),(R Z6940 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3498⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z5006,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨Z1755,(R Z5673 u107 107),Z1755,Z1755⟩,⟨Z2581,(R Z7158 u74 74),Z2581,Z2581⟩,Z3762⟩,⟨⟨(R u71 Z748 71),(R (R Z5130 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1936,(R Z5796 u107 107),Z1936,Z1936⟩,⟨(R u62 Z2780 62),(R Z7465 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4734 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),(R Z5264 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u44 44),(R Z6788 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 Z3306 126)⟩,⟨⟨Z296,(R Z4881 u76 76),Z296,Z296⟩,⟨Z1608,(R Z5506 u120 120),Z1608,Z1608⟩,⟨Z2402,Z7009,Z2402,Z2402⟩,Z3603⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5033 u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1813 u107 107),Z5710,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2634 u55 55),(R Z7200 u80 80),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3827⟩,⟨⟨Z783,(R (R (R Z5148 u20 20) u84 84) u107 107),Z783,Z783⟩,⟨Z1969,Z5821,Z1969,Z1969⟩,⟨(R (R Z2877 u117 117) u127 127),Z7605,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1207 u20 20),Z5286,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2280 108),Z6867,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3355⟩,⟨⟨(R u71 Z328 71),(R (R Z4913 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1680,(R Z5613 u117 117),Z1680,Z1680⟩,⟨(R Z2451 u127 127),(R Z7045 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3649⟩,⟨⟨(R u93 Z641 93),(R (R Z5065 u20 20) u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1842 u44 44),(R Z5735 u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2662,Z7265,Z2662,Z2662⟩,Z3866⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5166 u20 20) u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u71 Z2012 71),(R Z5860 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7713,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4179 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4809 u76 76) u117 117),Z141,Z141⟩,⟨(R u92 Z1375 92),Z5433,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2321 u61 61),(R Z6896 u74 74),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3427⟩,⟨⟨(R u71 Z361 71),Z4935,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1724,(R Z5635 u120 120),Z1724,Z1724⟩,⟨(R u108 Z2497 108),(R Z7102 u74 74),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3715⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R (R Z5099 u20 20) u84 84) u120 120),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1871,(R Z5764 u117 117),Z1871,Z1871⟩,⟨Z2695,Z7325,Z2695,Z2695⟩,(R Z3895 u76 76)⟩,⟨⟨Z969,(R (R Z5185 u20 20) u84 84),Z969,Z969⟩,⟨Z2049,Z6725,Z2049,Z2049⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7809,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4459 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4627,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,(R Z5244 u120 120),Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z6757,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3193 62)⟩,⟨⟨Z267,(R Z4857 u76 76),Z267,Z267⟩,⟨Z1553,Z5481,Z1553,Z1553⟩,⟨Z2370,Z6964,Z2370,Z2370⟩,Z3517⟩,⟨⟨(R Z461 u26 26),Z5013,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1760,(R Z5678 u107 107),Z1760,Z1760⟩,⟨(R Z2586 u18 18),(R Z7170 u74 74),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3778⟩,⟨⟨Z762,(R (R (R Z5134 u20 20) u84 84) u117 117),Z762,Z762⟩,⟨Z1949,(R Z5800 u107 107),Z1949,Z1949⟩,⟨(R u62 Z2787 62),(R Z7476 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4741 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),Z5269,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2164 108),Z6831,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3322⟩,⟨⟨(R u7 Z315 7),(R Z4887 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5594 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2408,Z7022,Z2408,Z2408⟩,Z3614⟩,⟨⟨Z551,(R Z5039 u120 120),Z551,Z551⟩,⟨(R Z1817 u107 107),(R Z5717 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2646,Z7220,Z2646,Z2646⟩,Z3832⟩,⟨⟨(R u1 Z827 1),(R (R Z5152 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1974,(R (R Z5832 u117 117) u120 120),Z1974,Z1974⟩,⟨(R (R Z2899 u55 55) u64 64),Z7616,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5292,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z6882 u55 55),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,Z3373⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1695 65),(R Z5618 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2456,(R Z7051 u74 74),Z2456,Z2456⟩,Z3661⟩,⟨⟨Z653,(R (R (R Z5069 u20 20) u84 84) u117 117),Z653,Z653⟩,⟨(R u108 Z1846 108),Z5741,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2666,Z7270,Z2666,Z2666⟩,Z3875⟩,⟨⟨Z932,(R (R Z5170 u20 20) u84 84),Z932,Z932⟩,⟨(R u71 Z2019 71),(R Z5957 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7769,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4830 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1387,(R Z5440 u120 120),Z1387,Z1387⟩,⟨Z2336,(R Z6902 u80 80),Z2336,Z2336⟩,Z3439⟩,⟨⟨(R u71 Z367 71),(R Z4982 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1739,(R Z5643 u117 117),Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R Z7126 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722⟩,⟨⟨(R u7 Z710 7),(R (R Z5117 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1899,(R Z5771 u120 120),Z1899,Z1899⟩,⟨(R (R Z2715 u84 84) u120 120),Z7378,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z1044 u29 29),Z5211,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2055,(R (R Z6733 u74 74) u80 80),Z2055,Z2055⟩,⟨(R u57 Z3034 57),(R Z7822 u55 55),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4659 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1121 82),Z5250,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2115 121),(R Z6763 u55 55),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z287,(R (R Z4870 u76 76) u107 107),Z287,Z287⟩,⟨(R Z1574 u29 29),Z5486,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2384 126),Z6984,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3534⟩,⟨⟨Z499,(R Z5021 u107 107),Z499,Z499⟩,⟨Z1770,Z5693,Z1770,Z1770⟩,⟨(R u82 Z2599 82),Z7181,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3789⟩,⟨⟨Z771,(R (R (R Z5139 u20 20) u84 84) u107 107),Z771,Z771⟩,⟨Z1957,(R Z5809 u107 107),Z1957,Z1957⟩,⟨(R u126 Z2815 126),(R (R Z7482 u55 55) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4749 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,Z6854,Z2204,Z2204⟩,Z3333⟩,⟨⟨(R u71 Z319 71),(R (R Z4901 u76 76) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1637 92),Z5602,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u63 Z2418 63),Z7029,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3618⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5052 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1822,(R Z5723 u107 107),Z1822,Z1822⟩,⟨Z2652,Z7240,Z2652,Z2652⟩,Z3854⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1981 7),Z5841,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),Z7680,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,(R Z5299 u117 117),Z1341,Z1341⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z6886 u74 74) u80 80),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3385⟩,⟨⟨(R u7 Z336 7),Z4924,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1703 65),(R Z5623 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7069 u74 74) u80 80),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3689⟩,⟨⟨Z666,(R (R Z5090 u20 20) u84 84),Z666,Z666⟩,⟨(R u108 Z1853 108),(R Z5750 u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2671,Z7278,Z2671,Z2671⟩,Z3879⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5175 u20 20) u84 84) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2030,Z6201,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7777,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4835 u76 76) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5458,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R Z2346 u125 125),Z6911,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3452⟩,⟨⟨(R u1 Z389 1),(R Z4987 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1744,(R Z5650 u120 120),Z1744,Z1744⟩,⟨(R u57 Z2525 57),(R Z7142 u74 74),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3738⟩,⟨⟨(R u7 Z719 7),(R (R Z5121 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1920 u117 117),(R Z5784 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z7437 u80 80),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,(R Z4006 u76 76)⟩,⟨⟨(R Z1072 u117 117),(R Z5218 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2067,(R Z6740 u74 74),Z2067,Z2067⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7841 u55 55),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4683 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),(R Z5259 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z6782 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z292,(R Z4876 u76 76),Z292,Z292⟩,⟨(R u93 Z1590 93),Z5494,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2391 126),Z7002,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3559⟩,⟨⟨Z515,(R Z5027 u107 107),Z515,Z515⟩,⟨Z1790,Z5700,Z1790,Z1790⟩,⟨Z2613,(R Z7194 u80 80),Z2613,Z2613⟩,Z3806⟩,⟨⟨Z777,(R (R Z5143 u20 20) u84 84),Z777,Z777⟩,⟨Z1963,Z5817,Z1963,Z1963⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7579,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,(R (R Z5281 u107 107) u117 117),Z1197,Z1197⟩,⟨(R Z2210 u44 44),Z6860,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3341⟩,⟨⟨(R u71 Z324 71),(R (R Z4909 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1659,(R Z5608 u107 107),Z1659,Z1659⟩,⟨Z2431,(R (R Z7038 u74 74) u80 80),Z2431,Z2431⟩,Z3642⟩,⟨⟨(R u93 Z628 93),(R (R Z5061 u20 20) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1830,(R Z5729 u120 120),Z1830,Z1830⟩,⟨Z2658,(R Z7247 u55 55),Z2658,Z2658⟩,Z3861⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R Z5854 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7703,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5304 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2316 u61 61),(R Z6892 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3413⟩,⟨⟨(R u7 Z341 7),Z4930,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1715,(R Z5629 u120 120),Z1715,Z1715⟩,⟨(R u108 Z2481 108),(R (R Z7077 u74 74) u80 80),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3708⟩,⟨⟨Z677,(R (R Z5094 u20 20) u84 84),Z677,Z677⟩,⟨(R u108 Z1861 108),(R (R Z5757 u107 107) u117 117),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2678,(R Z7291 u55 55),Z2678,Z2678⟩,Z3883⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5180 u20 20) u84 84) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2041,Z6715,Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z7795 u55 55),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4437⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4842 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5466,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2356 62),Z6925,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3470⟩,⟨⟨(R u1 Z402 1),Z4992,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1751,(R Z5663 u107 107),Z1751,Z1751⟩,⟨(R u121 Z2547 121),(R Z7147 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩,⟨⟨(R u7 Z725 7),(R (R Z5125 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,(R Z5791 u107 107),Z1924,Z1924⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z7459 u80 80),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,(R Z4022 u76 76)⟩,⟨⟨Z1090,Z5236,Z1090,Z1090⟩,⟨(R Z2077 u120 120),(R Z6745 u74 74),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4595 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4614 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1103 82),Z5241,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2082 u120 120),Z6753,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u108 (R u92 Z3117 92) 108)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4850 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 Z1516 62),(R Z5474 u107 107),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2365 62),(R Z6943 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3500⟩,⟨⟨Z444,(R Z5008 u117 117),Z444,Z444⟩,⟨Z1756,(R Z5675 u107 107),Z1756,Z1756⟩,⟨(R Z2582 u18 18),(R Z7164 u74 74),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3763⟩,⟨⟨(R u71 Z749 71),(R (R Z5131 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1937,(R Z5797 u107 107),Z1937,Z1937⟩,⟨(R u62 Z2781 62),(R Z7466 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4738 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R Z5265 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2160 u44 44),(R Z6790 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z298,(R Z4883 u76 76),Z298,Z298⟩,⟨Z1609,Z5588,Z1609,Z1609⟩,⟨(R u63 Z2404 63),Z7016,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3609⟩,⟨⟨(R Z545 u107 107),Z5034,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1814,(R Z5713 u117 117),Z1814,Z1814⟩,⟨Z2642,(R (R Z7201 u55 55) u80 80),Z2642,Z2642⟩,Z3828⟩,⟨⟨Z811,(R (R Z5149 u20 20) u84 84),Z811,Z811⟩,⟨Z1971,(R Z5824 u117 117),Z1971,Z1971⟩,⟨Z2890,Z7607,Z2890,Z2890⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1229 u84 84),(R Z5288 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2282 108),Z6869,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3357⟩,⟨⟨(R u71 Z329 71),(R (R Z4914 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1689 65),(R Z5614 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7046 u74 74),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3651⟩,⟨⟨(R u93 Z644 93),(R (R Z5066 u20 20) u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1843 u44 44),Z5736,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2663,Z7266,Z2663,Z2663⟩,Z3868⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z5167 u20 20) u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u71 Z2013 71),(R (R Z5863 u117 117) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z7725,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨Z156,(R Z4826 u76 76),Z156,Z156⟩,⟨(R u92 Z1376 92),(R Z5434 u107 107),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2325,(R Z6898 u74 74),Z2325,Z2325⟩,Z3428⟩,⟨⟨(R u71 Z363 71),(R Z4963 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1726,Z5636,Z1726,Z1726⟩,⟨(R Z2504 u80 80),(R Z7119 u74 74),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3716⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R Z5100 u20 20) u84 84),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1879,(R Z5765 u120 120),Z1879,Z1879⟩,⟨Z2700,Z7346,Z2700,Z2700⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z1023,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1023,Z1023⟩,⟨Z2050,Z6726,Z2050,Z2050⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7810,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4635 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z1114 82),Z5245,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 Z2095 57),Z6759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z268,(R (R Z4864 u76 76) u117 117),Z268,Z268⟩,⟨(R u63 Z1560 63),Z5482,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2377 126),Z6975,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3528⟩,⟨⟨Z462,(R Z5017 u117 117),Z462,Z462⟩,⟨Z1761,Z5680,Z1761,Z1761⟩,⟨(R u82 Z2593 82),(R (R Z7171 u55 55) u74 74),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3780⟩,⟨⟨Z764,(R (R (R Z5135 u20 20) u84 84) u120 120),Z764,Z764⟩,⟨Z1951,(R (R Z5803 u107 107) u117 117),Z1951,Z1951⟩,⟨(R u62 Z2789 62),(R Z7477 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4742 u76 76) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),Z5270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2173 108),Z6832,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3323⟩,⟨⟨(R u7 Z316 7),(R (R Z4890 u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1630 u64 64),(R Z5595 u120 120),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2409 63),Z7024,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3615⟩,⟨⟨Z557,Z5040,Z557,Z557⟩,⟨Z1818,(R Z5718 u107 107),Z1818,Z1818⟩,⟨Z2647,Z7222,Z2647,Z2647⟩,Z3833⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1975,(R Z5833 u117 117),Z1975,Z1975⟩,⟨(R (R Z2900 u55 55) u64 64),Z7636,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5294 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z6883 u55 55),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3375⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1698 65),(R Z5619 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R Z7060 u74 74),Z2463,Z2463⟩,Z3663⟩,⟨⟨Z654,(R (R (R Z5070 u20 20) u84 84) u120 120),Z654,Z654⟩,⟨(R u108 Z1849 108),(R Z5743 u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2667,Z7272,Z2667,Z2667⟩,Z3876⟩,⟨⟨(R Z938 u20 20),(R (R Z5172 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2021 71),Z6073,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7773,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4221⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4831 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1393 u89 89),Z5446,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2342 u125 125),Z6908,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3443⟩,⟨⟨(R u71 Z370 71),Z4983,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1740,(R Z5644 u120 120),Z1740,Z1740⟩,⟨(R u57 Z2518 57),(R (R Z7127 u55 55) u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1902,(R Z5776 u120 120),Z1902,Z1902⟩,⟨(R Z2716 u84 84),(R Z7415 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1049 u29 29),Z5212,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2057,(R Z6735 u74 74),Z2057,Z2057⟩,⟨(R u121 Z3046 121),Z7825,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4662 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1126 u94 94),Z5252,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6764 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z288,(R (R Z4871 u76 76) u107 107),Z288,Z288⟩,⟨(R u93 Z1580 93),Z5488,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2386 126),Z6985,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨Z500,(R Z5022 u107 107),Z500,Z500⟩,⟨Z1773,(R Z5695 u120 120),Z1773,Z1773⟩,⟨(R u82 Z2602 82),(R Z7189 u80 80),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3801⟩,⟨⟨Z774,(R (R Z5140 u20 20) u84 84),Z774,Z774⟩,⟨Z1960,(R (R (R Z5811 u107 107) u117 117) u120 120),Z1960,Z1960⟩,⟨(R u126 Z2816 126),(R Z7486 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),(R Z5277 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2206,Z6856,Z2206,Z2206⟩,Z3335⟩,⟨⟨(R u71 Z320 71),(R (R Z4904 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1639 92),(R Z5604 u117 117),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u63 Z2420 63),(R Z7030 u55 55),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3619⟩,⟨⟨Z599,(R Z5054 u120 120),Z599,Z599⟩,⟨Z1824,Z5725,Z1824,Z1824⟩,⟨Z2655,Z7241,Z2655,Z2655⟩,Z3858⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u7 Z1984 7),(R (R Z5847 u117 117) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),Z7697,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4775 u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1355,(R Z5300 u120 120),Z1355,Z1355⟩,⟨Z2295,(R Z6888 u74 74),Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u7 Z338 7),Z4925,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2478 u64 64),(R (R Z7071 u74 74) u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3690⟩,⟨⟨Z669,(R (R Z5091 u20 20) u84 84),Z669,Z669⟩,⟨(R u108 Z1855 108),(R Z5753 u107 107),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2672,Z7281,Z2672,Z2672⟩,Z3880⟩,⟨⟨Z943,(R (R Z5176 u20 20) u84 84),Z943,Z943⟩,⟨Z2035,Z6661,Z2035,Z2035⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7780,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4836 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z5460 u117 117),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2348,Z6912,Z2348,Z2348⟩,Z3456⟩,⟨⟨(R u1 Z395 1),(R Z4988 u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1746,Z5653,Z1746,Z1746⟩,⟨(R u121 Z2535 121),(R Z7143 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩,⟨⟨(R u7 Z720 7),(R (R Z5122 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1921 u117 117),(R Z5786 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z7441 u80 80),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,(R Z4010 u76 76)⟩,⟨⟨Z1076,(R Z5219 u120 120),Z1076,Z1076⟩,⟨Z2069,(R Z6741 u74 74),Z2069,Z2069⟩,⟨Z3071,(R Z7842 u55 55),Z3071,Z3071⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),Z5260,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),(R Z6784 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z293,(R Z4877 u76 76),Z293,Z293⟩,⟨(R u93 Z1591 93),(R Z5495 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2393 126),Z7003,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3572⟩,⟨⟨Z519,Z5029,Z519,Z519⟩,⟨Z1791,(R (R Z5702 u117 117) u120 120),Z1791,Z1791⟩,⟨Z2623,(R Z7195 u80 80),Z2623,Z2623⟩,Z3808⟩,⟨⟨Z779,(R (R (R Z5144 u20 20) u84 84) u117 117),Z779,Z779⟩,⟨Z1965,Z5818,Z1965,Z1965⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7597,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1198,(R (R Z5282 u107 107) u120 120),Z1198,Z1198⟩,⟨(R Z2212 u44 44),Z6861,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3351⟩,⟨⟨(R u71 Z325 71),(R (R Z4910 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1663 1),Z5609,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7040 u74 74),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3644⟩,⟨⟨(R u93 Z631 93),(R (R Z5062 u20 20) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1831,Z5730,Z1831,Z1831⟩,⟨Z2659,Z7260,Z2659,Z2659⟩,Z3862⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u7 Z1995 7),Z5855,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z7705,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4781 u76 76) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 Z1372 92),(R (R Z5307 u117 117) u120 120),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2318 u61 61),(R Z6893 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3415⟩,⟨⟨(R u7 Z342 7),Z4931,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1717,Z5630,Z1717,Z1717⟩,⟨(R u108 Z2485 108),(R (R Z7079 u74 74) u80 80),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3710⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z5095 u20 20) u84 84),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R u108 Z1862 108),(R (R Z5758 u107 107) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2680,(R Z7292 u55 55),Z2680,Z2680⟩,Z3884⟩,⟨⟨(R Z966 u84 84),(R (R Z5181 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2042,(R Z6716 u80 80),Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z7798,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4843 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5469 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 Z2358 62),Z6926,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3471⟩,⟨⟨(R u65 Z424 65),Z4995,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1752,Z5664,Z1752,Z1752⟩,⟨(R u121 Z2548 121),(R Z7149 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨(R u71 Z742 71),(R (R Z5127 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,(R (R Z5792 u107 107) u117 117),Z1925,Z1925⟩,⟨Z2772,(R (R Z7460 u55 55) u80 80),Z2772,Z2772⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z1098 u18 18),Z5237,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2078,(R Z6746 u74 74),Z2078,Z2078⟩,(R u108 Z3103 108),(R Z4602 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4623,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1108 82),Z5242,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2083,Z6755,Z2083,Z2083⟩,(R u62 Z3190 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4853 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u62 Z1520 62),(R (R Z5478 u107 107) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),(R Z6944 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3501⟩,⟨⟨Z453,(R Z5009 u120 120),Z453,Z453⟩,⟨Z1757,(R (R Z5676 u107 107) u117 117),Z1757,Z1757⟩,⟨(R Z2584 u18 18),(R Z7165 u74 74),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3775⟩,⟨⟨(R u71 Z751 71),(R (R Z5132 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1947,(R (R Z5798 u107 107) u117 117),Z1947,Z1947⟩,⟨(R u62 Z2783 62),(R Z7468 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4739 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),Z5266,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,(R Z6791 u80 80),Z2161,Z2161⟩,Z3318⟩,⟨⟨(R u7 Z306 7),(R (R Z4885 u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1614,(R Z5589 u107 107),Z1614,Z1614⟩,⟨Z2406,Z7017,Z2406,Z2406⟩,Z3611⟩,⟨⟨Z547,Z5036,Z547,Z547⟩,⟨(R Z1815 u107 107),(R Z5714 u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2643,Z7218,Z2643,Z2643⟩,Z3829⟩,⟨⟨(R u1 Z823 1),(R (R Z5150 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1972,(R Z5825 u120 120),Z1972,Z1972⟩,⟨Z2891,Z7609,Z2891,Z2891⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5289 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 Z2285 108),Z6876,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3359⟩,⟨⟨(R u71 Z330 71),(R (R Z4915 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1692 65),Z5615,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7048 u74 74),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3656⟩,⟨⟨Z647,(R (R Z5067 u20 20) u84 84),Z647,Z647⟩,⟨(R Z1844 u44 44),(R Z5739 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2664,Z7267,Z2664,Z2664⟩,Z3873⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u71 Z2016 71),(R Z5866 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7731 u55 55),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4828 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 Z1377 92),Z5436,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2332,(R Z6899 u74 74),Z2332,Z2332⟩,Z3430⟩,⟨⟨(R u71 Z364 71),Z4979,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1729,(R Z5639 u117 117),Z1729,Z1729⟩,⟨Z2507,(R Z7121 u74 74),Z2507,Z2507⟩,Z3718⟩,⟨⟨Z705,(R (R Z5115 u20 20) u84 84),Z705,Z705⟩,⟨Z1883,Z5766,Z1883,Z1883⟩,⟨Z2706,Z7370,Z2706,Z2706⟩,(R Z3939 u107 107)⟩,⟨⟨Z1027,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1027,Z1027⟩,⟨Z2052,(R Z6731 u74 74),Z2052,Z2052⟩,⟨(R u57 Z3032 57),(R Z7817 u55 55),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4518 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4639 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z1115 82),Z5248,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2097 57),Z6761,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3201 126)⟩,⟨⟨Z269,(R Z4866 u76 76),Z269,Z269⟩,⟨(R u63 Z1571 63),(R Z5484 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2380 126),Z6976,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3530⟩,⟨⟨Z496,(R Z5018 u120 120),Z496,Z496⟩,⟨Z1762,(R Z5683 u117 117),Z1762,Z1762⟩,⟨(R u82 Z2596 82),(R (R Z7172 u55 55) u74 74),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3782⟩,⟨⟨Z765,(R (R Z5136 u20 20) u84 84),Z765,Z765⟩,⟨Z1952,(R (R Z5804 u107 107) u120 120),Z1952,Z1952⟩,⟨(R u62 Z2790 62),(R Z7480 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4109 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4745 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z5273 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6834,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3326⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5600,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2411 63),(R Z7026 u55 55),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3616⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5045,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1819,(R Z5719 u107 107),Z1819,Z1819⟩,⟨Z2649,Z7225,Z2649,Z2649⟩,Z3835⟩,⟨⟨(R Z833 u18 18),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨Z1976,(R Z5835 u120 120),Z1976,Z1976⟩,⟨(R (R Z2902 u55 55) u64 64),Z7667,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩,(R (R Z4165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u57 Z1250 57),(R Z5295 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z6884 u74 74),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,Z3382⟩,⟨⟨Z334,(R (R Z4919 u20 20) u84 84),Z334,Z334⟩,⟨(R u65 Z1700 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2469,(R Z7061 u74 74),Z2469,Z2469⟩,Z3671⟩,⟨⟨Z657,(R (R Z5071 u20 20) u84 84),Z657,Z657⟩,⟨Z1850,(R (R Z5747 u117 117) u120 120),Z1850,Z1850⟩,⟨Z2668,Z7273,Z2668,Z2668⟩,Z3877⟩,⟨⟨(R Z940 u20 20),(R (R Z5173 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2022 71),Z6089,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7774,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,Z4223⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4832 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5454,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2344 u125 125),Z6909,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3446⟩,⟨⟨(R Z386 u80 80),Z4985,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1741,(R (R Z5647 u117 117) u120 120),Z1741,Z1741⟩,⟨(R u57 Z2521 57),(R Z7138 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3735⟩,⟨⟨(R u7 Z714 7),(R (R Z5119 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1908,(R Z5779 u117 117),Z1908,Z1908⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7435 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R u93 Z1051 93),(R Z5213 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2058,(R Z6737 u74 74),Z2058,Z2058⟩,⟨(R u121 Z3048 121),(R Z7831 u55 55),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4543 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4663 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R Z5254 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z289,(R (R (R Z4872 u76 76) u107 107) u117 117),Z289,Z289⟩,⟨(R u93 Z1581 93),(R Z5490 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2388 126),Z6987,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨Z503,(R (R Z5025 u107 107) u117 117),Z503,Z503⟩,⟨Z1787,Z5696,Z1787,Z1787⟩,⟨(R u82 Z2605 82),(R Z7191 u80 80),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3803⟩,⟨⟨Z775,(R (R Z5141 u20 20) u84 84),Z775,Z775⟩,⟨Z1961,(R (R Z5812 u107 107) u117 117),Z1961,Z1961⟩,⟨(R u126 Z2818 126),(R (R Z7487 u55 55) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4753 u20 20) u76 76) u84 84),Z35,Z35⟩,⟨(R u71 Z1175 71),(R Z5278 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z6857,Z2207,Z2207⟩,Z3337⟩,⟨⟨(R u71 Z321 71),(R (R Z4906 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1650 92),(R Z5605 u120 120),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2423,(R Z7035 u55 55),Z2423,Z2423⟩,Z3620⟩,⟨⟨(R Z625 u29 29),(R (R Z5058 u20 20) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1825,Z5726,Z1825,Z1825⟩,⟨Z2656,Z7243,Z2656,Z2656⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),(R Z5848 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),Z7698,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4776 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨Z2297,(R Z6889 u74 74),Z2297,Z2297⟩,Z3388⟩,⟨⟨(R u7 Z339 7),Z4927,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1706,Z5626,Z1706,Z1706⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7074 u74 74) u80 80),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3691⟩,⟨⟨Z675,(R (R Z5092 u20 20) u84 84),Z675,Z675⟩,⟨(R u108 Z1858 108),(R Z5754 u107 107),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2674,Z7284,Z2674,Z2674⟩,Z3881⟩,⟨⟨Z958,(R (R Z5178 u20 20) u84 84),Z958,Z958⟩,⟨Z2036,(R Z6705 u55 55),Z2036,Z2036⟩,⟨Z3018,(R Z7781 u55 55),Z3018,Z3018⟩,Z4343⟩⟩,⟨⟨⟨Z194,(R (R Z4840 u76 76) u107 107),Z194,Z194⟩,⟨(R u93 Z1487 93),Z5462,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2351 62),Z6915,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3458⟩,⟨⟨(R u1 Z398 1),Z4989,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1749,Z5656,Z1749,Z1749⟩,⟨(R u121 Z2541 121),(R Z7145 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3742⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1922 u117 117),(R Z5789 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2743 u55 55) u61 61),(R (R Z7443 u55 55) u80 80),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z1078,Z5220,Z1078,Z1078⟩,⟨Z2071,(R Z6742 u74 74),Z2071,Z2071⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7848 u55 55),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4579 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4711 u117 117) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),Z5261,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z6785 u80 80),Z2136,Z2136⟩,(R u126 Z3302 126)⟩,⟨⟨Z294,(R (R Z4879 u76 76) u117 117),Z294,Z294⟩,⟨(R Z1604 u127 127),(R Z5496 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2394 126),Z7004,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3575⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5030,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1794,(R Z5705 u120 120),Z1794,Z1794⟩,⟨Z2629,(R Z7197 u80 80),Z2629,Z2629⟩,Z3823⟩,⟨⟨Z780,(R (R (R Z5145 u20 20) u84 84) u120 120),Z780,Z780⟩,⟨Z1966,(R Z5819 u117 117),Z1966,Z1966⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7600,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1203 u20 20),(R Z5283 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2213 u44 44),Z6864,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3352⟩,⟨⟨(R u71 Z326 71),(R (R Z4911 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u1 Z1666 1),Z5610,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u107 107),(R Z7042 u74 74),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3645⟩,⟨⟨Z632,(R (R Z5063 u20 20) u84 84),Z632,Z632⟩,⟨Z1834,Z5732,Z1834,Z1834⟩,⟨Z2660,Z7262,Z2660,Z2660⟩,Z3863⟩,⟨⟨(R u82 Z897 82),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u71 Z2007 71),(R (R Z5857 u117 117) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7707,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4177 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 Z1373 92),(R Z5308 u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2319 u61 61),(R Z6894 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3422⟩,⟨⟨(R u7 Z343 7),Z4932,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1720,Z5632,Z1720,Z1720⟩,⟨(R u108 Z2486 108),(R (R Z7080 u74 74) u80 80),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3712⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z5096 u20 20) u84 84),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨(R u108 Z1864 108),(R Z5759 u107 107),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2683,(R Z7299 u80 80),Z2683,Z2683⟩,Z3885⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2044,Z6723,Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7800,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4844 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5470 u120 120),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2360 62),(R Z6938 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3472⟩,⟨⟨(R u65 Z428 65),Z5004,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1753,Z5666,Z1753,Z1753⟩,⟨(R Z2556 u117 117),(R Z7153 u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3759⟩,⟨⟨(R u71 Z745 71),(R (R Z5128 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,(R (R Z5793 u107 107) u120 120),Z1928,Z1928⟩,⟨(R u62 Z2774 62),(R Z7461 u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4030 u76 76)⟩,⟨⟨Z1100,(R Z5238 u107 107),Z1100,Z1100⟩,⟨(R Z2079 u120 120),(R (R Z6747 u55 55) u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u108 (R u92 Z3107 92) 108),(R (R Z4607 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4625,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1109 82),(R Z5243 u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u57 Z2086 57),Z6756,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z3192 62)⟩,⟨⟨Z247,(R (R Z4855 u76 76) u117 117),Z247,Z247⟩,⟨(R (R Z1521 u26 26) u29 29),(R Z5479 u107 107),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R u62 Z2368 62),Z6962,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3505⟩,⟨⟨Z455,Z5010,Z455,Z455⟩,⟨Z1758,(R (R Z5677 u107 107) u120 120),Z1758,Z1758⟩,⟨(R Z2585 u18 18),(R (R Z7166 u55 55) u74 74),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3776⟩,⟨⟨Z761,(R (R Z5133 u20 20) u84 84),Z761,Z761⟩,⟨Z1948,(R (R Z5799 u107 107) u120 120),Z1948,Z1948⟩,⟨(R u62 Z2786 62),(R Z7472 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4740 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),(R Z5268 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u44 44),(R Z6817 u55 55),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3319⟩,⟨⟨(R u7 Z314 7),(R (R Z4886 u76 76) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5590,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2407 63),Z7020,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3613⟩,⟨⟨Z548,(R Z5038 u117 117),Z548,Z548⟩,⟨(R Z1816 u107 107),Z5715,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2645,Z7219,Z2645,Z2645⟩,Z3830⟩,⟨⟨(R u1 Z825 1),(R (R Z5151 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1973,(R Z5829 u120 120),Z1973,Z1973⟩,⟨Z2897,Z7613,Z2897,Z2897⟩,(R (R Z4158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5290,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R Z2289 u107 107) 108),Z6881,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,Z3372⟩,⟨⟨(R u71 Z331 71),(R (R Z4916 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1694 65),(R Z5617 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R Z7050 u74 74),Z2454,Z2454⟩,Z3658⟩,⟨⟨Z652,(R (R Z5068 u20 20) u84 84),Z652,Z652⟩,⟨Z1845,(R Z5740 u120 120),Z1845,Z1845⟩,⟨Z2665,Z7269,Z2665,Z2665⟩,Z3874⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z5169 u20 20) u84 84) u120 120),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z5869 u117 117) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7732 u55 55),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z4829 u76 76) u107 107),Z163,Z163⟩,⟨Z1384,(R Z5439 u117 117),Z1384,Z1384⟩,⟨Z2334,(R (R Z6900 u55 55) u74 74),Z2334,Z2334⟩,Z3437⟩,⟨⟨(R u71 Z366 71),Z4981,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1732,(R Z5640 u120 120),Z1732,Z1732⟩,⟨(R u57 Z2509 57),(R Z7123 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩,⟨⟨(R u7 Z707 7),(R (R Z5116 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,(R Z5770 u117 117),Z1893,Z1893⟩,⟨(R (R Z2714 u84 84) u120 120),Z7377,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3947⟩,⟨⟨Z1030,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1030,Z1030⟩,⟨Z2053,(R Z6732 u74 74),Z2053,Z2053⟩,⟨(R u57 Z3033 57),Z7820,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4658 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R Z5249 u107 107),Z1118,Z1118⟩,⟨(R u57 Z2099 57),Z6762,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z270,(R (R Z4868 u76 76) u107 107),Z270,Z270⟩,⟨(R u63 Z1572 63),(R Z5485 u120 120),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u126 Z2382 126),Z6983,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨Z497,Z5019,Z497,Z497⟩,⟨Z1765,(R Z5684 u120 120),Z1765,Z1765⟩,⟨Z2598,Z7180,Z2598,Z2598⟩,Z3784⟩,⟨⟨Z770,(R (R Z5138 u20 20) u84 84),Z770,Z770⟩,⟨Z1956,(R Z5805 u107 107),Z1956,Z1956⟩,⟨(R u62 Z2792 62),(R Z7481 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4748 u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),(R Z5274 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,Z6837,Z2200,Z2200⟩,Z3328⟩,⟨⟨(R u71 Z318 71),(R (R Z4899 u76 76) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5601,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2413 63),Z7028,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3617⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5051 u117 117) u120 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1821,(R (R Z5721 u107 107) u117 117),Z1821,Z1821⟩,⟨Z2651,Z7239,Z2651,Z2651⟩,Z3839⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5155 u20 20) u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1977,(R Z5840 u120 120),Z1977,Z1977⟩,⟨(R Z2904 u64 64),Z7668,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4771 u76 76),Z88,Z88⟩,⟨(R (R Z1256 u26 26) u29 29),Z5296,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z6885 u74 74),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3384⟩,⟨⟨(R u7 Z335 7),Z4922,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1701 65),(R (R Z5622 u107 107) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7065 u74 74),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3672⟩,⟨⟨Z663,(R (R Z5089 u20 20) u84 84),Z663,Z663⟩,⟨(R u108 Z1852 108),(R Z5748 u117 117),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2669,Z7276,Z2669,Z2669⟩,Z3878⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2023 71),(R Z6149 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7776,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4834 u76 76) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5457,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2345 u125 125),Z6910,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3447⟩,⟨⟨Z387,Z4986,Z387,Z387⟩,⟨Z1743,(R Z5648 u117 117),Z1743,Z1743⟩,⟨(R u57 Z2524 57),(R Z7140 u74 74),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R (R Z5120 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1919,(R (R Z5783 u117 117) u120 120),Z1919,Z1919⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7436 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u93 Z1054 93),Z5215,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2061,(R Z6739 u74 74),Z2061,Z2061⟩,⟨(R u121 Z3059 121),(R Z7832 u55 55),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4679 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),(R Z5255 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z6780 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z291,(R (R (R Z4873 u76 76) u107 107) u120 120),Z291,Z291⟩,⟨(R u93 Z1582 93),(R Z5491 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2390 126),(R Z6991 u55 55),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3555⟩,⟨⟨Z514,(R (R Z5026 u107 107) u120 120),Z514,Z514⟩,⟨Z1788,(R Z5699 u120 120),Z1788,Z1788⟩,⟨(R Z2607 u122 122),(R Z7193 u80 80),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3805⟩,⟨⟨Z776,(R (R Z5142 u20 20) u84 84),Z776,Z776⟩,⟨Z1962,(R (R Z5814 u107 107) u120 120),Z1962,Z1962⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7488 u55 55) u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4137 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R Z5279 u107 107),Z1182,Z1182⟩,⟨Z2209,Z6858,Z2209,Z2209⟩,Z3339⟩,⟨⟨(R u71 Z322 71),(R (R Z4908 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5606,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2429,(R Z7036 u55 55),Z2429,Z2429⟩,Z3627⟩,⟨⟨Z626,(R (R Z5060 u20 20) u84 84),Z626,Z626⟩,⟨Z1828,(R Z5728 u117 117),Z1828,Z1828⟩,⟨Z2657,Z7246,Z2657,Z2657⟩,Z3860⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z5850 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2937 57),Z7700,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4777 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1361,(R Z5303 u117 117),Z1361,Z1361⟩,⟨Z2310,(R Z6890 u74 74),Z2310,Z2310⟩,Z3390⟩,⟨⟨(R u7 Z340 7),(R Z4928 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1712,(R Z5628 u117 117),Z1712,Z1712⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z7075 u74 74) u80 80),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3707⟩,⟨⟨Z676,(R (R (R Z5093 u20 20) u84 84) u107 107),Z676,Z676⟩,⟨(R u108 Z1859 108),(R Z5756 u107 107),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2677,Z7285,Z2677,Z2677⟩,Z3882⟩,⟨⟨Z961,(R (R (R Z5179 u20 20) u84 84) u117 117),Z961,Z961⟩,⟨Z2038,(R Z6713 u74 74),Z2038,Z2038⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7789,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4359 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4841 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5465,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2354 62),Z6924,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3469⟩,⟨⟨(R u1 Z401 1),Z4991,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1750,Z5661,Z1750,Z1750⟩,⟨(R u121 Z2542 121),(R Z7146 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1923 u117 117),(R Z5790 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2744 u61 61),(R Z7456 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4018 u76 76)⟩,⟨⟨Z1079,Z5235,Z1079,Z1079⟩,⟨Z2074,(R Z6743 u74 74),Z2074,Z2074⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7852 u55 55),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),Z5262,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u44 44),(R Z6786 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u126 Z3303 126)⟩,⟨⟨Z295,(R (R Z4880 u76 76) u120 120),Z295,Z295⟩,⟨Z1606,(R Z5504 u117 117),Z1606,Z1606⟩,⟨Z2401,Z7007,Z2401,Z2401⟩,Z3579⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5032 u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1797,Z5709,Z1797,Z1797⟩,⟨Z2633,(R Z7199 u80 80),Z2633,Z2633⟩,Z3826⟩,⟨⟨Z782,(R (R Z5146 u20 20) u84 84),Z782,Z782⟩,⟨Z1968,(R Z5820 u120 120),Z1968,Z1968⟩,⟨(R (R Z2876 u120 120) u127 127),Z7603,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u20 20),Z5285,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2279 108),Z6866,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3353⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1672 1),Z5612,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7044 u74 74),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3647⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1837,(R Z5734 u117 117),Z1837,Z1837⟩,⟨Z2661,Z7263,Z2661,Z2661⟩,Z3864⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5165 u20 20) u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u71 Z2010 71),(R Z5858 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7709,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4178 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4805 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 Z1374 92),(R Z5310 u120 120),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2320 u61 61),(R Z6895 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3425⟩,⟨⟨(R u7 Z344 7),(R Z4934 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1723,(R Z5634 u117 117),Z1723,Z1723⟩,⟨(R u108 Z2491 108),(R Z7098 u74 74),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3713⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5097 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1867,Z5761,Z1867,Z1867⟩,⟨Z2694,(R Z7300 u80 80),Z2694,Z2694⟩,Z3886⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5184 u20 20) u84 84) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2047,Z6724,Z2047,Z2047⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7801,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4846 u76 76) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5471,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u62 Z2362 62),(R Z6939 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3477⟩,⟨⟨(R u65 Z431 65),Z5005,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1754,(R Z5672 u107 107),Z1754,Z1754⟩,⟨Z2560,(R Z7156 u74 74),Z2560,Z2560⟩,Z3760⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,(R Z5794 u107 107),Z1931,Z1931⟩,⟨(R u62 Z2777 62),(R Z7463 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R Z1101 u18 18),Z5239,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2080 u120 120),(R Z6749 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u108 Z3114 108),(R (R Z4610 u107 107) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24919 ok24919)
