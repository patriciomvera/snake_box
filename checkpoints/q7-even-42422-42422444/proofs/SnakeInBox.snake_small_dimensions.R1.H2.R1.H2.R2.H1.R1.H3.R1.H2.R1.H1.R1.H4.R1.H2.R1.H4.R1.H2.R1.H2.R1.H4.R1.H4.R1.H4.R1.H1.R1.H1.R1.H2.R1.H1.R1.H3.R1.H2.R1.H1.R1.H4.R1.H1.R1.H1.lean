import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s39004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 127556906319946) (lf 57349)) (node (lf 126456052375714) (lf 100059450884140) (lf 126456052375714) (lf 126456052375714)) (node (lf 128656686538946) (lf 8855491103254022799424) (lf 128656686538946) (lf 128656686538946)) (node (lf 131407411765419) (lf 1130514568285077542) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918820095555379332) (lf 475147) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 91882494649641645491159056) (lf 1080981565829988396) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 102762974726248130400632900) (lf 1117004865827717196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 693629111553441800) (lf 974931) (lf 974931))) (node (node (lf 1745045) (lf 1116978477548388380) (lf 1745045) (lf 1745045)) (node (lf 94905178124558541550665754) (lf 8265096208204882935862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843240136) (lf 136353804124246) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17249018081) (lf 8781559983183671934988) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 136349911810076) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 1117010363385823290) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 1130485979237498892) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 882796790993436704) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 128654538793122) (lf 123151745237036) (lf 128654538793122) (lf 128654538793122)) (node (lf 1062970472097464516) (lf 8855392028460266979400) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315497005) (lf 101166881923120) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695919) (lf 15301640203) (lf 1695919) (lf 1695919)) (node (lf 1515699) (lf 15301640236) (lf 1515699) (lf 1515699)) (node (lf 52232775720983) (lf 131955086458956) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 7969786148149640167432) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 900805693421453340) (lf 14429905047) (lf 14429905047)) (node (lf 96111964126363120197550110) (lf 8486511180285328752694) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 9150612004428334268512) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 7010456384819777716246) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 112155286781992) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 16107044922) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062977070778040516) (lf 137998641659924) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3260721) (lf 999910174259494944) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 1080969471201902636) (lf 3288719403) (lf 3288719403)) (node (lf 1827023) (lf 9150593976835685220424) (lf 1827023) (lf 1827023)) (node (lf 13503521126143666798638) (lf 138003608961118) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1204243) (lf 85765799641116) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1026920777309962294) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 8634085149367948017748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684649324680) (lf 7896161312436369653788) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1441187619047702576) (lf 1008911876090232890) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12913153249393488019486) (lf 8855491124144743727206) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211535) (lf 1044931880639922198) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 8633995066380284166208) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130514567211335702) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 909828291207708714) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490069641) (lf 10469212171) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 1035940071326973996) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473472743178256) (lf 8486457149184428113996) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1974385) (lf 1130525566756962392) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 1026938369496268886) (lf 14564384981) (lf 14564384981)) (node (lf 1007707) (lf 855760899175350284) (lf 1007707) (lf 1007707))) (node (node (lf 10470252690) (lf 1008892084881145884) (lf 10470252690) (lf 10470252690)) (node (lf 1663171) (lf 1008918473160097850) (lf 1663171) (lf 1663171)) (node (lf 6510288929) (lf 1130488177992351752) (lf 6510288929) (lf 6510288929)) (node (lf 3195163) (lf 855768595756744730) (lf 3195163) (lf 3195163))) (node (node (lf 30239724216359) (lf 131948912263208) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1008911876090445888) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 137999849668640) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391829) (lf 7969876242132420296752) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548869) (lf 3408225) (lf 127558248497246) (lf 548869)) (node (lf 162730472685576) (lf 963870381587218476) (lf 162730472685576) (lf 162730472685576)) (node (lf 5167996941) (lf 7822338331533634011208) (lf 5167996941) (lf 5167996941)) (node (lf 9224435015574619766954) (lf 138004279902246) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 253969) (lf 918844280247222279) (lf 253969) (lf 253969)) (node (lf 131954281685166) (lf 128649974726700) (lf 131954281685166) (lf 131954281685166)) (node (lf 119311307530437) (lf 9150593979034708475980) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 747672307484590088) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 7896071240443822080028) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 8855392018564662329398) (lf 4362575931) (lf 4362575931)) (node (lf 52232909905995) (lf 1117015860944044122) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248821441) (lf 7010456383720266088468) (lf 17248821441) (lf 17248821441))) (node (node (lf 120956816408716) (lf 109955994976296) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182403) (lf 128649974726714) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 1130496974353940492) (lf 15772442819) (lf 15772442819)) (node (lf 3457321) (lf 111063023042592) (lf 3457321) (lf 3457321)))) (node (node (node (lf 106663500726404) (lf 3260783) (lf 106663500726404) (lf 106663500726404)) (node (lf 33538393350187) (lf 131948912001068) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854107422429315212) (lf 8265105225299742343240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 1130511270421233712) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731789) (lf 16107044875) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1080992560946429996) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 8412679184486756958292) (lf 14564384979) (lf 14564384979)) (node (lf 958549) (lf 999900281473581064) (lf 958549) (lf 958549))) (node (node (lf 12416376981) (lf 9150485866255372320796) (lf 12416376981) (lf 12416376981)) (node (lf 106115691372719) (lf 123157516910646) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820701) (lf 126458870415456) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 101165136347158) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 475176) (lf 14966579355) (lf 14966579355)) (node (lf 14430052547) (lf 7896107289032050409536) (lf 14430052547) (lf 14430052547)) (node (lf 13208400242012121219110) (lf 1130507970007253012) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359035) (lf 7453250308979743342630) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 954873077803057196) (lf 3154468903) (lf 3154468903)) (node (lf 6510207049) (lf 9150611991234194735176) (lf 6510207049) (lf 6510207049)) (node (lf 132507192090831) (lf 1130511271360757822) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5570224147) (lf 954848888547016732) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 8634103163766457532500) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 7231790286609372577804) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50029725442067) (lf 8486457122796149047324) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197744817) (lf 1080969471201902650) (lf 141300197744817) (lf 141300197744817)) (node (lf 123160269340878) (lf 9150666053121420951658) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326223) (lf 999900282413105174) (lf 3326223) (lf 3326223))) (node (node (lf 1466531) (lf 13690830888) (lf 1466531) (lf 1466531)) (node (lf 5973286921) (lf 7896161332227578953792) (lf 5973286921) (lf 5973286921)) (node (lf 9076870068535266394278) (lf 1130534358420930582) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 1071957877793341482) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 100059182366727) (lf 352267) (lf 352267)) (node (lf 8781505959783715651750) (lf 13690830892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 116561923440716) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363561) (lf 138004683096174) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981046450943836164) (lf 819740900128636956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 9150485880549023481910) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043081) (lf 8412724221582542372950) (lf 136903762043081) (lf 136903762043081)) (node (lf 893021) (lf 7453232280287582666764) (lf 893021) (lf 893021))) (node (node (lf 18143888236557) (lf 10469720092) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1080976068271767610) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942040) (lf 1130500272620437512) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 7453232287984164061210) (lf 3375389) (lf 3375389))) (node (node (lf 56628540137507) (lf 1053965465221333032) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979607107) (lf 12885639232) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 138001460477984) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 882809992917844030) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 8781532989073698357310) (lf 286731)) (node (lf 32438613270563) (lf 1080963973643681836) (lf 32438613270563) (lf 32438613270563)) (node (lf 5167947789) (lf 8633995070778330677320) (lf 5167947789) (lf 5167947789)) (node (lf 7315742821) (lf 1130507971483648042) (lf 7315742821) (lf 7315742821))) (node (node (lf 385055) (lf 14227767307) (lf 385055) (lf 385055)) (node (lf 131954281685136) (lf 1035951066443415596) (lf 131954281685136) (lf 131954281685136)) (node (lf 119311307415701) (lf 9150611993433217990732) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023651) (lf 6272640657369000624136) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 8486367050803601473564) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575901) (lf 8265105215404137693238) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357961290) (lf 15435874394) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 972858889278324756) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 128649974349864) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 1053965465221333050) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134604257418382426180) (lf 138001058463756) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260715) (lf 130854232637472) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 918839882200645676) (lf 59926672416781) (lf 59926672416781)) (node (lf 778319) (lf 9150548940839411433544) (lf 778319) (lf 778319)) (node (lf 1957999) (lf 127555160989744) (lf 1957999) (lf 1957999))) (node (node (lf 139273) (lf 85765799608348) (lf 139273) (lf 139273)) (node (lf 34638307581975) (lf 16107044908) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384919) (lf 117661971955796) (lf 14564384919) (lf 14564384919)) (node (lf 8121147447) (lf 1044939576281907208) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139159) (lf 918820091930968092) (lf 14564139159) (lf 14564139159)) (node (lf 105565935550622) (lf 128655075131446) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101304989) (lf 131956428636256) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449))) (node (node (lf 999903581552459926) (lf 1026926274868150312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909065) (lf 8855337980866691924032) (lf 15503909065) (lf 15503909065)) (node (lf 128108608643239) (lf 1130534358286712852) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277119) (lf 882806693175001126) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1080973869248479276) (lf 7449468967) (lf 7449468967)) (node (lf 7583932489) (lf 128656283091016) (lf 7583932489) (lf 7583932489)) (node (lf 131407411994831) (lf 138004280098878) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013707411) (lf 1026906483658686492) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 8486367065097252634678) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 8634112170965712289876) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456473) (lf 1044916486805815308) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85231410240267290920763402) (lf 116558702215196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750441922736) (lf 954873077803057210) (lf 140750441922736) (lf 140750441922736)) (node (lf 1008928926440472734) (lf 137999045009434) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277077) (lf 8191210135125922136086) (lf 3277077) (lf 3277077))) (node (node (lf 15235080355) (lf 1053958868151468072) (lf 15235080355) (lf 15235080355)) (node (lf 15638143177) (lf 8634031095177303195712) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803303) (lf 1130500273828397082) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490125) (lf 882806693846089776) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42334217805837) (lf 360459) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605737) (lf 1026937269984591916) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 8634040108973627719756) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837160) (lf 630578716770140168) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 918834385582129206) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 123159664394326) (lf 15101272277) (lf 15101272277)) (node (lf 2105595) (lf 855785093665898508) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025429) (lf 9150593952646429409308) (lf 33537051025429) (lf 33537051025429)) (node (lf 55530505183301) (lf 1008922871206674490) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 1130514566271811592) (lf 1859683) (lf 1859683)) (node (lf 3211553) (lf 855785094605422618) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120682653817520134) (lf 1053967664244621352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 8855446067257749012544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 16846225440) (lf 61030076801067) (lf 61030076801067)) (node (lf 3178841) (lf 127556101013566) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 1044953873959813188) (lf 548899)) (node (lf 90068884532267570048622602) (lf 112155286781996) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849485) (lf 954873078205808712) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194637) (lf 1130525563669954602) (lf 7584194637) (lf 7584194637))) (node (node (lf 1433745) (lf 737287) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 15033172012) (lf 1466531) (lf 1466531)) (node (lf 990909030104334484) (lf 8855491109851092566092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056403) (lf 8781397851398063046664) (lf 2056403) (lf 2056403))) (node (node (lf 12282159251) (lf 105563585773596) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244527) (lf 1008906378532306998) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321755) (lf 16107044954) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 1044939577087213588) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 1026920777309929512) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 15301640250) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241507) (lf 138004279689228) (lf 15638241507) (lf 15638241507)) (node (lf 3522861) (lf 972885277557686304) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 1008911876090232876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 1080973869248626760) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897103) (lf 138002266783818) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9731940489) (lf 85767947091996) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 918834384642457654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716439) (lf 1080980466318393428) (lf 16577716439) (lf 16577716439)) (node (lf 16712130791) (lf 5534689831825006821388) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139145) (lf 8633995046589074866204) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 918839882200645690) (lf 1581121) (lf 1581121)) (node (lf 1008927826794610844) (lf 128658162139236) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244301) (lf 1044928582104989718) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976808796176) (lf 1008916274136809512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663258818) (lf 918839883140268096) (lf 126457663258818) (lf 126457663258818)) (node (lf 16577798375) (lf 1130496975025029142) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 127555698212902) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 963882476215304236) (lf 12819243183) (lf 12819243183)) (node (lf 12396644405983100600336) (lf 7896161338824648720460) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 8855513644349823500462) (lf 1130522267282505802) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 1116978477548273692) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7527172402059630149686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 128657088397396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1121531562716496056) (lf 828747003226963980) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 87421711769747) (lf 8634040082585348653084) (lf 87421711769747) (lf 87421711769747)) (node (lf 1614019) (lf 1117002666804314170) (lf 1614019) (lf 1614019)) (node (lf 53332690018337) (lf 138004682154094) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 8781623039076013375510) (lf 3277079) (lf 3277079))) (node (node (lf 1876101) (lf 1053959967663112232) (lf 1876101) (lf 1876101)) (node (lf 119310502109321) (lf 8265105220901695832128) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 1130514567479771162) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260753) (lf 127555698294832) (lf 3260753) (lf 3260753)))) (node (node (node (lf 86321394720901) (lf 1080963973643681803) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446953) (lf 14227767340) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1008918473160212556) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804336) (lf 7453115184498247565320) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1286293) (lf 85767947239452) (lf 1286293) (lf 1286293)) (node (lf 34638710399003) (lf 8855355989767643299894) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930377) (lf 8855491115348650704982) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105565) (lf 127555697999884) (lf 2105565) (lf 2105565))) (node (node (lf 51129505521677) (lf 126454307012636) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926090784102505085681668) (lf 14227767354) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024035) (lf 1130534357481406472) (lf 6913024035) (lf 6913024035)) (node (lf 3391779) (lf 1044939577489866778) (lf 3391779) (lf 3391779))) (node (node (lf 127005875298467) (lf 1080992560946429992) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263389532354) (lf 8855464081656258527296) (lf 113263389532354) (lf 113263389532354)) (node (lf 109412288176133265261609002) (lf 101166210785318) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391835) (lf 999906881764573252) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3277151) (lf 999917876880851032) (lf 90117)) (node (lf 126456052433063) (lf 864791188308672556) (lf 126456052433063) (lf 126456052433063)) (node (lf 1679437) (lf 128655746220096) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 1130522264866586662) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112159850864772) (lf 900825483422728199) (lf 112159850864772) (lf 112159850864772)) (node (lf 132504104607919) (lf 1117010363385823276) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726248130400632852) (lf 13690945612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007715) (lf 6125012661583527231496) (lf 1007715) (lf 1007715))) (node (node (lf 10537312389) (lf 10469457948) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 8412670160794827784246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52233044189259) (lf 1026943867054456922) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018049) (lf 8191327223218675843084) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572181645) (lf 100059182366760) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571876035) (lf 14362001466) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 1130488178260787212) (lf 15772475619) (lf 15772475619)) (node (lf 3309863) (lf 101166881308704) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 15704899755) (lf 125351036928044) (lf 15704899755) (lf 15704899755)) (node (lf 990904631520952460) (lf 9150539933640156676168) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016382146554406048989228) (lf 138001058758704) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113261375897744) (lf 15435874315) (lf 113261375897744) (lf 113261375897744)) (node (lf 1466517) (lf 1053968763756265516) (lf 1466517) (lf 1466517)) (node (lf 12618104422856315822162) (lf 136353133035596) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1126035161941164210) (lf 855785093397463048) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 118209782145171) (lf 8412616103305648078876) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732417495893935505438) (lf 8634085132875273601078) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321741) (lf 125359358771296) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 8191048005539336503318) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 116553870164008) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 16643981370) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1130494775867523092) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 999917870841004064) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 3288719399) (lf 1116998268757737516) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 123158724870216) (lf 1958095) (lf 1958095)) (node (lf 13503521126143398363182) (lf 16846225592) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1543675923) (lf 864776894657429532) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1053942375476838454) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 8855446078252865290324) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 6493920523659648335884) (lf 16577650871) (lf 16577650871))) (node (node (lf 118759605059720) (lf 954848888949997596) (lf 118759605059720) (lf 118759605059720)) (node (lf 1441187619047702560) (lf 1026926274868150330) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12913148743045081579550) (lf 128658296356966) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244303) (lf 855785094336987158) (lf 3244303) (lf 3244303))) (node (node (lf 10699552943005631823907) (lf 954875276826345512) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 5973286981) (lf 8855355995265201438784) (lf 5973286981) (lf 5973286981)) (node (lf 135805726941351) (lf 1130522263792844822) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260741) (lf 972878685991010346) (lf 3260741) (lf 3260741)))) (node (node (node (lf 109960827576452) (lf 3892641803) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819226791) (lf 1053954470104891436) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 8634031101774372962380) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 1130534362850115672) (lf 7584210993) (lf 7584210993))) (node (node (lf 46731190509587) (lf 7527091322972686172188) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526455) (lf 8412616117599299239990) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509769) (lf 1053959967663145046) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007675) (lf 972854491231813644) (lf 1007675) (lf 1007675))) (node (node (lf 10604470418) (lf 1026906483659063324) (lf 10604470418) (lf 10604470418)) (node (lf 1728707) (lf 1026932871938015290) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517664) (lf 137997836353544) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244315) (lf 972862187813208090) (lf 3244315) (lf 3244315))) (node (node (lf 56628003282983) (lf 737320) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829040083011) (lf 1026926274868363328) (lf 58829040083011) (lf 58829040083011)) (node (lf 1117020816129425608) (lf 138000118136864) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424597) (lf 1044942877501194288) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155655) (lf 3440993) (lf 1071978769453793374) (lf 155655)) (node (lf 162730942472200) (lf 100061598367788) (lf 162730942472200) (lf 162730942472200)) (node (lf 42336231399437) (lf 7896125307828606435400) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444022773874507946) (lf 1130534359494672422) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 647185) (lf 963880277192015879) (lf 647185) (lf 647185)) (node (lf 131953275027600) (lf 131948912263212) (lf 131953275027600) (lf 131953275027600)) (node (lf 121510330785989) (lf 123158993305676) (lf 121510330785989) (lf 121510330785989)) (node (lf 679987) (lf 101164196823048) (lf 679987) (lf 679987))) (node (node (lf 30238650327059) (lf 864776896402423836) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094124077) (lf 9150539923744552026166) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 15033172058) (lf 52232909905947) (lf 52232909905947)) (node (lf 1157561459784024256) (lf 7969687075554907602964) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 990878240020267148) (lf 112155286667304) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747322053) (lf 131948912263226) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442787) (lf 792710508083281932) (lf 15772442787) (lf 15772442787)) (node (lf 3522857) (lf 118759604551712) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 136347495383084) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097415308) (lf 8412679177889687191624) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177957) (lf 1130514568956166192) (lf 16175177957) (lf 16175177957))) (node (node (lf 139277) (lf 16643981323) (lf 139277) (lf 139277)) (node (lf 34638307680295) (lf 1117021358502264876) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967054551) (lf 8634040113371674230868) (lf 14967054551) (lf 14967054551)) (node (lf 2023543) (lf 127555697967112) (lf 2023543) (lf 2023543))) (node (node (lf 14563860629) (lf 109961632350236) (lf 14563860629) (lf 14563860629)) (node (lf 106115691372703) (lf 125356540198966) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241755165) (lf 8855491120846208843872) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 972859988789952534) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 918839882200645672) (lf 12819095703) (lf 12819095703)) (node (lf 15503794371) (lf 900825484630753344) (lf 15503794371) (lf 15503794371)) (node (lf 1612353544697692198) (lf 1130514567077117972) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3391803) (lf 1044928583178731558) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (node (lf 4228243499) (lf 1008916274136809516) (lf 4228243499) (lf 4228243499)) (node (lf 7583948873) (lf 125357748158536) (lf 7583948873) (lf 7583948873)) (node (lf 132507192090799) (lf 1130514569895690302) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5570256915) (lf 963856087935975452) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669463) (lf 7896071254737473241142) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 8855464092651374805076) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307161204) (lf 7453151215494289850380) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738724379) (lf 8634031075386093895708) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624272048) (lf 1116998268757737530) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008928926440472734) (lf 131957099724906) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178773) (lf 127555698081814) (lf 3178773) (lf 3178773))) (node (node (lf 1859747) (lf 963886874261880872) (lf 1859747) (lf 1859747)) (node (lf 14564270277) (lf 8265096213702441074752) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 137999044313114) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244363) (lf 7453340383171314171946) (lf 3244363) (lf 3244363)))) (node (node (node (lf 614411) (lf 100059182366731) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 963886874261880876) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 963882476483821644) (lf 5839151123) (lf 5839151123)) (node (lf 132507192074417) (lf 5460866824533992112136) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10537312403) (lf 8264961085922410414108) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 109963377180726) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384969) (lf 8634085150467459645526) (lf 14564384969) (lf 14564384969)) (node (lf 892989) (lf 1044926382410612748) (lf 892989) (lf 892989))) (node (node (lf 33537319477275) (lf 8412724189696705167388) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 13690830906) (lf 1613893) (lf 1613893)) (node (lf 140752589668572) (lf 138001058430984) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391773) (lf 828755800259641370) (lf 3391773) (lf 3391773))) (node (node (lf 56628540203047) (lf 1080987063388209192) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 8412724209487914467392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 138002265882656) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408215) (lf 909831590682116158) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 8191327250706466537534) (lf 548875)) (node (lf 58827831877675) (lf 12214255660) (lf 58827831877675) (lf 58827831877675)) (node (lf 7315496973) (lf 9150503904843137646664) (lf 7315496973) (lf 7315496973)) (node (lf 7315742797) (lf 1130511270018580522) (lf 7315742797) (lf 7315742797))) (node (node (lf 647199) (lf 14362001419) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 1053965465221333036) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217476) (lf 125358016593996) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023635) (lf 828753600028393480) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238822162438) (lf 8633941003393546321948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094009373) (lf 8412679167994082541622) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 1080992560946430042) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 999880487445200916) (lf 3219847) (lf 3219847))) (node (node (lf 2214846487) (lf 131948911886376) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 1080987063388209210) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603345246266892386) (lf 1130507969470382092) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3391789) (lf 972881979022753824) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 11068316686594672508940) (lf 954868679756480556) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 909391) (lf 117661166649416) (lf 909391) (lf 909391)) (node (lf 62129856929895) (lf 138004279984176) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288604689) (lf 864776894657396764) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 16643981356) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967038163) (lf 1008922871206723668) (lf 14967038163) (lf 14967038163)) (node (lf 7986798679) (lf 7453367386077380771848) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416360585) (lf 8265060165114212745244) (lf 12416360585) (lf 12416360585)) (node (lf 105565935485086) (lf 131953610063926) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832804045) (lf 136354475212896) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 7453232285785140805654) (lf 3326217) (lf 3326217))) (node (node (lf 35736342749213) (lf 12885426216) (lf 35736342749213) (lf 35736342749213)) (node (lf 15503909059) (lf 9150485886046581620800) (lf 15503909059) (lf 15503909059)) (node (lf 135805726957799) (lf 1130488178931875862) (lf 135805726957799) (lf 135805726957799)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 1117002666804314156) (lf 7449600047) (lf 7449600047)) (node (lf 7584096333) (lf 9150666034429723279432) (lf 7584096333) (lf 7584096333)) (node (lf 131407411994799) (lf 1130534361105285182) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161191059) (lf 1035913683047645212) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 8633941017687197483062) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 126458065109076) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186392) (lf 8781316788803793485836) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85232590831888008332066826) (lf 963856088204754972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441873584) (lf 109957203165242) (lf 140750441873584) (lf 140750441873584)) (node (lf 122609909481630) (lf 138001460928574) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162391) (lf 1044939577221431318) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 1080980466318344232) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 8855392024062220468288) (lf 14564270217) (lf 14564270217)) (node (lf 132506789404873) (lf 138001058578458) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178833) (lf 909828291610361904) (lf 3178833) (lf 3178833)))) (node (node (node (lf 80999653353768227677749252) (lf 100059450884103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 1053958868151468076) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 8855401037858544992332) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014896) (lf 6124949611188743929864) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117108525670547) (lf 864776894657544220) (lf 117108525670547) (lf 117108525670547)) (node (lf 2039993) (lf 8265060179407863906358) (lf 2039993) (lf 2039993)) (node (lf 136903762026697) (lf 9150611998930776129622) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056429) (lf 882806691430170636) (lf 2056429) (lf 2056429))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1053958868151468090) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1130522262853320712) (lf 6913040483) (lf 6913040483)) (node (lf 3244321) (lf 882806692369694746) (lf 3244321) (lf 3244321))) (node (node (lf 88859811120685952419553286) (lf 1080989262411497512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113813212455107) (lf 9150593972437638709312) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 138004682096672) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277145) (lf 1071961177267748926) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 8191327257303536304202) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 116553870164012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 8265096218100487585864) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194605) (lf 138004279935018) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695889) (lf 737291) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 1053967664244621356) (lf 1466515) (lf 1466515)) (node (lf 990910679573102740) (lf 9150639015030982262860) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056371) (lf 8781415865796572561416) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 7527172387765978988572) (lf 14429642899) (lf 14429642899)) (node (lf 35738356244511) (lf 1026920777310224438) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869909) (lf 16643981402) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 1044953870738587668) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 1116992771199516712) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 15435874362) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789637) (lf 1130534357749841932) (lf 15369789637) (lf 15369789637)) (node (lf 3178801) (lf 999906875724562464) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 1026926274868150316) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1695947) (lf 1117002666804461640) (lf 1695947) (lf 1695947)) (node (lf 61030076833871) (lf 118759604789336) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879456909) (lf 1008892084880736284) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 954863182198292534) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967038103) (lf 1117009263874228308) (lf 14967038103) (lf 14967038103)) (node (lf 16712130775) (lf 5682263784414951669772) (lf 16712130775) (lf 16712130775))) (node (node (lf 101165137297544) (lf 8855355975473992138780) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356260897) (lf 954868679756480570) (lf 35738356260897) (lf 35738356260897)) (node (lf 1826911) (lf 9150666049822886068324) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 7010555464011580047382) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884652048) (lf 1035937872303685672) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126458200129730) (lf 8265060184905422045248) (lf 126458200129730) (lf 126458200129730)) (node (lf 15638257831) (lf 1130500273559961622) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 1071957877524906022) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205152083120300038) (lf 3506557) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040468655) (lf 112156226453548) (lf 16040468655) (lf 16040468655)) (node (lf 12396716463577138528272) (lf 954875277229064268) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1080995317913600174) (lf 1130525565817438282) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12013756563) (lf 10469343260) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7822320307239519846454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498056) (lf 9150666041026793046100) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058409375531192) (lf 7010456379322219577356) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 86871888846994) (lf 8855401011470265925660) (lf 86871888846994) (lf 86871888846994)) (node (lf 13624713411) (lf 13422362682) (lf 13624713411) (lf 13624713411)) (node (lf 6510338081) (lf 1130480481410842632) (lf 6510338081) (lf 6510338081)) (node (lf 3293463) (lf 8781650060673777647638) (lf 3293463) (lf 3293463))) (node (node (lf 15302148228) (lf 14362001448) (lf 15302148228) (lf 15302148228)) (node (lf 128106595131529) (lf 8412679173491640680512) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 1130525562596212762) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293521) (lf 1071957878195994672) (lf 3293521) (lf 3293521)))) (node (node (node (lf 112710479126669) (lf 12214255623) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 1008923970718318636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51132995625029) (lf 1026932871938129996) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011597586608) (lf 5682272789415183171592) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14295474325) (lf 1008892084880883740) (lf 14295474325) (lf 14295474325)) (node (lf 34638576115739) (lf 112162400469046) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272265) (lf 128657222615126) (lf 15101272265) (lf 15101272265)) (node (lf 1941725) (lf 7453340366678639755276) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663781805736280084) (lf 8855491083462813499420) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681079912863791333380) (lf 117653784674362) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 666609718516678668) (lf 15504023779) (lf 15504023779)) (node (lf 3162407) (lf 8191327230915257237530) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 15704342568) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576194228418) (lf 125357211287616) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 109412288167125515646877738) (lf 101166210834470) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3440987) (lf 127556503666756) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 127557845844056) (lf 155653)) (node (lf 26940786663433) (lf 918834384642424876) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996997) (lf 131954281152576) (lf 5167996997) (lf 5167996997)) (node (lf 9224444023324234498218) (lf 1130525563401519142) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112160656195725) (lf 1053947873035026439) (lf 112160656195725) (lf 112160656195725)) (node (lf 132504104607889) (lf 14362001452) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726246480931749908) (lf 8412724216084984234060) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007699) (lf 6272586614173472079880) (lf 1007699) (lf 1007699))) (node (node (lf 117108525670533) (lf 7527136358968959959068) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178115550791936065562) (lf 8486457137089800208438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189211) (lf 1053965465221333082) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248952545) (lf 1044953870201716748) (lf 17248952545) (lf 17248952545))) (node (node (lf 86321998758028) (lf 3892674600) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 123151745499194) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 137998104789004) (lf 15504007363) (lf 15504007363)) (node (lf 3326247) (lf 104465953177632) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 15704875170) (lf 126450682773548) (lf 15704875170) (lf 15704875170)) (node (lf 1062962225558880396) (lf 116561655005256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177963) (lf 855780694075883568) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 1080992560946429959) (lf 1187857) (lf 1187857)) (node (lf 1515669) (lf 1080990361923141676) (lf 1515669) (lf 1515669)) (node (lf 103367511432038939215151126) (lf 963886874530332756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 882806691161735176) (lf 991349) (lf 991349))) (node (node (lf 963870386419851410) (lf 8633977032190565351452) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11732417495893667069982) (lf 8855446061760190873654) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321693) (lf 8634112177562782056544) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 1044919786011836438) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 128649974464552) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 7527172407557188288576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365607) (lf 1130496974890811412) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359031) (lf 127557845057568) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 12885426220) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 8634103157169387765832) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 130854232694894) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812111379) (lf 900805692213264412) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 12214288438) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 9150593983432754987092) (lf 53332287348821) (lf 53332287348821)) (node (lf 1117028512710705334) (lf 828743704692031500) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118759605043336) (lf 8265096193911231774748) (lf 118759605043336) (lf 118759605043336)) (node (lf 1441187618913386528) (lf 1035933474257109050) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025162959) (lf 131956831289446) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260687) (lf 882806692101259286) (lf 3260687) (lf 3260687))) (node (node (lf 1368227) (lf 1008918473160097832) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 9150503900445091135552) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 1130525562327777302) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 999900283755282474) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106507) (lf 327687) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1080976068271767596) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 8855392030659290234956) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171696) (lf 138004280361054) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 46731190509573) (lf 7822239228152575868956) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515703) (lf 8633977046484216512566) (lf 1515703) (lf 1515703)) (node (lf 136904298930391) (lf 1117010363385856086) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056427) (lf 828753600296828940) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 1053928081825939484) (lf 1286173) (lf 1286173)) (node (lf 1859779) (lf 1035940071326974010) (lf 1859779) (lf 1859779)) (node (lf 1153045214564942040) (lf 1130494775062216712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083))) (node (node (lf 56628540153895) (lf 1026943867054456872) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 1035933474257322048) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465800) (lf 138000520839200) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473749) (lf 1044953872617635888) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548871) (lf 3490145) (lf 130857454469230) (lf 548871)) (node (lf 1400875) (lf 1008906378532012076) (lf 1400875) (lf 1400875)) (node (lf 6241755205) (lf 918844281186779208) (lf 6241755205) (lf 6241755205)) (node (lf 1941613) (lf 1130500274902138922) (lf 1941613) (lf 1941613))) (node (node (lf 253963) (lf 1008916274136809479) (lf 253963) (lf 253963)) (node (lf 1080969475564880016) (lf 737324) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 117112149942421) (lf 8634103159368411021388) (lf 117112149942421) (lf 117112149942421)) (node (lf 111830139851395718072385586) (lf 972852292208558088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47832447049751) (lf 8265006121918684200988) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 116560447045686) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 1053967664244621402) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 101165002129428) (lf 3162371) (lf 3162371))) (node (node (lf 120956816359564) (lf 116553870049320) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907840344261) (lf 737338) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 792710508485935116) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 122058139484192) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 59926672416811) (lf 475180) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 8634040106774604464200) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 1130522265537675312) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731785) (lf 85764860084252) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680279) (lf 15704342572) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110881943) (lf 8855401042256591503444) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 1071957875511640072) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376969) (lf 7822338307344378200092) (lf 12416376969) (lf 12416376969)) (node (lf 864796144030826654) (lf 126456051843126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 128657893703776) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 127553415413782) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 954868679756480552) (lf 14966579351) (lf 14966579351)) (node (lf 14430101705) (lf 8265042170506912530496) (lf 14430101705) (lf 14430101705)) (node (lf 131407277777123) (lf 1130522263658627092) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440955) (lf 828759099599880230) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1026930672914726956) (lf 7449468971) (lf 7449468971)) (node (lf 7584096335) (lf 8634112164368642523208) (lf 7584096335) (lf 7584096335)) (node (lf 132507192058063) (lf 1130522266477199422) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659219) (lf 85767947124764) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 8265006136212335362102) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 9150611997831264501844) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 7969660049559096819724) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738740763) (lf 8855392004271011168284) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231119024) (lf 12885426234) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123160269340830) (lf 136355146301546) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195157) (lf 1071957876451164182) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 116554273030184) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 8412670166292385923136) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 1130494776270176282) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342667) (lf 8191210146121038413866) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 131948911886347) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 116554273030188) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 8265105227498765598796) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363505) (lf 5534653800828964536328) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220755) (lf 8412535038512355262492) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 7822338321638029361206) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 8855446079352376918102) (lf 16711885015) (lf 16711885015)) (node (lf 761917) (lf 828755799320117260) (lf 761917) (lf 761917))) (node (node (lf 51129505521691) (lf 8486511165991677591580) (lf 51129505521691) (lf 51129505521691)) (node (lf 46734143692867) (lf 963886874261880890) (lf 46734143692867) (lf 46734143692867)) (node (lf 140752589668568) (lf 1130507969201946632) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522845) (lf 1044928582373425178) (lf 3522845) (lf 3522845))) (node (node (lf 88858040197222780681601030) (lf 1117015860944044072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 8486511185782886891584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930565173291) (lf 138003205521440) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424599) (lf 972881985465417790) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 1044953873557159998) (lf 286739)) (node (lf 90067113590792198824411146) (lf 105557411708972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 112163608428616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 1130514568553513002) (lf 7315742765) (lf 7315742765))) (node (node (lf 81605370723245044590002182) (lf 125351037190155) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 1080987063388209196) (lf 3691405347) (lf 3691405347)) (node (lf 990910679573217428) (lf 8634112166567665778764) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023603) (lf 7231871349203642138632) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044239291965446) (lf 8855301932278463594524) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 8855401025763917086774) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 1117021358502264922) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227907) (lf 828753600833699860) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 360488) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 15033172026) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603345245797105732) (lf 1130514566540247052) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3440941) (lf 999903577189629984) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865974057410602) (lf 963875879145439276) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6375989323) (lf 1026930672914874440) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929871) (lf 1130534360165761072) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 270353) (lf 900805692213231644) (lf 270353) (lf 270353)) (node (lf 65425170161687) (lf 864791188308705334) (lf 65425170161687) (lf 65425170161687)) (node (lf 122609976631447) (lf 1035944469373599828) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 1044942874816839688) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563844233) (lf 8412634117704157593628) (lf 14563844233) (lf 14563844233)) (node (lf 864796144030826654) (lf 136351656640566) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 126459138850916) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 8781397859094644441110) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293661) (lf 918844280247222312) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503909071) (lf 109964048269376) (lf 15503909071) (lf 15503909071)) (node (lf 16040927463) (lf 137998775877654) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 972878685722574886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702699) (lf 13422362668) (lf 11879702699) (lf 11879702699)) (node (lf 7584096329) (lf 131954818023496) (lf 7584096329) (lf 7584096329)) (node (lf 1080995317913796814) (lf 1130514570298343492) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403111059) (lf 1053928081825562652) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 8855301946572114755638) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 8855491114249139077204) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315186360) (lf 5682272791614206427148) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590957989897477251082) (lf 8265105201110486532124) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 1026930672914726970) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 138002266234954) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 8781505945485701529622) (lf 3211543) (lf 3211543))) (node (node (lf 15235113123) (lf 14227767336) (lf 15235113123) (lf 15235113123)) (node (lf 15638012041) (lf 9150539929242110165056) (lf 15638012041) (lf 15638012041)) (node (lf 136904835915977) (lf 1130507970409906202) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211601) (lf 972878686393663536) (lf 3211601) (lf 3211601)))) (node (node (node (lf 81000833945388945089052676) (lf 864791188308672523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 1080980466318344236) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 828739306377019400) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295408787) (lf 918820090991296540) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 8412634131997808754742) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 125358687682646) (lf 14564368585) (lf 14564368585)) (node (lf 2056413) (lf 909828289194442764) (lf 2056413) (lf 2056413))) (node (node (lf 33537319477269) (lf 8634103132980131954716) (lf 33537319477269) (lf 33537319477269)) (node (lf 46734143692805) (lf 1080980466318344250) (lf 46734143692805) (lf 46734143692805)) (node (lf 7181475939) (lf 1130525561388253192) (lf 7181475939) (lf 7181475939)) (node (lf 3277089) (lf 127555698114586) (lf 3277089) (lf 3277089))) (node (node (lf 88859811120685952352403462) (lf 15301640232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 123158187999296) (lf 129206509478091) (lf 129206509478091)) (node (lf 58830516477995) (lf 1130496976098770982) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342681) (lf 909834889216999492) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1044957173836922968) (lf 1204357)) (node (lf 129204361715875) (lf 117653516009516) (lf 129204361715875) (lf 129204361715875)) (node (lf 121509793800333) (lf 8412670170690432434248) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 1130534359763107882) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433759) (lf 15033171979) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 1080989262411497516) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 128656551526476) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 828759097586614280) (lf 1859795) (lf 1859795))) (node (node (lf 12282224791) (lf 7822320292945868685340) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211759) (lf 12214550582) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869901) (lf 8486529217773582450784) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 6125012669280108625942) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 12214255656) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 1080992560946430010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1130485979774369812) (lf 15906709733) (lf 15906709733)) (node (lf 3211569) (lf 127556502716448) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 11068532865974057410572) (lf 1035933474257109036) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14966972619) (lf 13422510152) (lf 14966972619) (lf 14966972619)) (node (lf 13503521126143666995246) (lf 118759604838488) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11879456905) (lf 10469310492) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 100061598400566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068439) (lf 14227816532) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130743) (lf 666609712812425228) (lf 16712130743) (lf 16712130743))) (node (node (lf 118757323341960) (lf 9150503880653881835548) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356162593) (lf 963875879145439290) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 131956697071716) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 7969786155846221561878) (lf 3326221) (lf 3326221))) (node (node (lf 10625756967207516225552) (lf 1080973869248479272) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 126458200178888) (lf 8412634137495366893632) (lf 126458200178888) (lf 126458200178888)) (node (lf 16040911075) (lf 138001058545686) (lf 16040911075) (lf 16040911075)) (node (lf 3547567) (lf 1044953871946547238) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3539325) (lf 9731907717) (lf 9731907717)) (node (lf 11745452199) (lf 1008918473160097836) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473472877428752) (lf 8265096220299510841420) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1080995317645164718) (lf 138004280197194) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161240211) (lf 819740897981153308) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 7896107283534492270646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 131955623329876) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056315) (lf 7969687071156861091852) (lf 2056315) (lf 2056315))) (node (node (lf 86871888846994) (lf 9150548916650155622428) (lf 86871888846994) (lf 86871888846994)) (node (lf 14161584323) (lf 954875276826345530) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800609) (lf 1130484879457419272) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326231) (lf 747682203089240090) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 123151745499176) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 8855401031261475225664) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803273) (lf 138004279803930) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342673) (lf 7453340386469849055280) (lf 3342673) (lf 3342673)))) (node (node (node (lf 112710479093893) (lf 12214255627) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494582086001678942224) (lf 1026938369496236076) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133264076869) (lf 1053954470105006156) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007735) (lf 675614713043927048) (lf 1007735) (lf 1007735))) (node (node (lf 1220741) (lf 1026906483658801180) (lf 1220741) (lf 1220741)) (node (lf 34638576050203) (lf 7896161326730020814902) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 9150666042126304673878) (lf 16711950553) (lf 16711950553)) (node (lf 140754267504860) (lf 1044939576550342668) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85837127663781805736280076) (lf 128653330300956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115941660810297348) (lf 1008923970718318650) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772459235) (lf 666609718919331852) (lf 15772459235) (lf 15772459235)) (node (lf 3211559) (lf 1044953871141240858) (lf 3211559) (lf 3211559))) (node (node (lf 100067236438178) (lf 16107044904) (lf 100067236438178) (lf 100067236438178)) (node (lf 128656686547147) (lf 8634112159970596012096) (lf 128656686547147) (lf 128656686547147)) (node (lf 131407411962059) (lf 138001058676774) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490139) (lf 1071964475802632260) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 1071975470918910040) (lf 286725)) (node (lf 162730942472230) (lf 954863182198259756) (lf 162730942472230) (lf 162730942472230)) (node (lf 6241755211) (lf 136352327729216) (lf 6241755211) (lf 6241755211)) (node (lf 9224444023324234301610) (lf 127554489901094) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112160656171140) (lf 12885426187) (lf 112160656171140) (lf 112160656171140)) (node (lf 105564995960976) (lf 123151745499180) (lf 105564995960976) (lf 105564995960976)) (node (lf 102762974726248130400518164) (lf 8634085144969901506636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 828747002958528520) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 7822284264148849655836) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124557991190806554) (lf 8634031089679745056822) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398212635) (lf 1080987063388209242) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248952513) (lf 828747003763834900) (lf 17248952513) (lf 17248952513))) (node (node (lf 120956816408724) (lf 105557411594280) (lf 120956816408724) (lf 120956816408724)) (node (lf 125907840311491) (lf 126450683035706) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1130494775330652172) (lf 15504007331) (lf 15504007331)) (node (lf 3408169) (lf 107764488110112) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3195245) (lf 1597603) (lf 1597603)) (node (lf 128654538793122) (lf 128649974464556) (lf 128654538793122) (lf 128654538793122)) (node (lf 1062970472097464460) (lf 963880277460566088) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726117) (lf 1130507971886301232) (lf 15906726117) (lf 15906726117))) (node (node (lf 1140957193) (lf 1080992560946429963) (lf 1140957193) (lf 1140957193)) (node (lf 12349489300) (lf 15435874348) (lf 12349489300) (lf 12349489300)) (node (lf 12618104419557713788950) (lf 8265105231896812109908) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958565) (lf 972878683709308936) (lf 958565) (lf 958565))) (node (node (lf 10134659209) (lf 8855337961075482624028) (lf 10134659209) (lf 10134659209)) (node (lf 11732412989545260630046) (lf 9150593966940080570422) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820749) (lf 8855473106447699329120) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 747680004065984534) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 136347495383080) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 7822320312737077985344) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65428391780391) (lf 1130500273425743892) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522871) (lf 828755801064947750) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 7449485359) (lf 918844280247222316) (lf 7449485359) (lf 7449485359)) (node (lf 6510207053) (lf 8855464086054305038408) (lf 6510207053) (lf 6510207053)) (node (lf 132507192090855) (lf 138004682702958) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812127763) (lf 918820090991181852) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 123159530176596) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 8412670146501176623132) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1053947873035026490) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162911) (lf 136354877866086) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293455) (lf 909828289865531414) (lf 3293455) (lf 3293455))) (node (node (lf 1400995) (lf 1080976068271767592) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 112163071557696) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 138004279771158) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 127555698245674) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 327691) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1117004865827602476) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 9150539935839179931724) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107185) (lf 1130534363252768862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243008891726479364) (lf 7896026204447548293148) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622839) (lf 8855337975369133785142) (lf 16711622839) (lf 16711622839)) (node (lf 15101272279) (lf 14362034262) (lf 15101272279) (lf 15101272279)) (node (lf 1007725) (lf 7231871351402665394188) (lf 1007725) (lf 1007725))) (node (node (lf 18143888236565) (lf 1080949679992815644) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1053954470104891450) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095064) (lf 1130496974085505032) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326235) (lf 7231871359099246788634) (lf 3326235) (lf 3326235))) (node (node (lf 30239724199971) (lf 1035951066443415592) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979639883) (lf 1053947873035239488) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621449416) (lf 16845832224) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490133) (lf 1071984266475061296) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 7969876249829001691198) (lf 155659)) (node (lf 32438747504683) (lf 1026920777309929516) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315497029) (lf 8265060189303468556360) (lf 7315497029) (lf 7315497029)) (node (lf 7584194667) (lf 138001058709546) (lf 7584194667) (lf 7584194667))) (node (node (lf 385035) (lf 1008916274136809483) (lf 385035) (lf 385035)) (node (lf 1080969475564880016) (lf 1026943867054456876) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510599237829) (lf 8855464088253328293964) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056439) (lf 1071931485487104008) (lf 2056439) (lf 2056439))) (node (node (lf 10256632915856606773254) (lf 8412580074508629049372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 963870381855916086) (lf 4362575917) (lf 4362575917)) (node (lf 50033349713947) (lf 15301640282) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 855765297221861396) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 125351036813352) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1026943867054456890) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930162520133) (lf 1130500272888872972) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195179) (lf 15570763808) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 900825483422728236) (lf 33538124898317) (lf 33538124898317)) (node (lf 647243) (lf 8855401035659521736776) (lf 647243) (lf 647243)) (node (lf 15906676941) (lf 1130525564072607792) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 819740897712603164) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 1117024657037197356) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577667287) (lf 9150548947436481200212) (lf 16577667287) (lf 16577667287)) (node (lf 8121147479) (lf 7969849198544423469064) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860617) (lf 7896125283639350624284) (lf 14563860617) (lf 14563860617)) (node (lf 105565935550638) (lf 8855491097756464660534) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305037) (lf 9150666047623862812768) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 6272640665065582018582) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 1008911876090232872) (lf 14966841503) (lf 14966841503)) (node (lf 15503843529) (lf 8412616123096857378880) (lf 15503843529) (lf 15503843529)) (node (lf 15638257891) (lf 1130525562193559572) (lf 15638257891) (lf 15638257891)) (node (lf 3244351) (lf 855785095410728998) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1053952271081603116) (lf 4228243495) (lf 4228243495)) (node (lf 6510190665) (lf 126457259802696) (lf 6510190665) (lf 6510190665)) (node (lf 132507192058031) (lf 1130525565012131902) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 1008892084880769052) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8412580088802280210486) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 125358553464916) (lf 66526426882121) (lf 66526426882121)) (node (lf 206716307144792) (lf 8191020978444014092300) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 50031738707987) (lf 9150539909450900865052) (lf 50031738707987) (lf 50031738707987)) (node (lf 140750441922744) (lf 918844280247222330) (lf 140750441922744) (lf 140750441922744)) (node (lf 123160269275294) (lf 136355548954736) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227925) (lf 7969849206241004863510) (lf 3227925) (lf 3227925))) (node (node (lf 12013854883) (lf 1008922871206674472) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 8486457142587358347328) (lf 13490495625) (lf 13490495625)) (node (lf 128108608659657) (lf 1130496975293464602) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391821) (lf 855785096081817648) (lf 3391821) (lf 3391821)))) (node (node (node (lf 24740152582149) (lf 360455) (lf 24740152582149) (lf 24740152582149)) (node (lf 62126769446959) (lf 1008922871206674476) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 8412679180088710447180) (lf 14295916739) (lf 14295916739)) (node (lf 132507057856689) (lf 5682227753418909384712) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408787) (lf 8855256896282189807644) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 7896125297933001785398) (lf 1581241) (lf 1581241)) (node (lf 123709622493385) (lf 9150593984532266614870) (lf 123709622493385) (lf 123709622493385)) (node (lf 14020074998952721350716) (lf 7453250294686092181516) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 15944730714125) (lf 8634085118581622439964) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 116554273030202) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589652184) (lf 1130511267736879112) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178785) (lf 7010555466210603302938) (lf 3178785) (lf 3178785))) (node (node (lf 88859811084653856798556166) (lf 15033172008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 8634085138372831739968) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 138003608223776) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490135) (lf 999903583229689918) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 8191327254005001420868) (lf 548883)) (node (lf 90068884478223274941366282) (lf 109955995090988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 7896161336625625464904) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 1130522265135022122) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302673) (lf 131948912263179) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 1117015860944044076) (lf 1499315) (lf 1499315)) (node (lf 972894631594852500) (lf 126457528238156) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056419) (lf 7453232278088559411208) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279781031942) (lf 9150449837458353291292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 117659958689846) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 15704342618) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 127555698065428) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 1008906378532012072) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 1053967664244621370) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603345246266892356) (lf 1130525561656688652) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3457325) (lf 127556100014112) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 105559156588588) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731147) (lf 1053952271081750600) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929839) (lf 138001461477438) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 401425) (lf 954848888546983964) (lf 401425) (lf 401425)) (node (lf 65424633159703) (lf 900819985864540214) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 1053958868151517268) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 1044953869933281288) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139157) (lf 8486421093999130017820) (lf 14564139157) (lf 14564139157)) (node (lf 105015575691422) (lf 900825483422728250) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 8855491123045232099428) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 7453250300183650320406) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293649) (lf 954873077803057192) (lf 53330676293649) (lf 53330676293649)) (node (lf 117661570236610) (lf 7822338327135587500096) (lf 117661570236610) (lf 117661570236610)) (node (lf 131407277777063) (lf 1130494776001740822) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408193) (lf 999900283486847014) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 954875276826345516) (lf 11879702695) (lf 11879702695)) (node (lf 6510157841) (lf 136352864600136) (lf 6510157841) (lf 6510157841)) (node (lf 1080995317913796782) (lf 1130534361507938372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 1080949679992438812) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 9150639019429028773972) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315055288) (lf 6125012663782550487052) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85232590957989897410068490) (lf 8412679153700431380508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1080973869248479290) (lf 5033730115) (lf 5033730115)) (node (lf 6510338137) (lf 138003608412254) (lf 6510338137) (lf 6510338137)) (node (lf 3227927) (lf 8191327228716233981974) (lf 3227927) (lf 3227927))) (node (node (lf 1876131) (lf 1008923970718318632) (lf 1876131) (lf 1876131)) (node (lf 128107668906181) (lf 116561118134336) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 1130511268944838682) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244369) (lf 999900284157935664) (lf 3244369) (lf 3244369)))) (node (node (node (lf 81000834017446539126980612) (lf 918834384642424843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 1117009263874179116) (lf 35737416572945) (lf 35737416572945)) (node (lf 963886882651390098) (lf 117661435084876) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1153054011731837104) (lf 7231754255613330292744) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537312389) (lf 954848888547131420) (lf 10537312389) (lf 10537312389)) (node (lf 34638710399019) (lf 8486421108292781178934) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885013) (lf 126458199326806) (lf 16711885013) (lf 16711885013)) (node (lf 2105581) (lf 972878683977744396) (lf 2105581) (lf 2105581))) (node (node (lf 33537319477261) (lf 125354795368476) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042086981) (lf 1117009263874179130) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 138004279656456) (lf 7181492323) (lf 7181492323)) (node (lf 3326241) (lf 8191210137324945391642) (lf 3326241) (lf 3326241))) (node (node (lf 100617059360931) (lf 15435874344) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206375243971) (lf 8634103152771341254720) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261609034) (lf 1130500274633703462) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359067) (lf 972885284000301124) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1071984269159415896) (lf 1335429)) (node (lf 11678343330) (lf 6040272940) (lf 11678343330) (lf 11678343330)) (node (lf 130305886822541) (lf 8634031099575349706824) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 101166881873968) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 15301640199) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 1117018059967332396) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587159) (lf 9150666036628746534988) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859763) (lf 7231916385199915925512) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 7896107269240841109532) (lf 14429708439) (lf 14429708439)) (node (lf 35738356211743) (lf 8412724203990356328502) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241869853) (lf 8634103170363527299168) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 828747003898052630) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 105557411708968) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 15704342586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1130488178797658132) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 972888576092618784) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1053947873035026476) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8634085142770878251080) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 138003206307928) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96766755176584) (lf 819740897712635932) (lf 96766755176584) (lf 96766755176584)) (node (lf 101717107957927) (lf 1008906378532044854) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 8412724220483030745172) (lf 16577650839) (lf 16577650839)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975))) (node (node (lf 118759605059732) (lf 112160655638556) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738221944865) (lf 105559156588602) (lf 35738221944865) (lf 35738221944865)) (node (lf 12913153249393756454942) (lf 136354743648356) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162383) (lf 8191147084731138834454) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 1117002666804314152) (lf 1335331) (lf 1335331)) (node (lf 126458200178882) (lf 8486421113790339317824) (lf 126458200178882) (lf 126458200178882)) (node (lf 15504007335) (lf 1130507970141470742) (lf 15504007335) (lf 15504007335)) (node (lf 3195205) (lf 882806693443436586) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 12819226795) (lf 1026932871938015276) (lf 12819226795) (lf 12819226795)) (node (lf 12396716473472877395984) (lf 8412670172889455689804) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1076488969238724782) (lf 1130534361910591562) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 7084369465202851627036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 900819987072614454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 136353669906516) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007723) (lf 101164465258508) (lf 1007723) (lf 1007723))) (node (node (lf 10604478619) (lf 117658213859356) (lf 10604478619) (lf 10604478619)) (node (lf 15235326147) (lf 112156226453562) (lf 15235326147) (lf 15235326147)) (node (lf 6510321697) (lf 1130485978969063432) (lf 6510321697) (lf 6510321697)) (node (lf 3162395) (lf 101165404782618) (lf 3162395) (lf 3162395))) (node (node (lf 30239321546787) (lf 128649974726696) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044953874296242312) (lf 117660629778496) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1117024664621465828) (lf 1130534358689366042) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375445) (lf 8191210149419573297200) (lf 3375445) (lf 3375445)))) (node (node (node (lf 85771571798148) (lf 131948912001035) (lf 85771571798148) (lf 85771571798148)) (node (lf 91882494649641645491191824) (lf 1053959967663112236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972254741) (lf 1080976068271882316) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 6124994647185017716744) (lf 974947) (lf 974947))) (node (node (lf 14295408773) (lf 1053928081825677340) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665770) (lf 954863182601158710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885001) (lf 131955757547606) (lf 16711885001) (lf 16711885001)) (node (lf 17249018097) (lf 7969903243938975268876) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663780156267462668) (lf 131951865233436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342723) (lf 1080981565829988410) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 1130484879725854732) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 101166210138144) (lf 3227943) (lf 3227943))) (node (node (lf 126455515504802) (lf 16643981352) (lf 126455515504802) (lf 126455515504802)) (node (lf 128656552321218) (lf 126456722931776) (lf 128656552321218) (lf 128656552321218)) (node (lf 131407411962027) (lf 1130507971215212582) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539291) (lf 999910180299456586) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p39004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ea8cbc6e50445465641e877ea327043c6dc51878ee645f641e872ca2b30144102917c8e1f440412387a308661c5c8ac870f035643d41628dcd065e378419c8191025a04a46b28da3009a059c88c470f8f46456438b8db70e1e064c6f051598dca019c0348dcd1bea069c8ac471781663782387c7a31b6e013c8808433048e025439f87430e1e1c5c3b78757212637d46f09187009e1b940878111055212741978339037a15542a48e050a7a345c84685f31c0146468468e00a31f013c04a9147022d461e06080c7230d463605b8094a317217c3d4518986b610aa8c3d0f91b99461605980af1ac5460e3728c02a303064c0cc8dca8f3b1e3c3ce827ca2ff1b94598517d805e01528bdc84f0e6d43c6878827ca2f30aa487b51778dca453a822c68d0dde411441b5175808601fa8b3d16722d11df63be9173909e1e3a8a2d1450efd45c6028915ca2df11048aa516d8e7e213439a516b808a020a8b4c03900fd459e37a8127030d459637a80390076062a38fc0950e3e1d228b1c7430129458621e8552a2bf06fc113515d838207ba8adc6f10d361a3c16e8353065d45660b1825f22af008c11351558976154a8a9c6e5086e45468468e2aa29f42346ec514d818e1c6a8a5c055000a043a13fc27f012944de37986f10cee198c558479d909e1e72898c2630586438a3d1c263038a44dc13191010de21e8c0c781af0356069c1a9832f055244c28a4d14701291c6e38d8094a27320f43ab5131a262450471182471b7a379c6e9804f018e02cc0879139228f1d5c8a2c83d0e851c6e38d87448f47098c378833084ff1d1c13f871d8e3a1e8a8a1c5f31b81450603380691b9d44fe6e881991b7544f64268752a223013c888513b80aa43be04a90ef0e5144e66de8e41009e10e404a5137858607f23b2c82b0ec944d63788097066144ce10989a8a2631b940e68226a25f0ce40dc512d868e0b0c197471b8e361d64087512b8486014404a90f30e860ce438b832f0efe0aa40f6510986720aa4197477ba2121dea894c199021d449e426877aa24b071c1135123812a1d84890c84f0e81447e387911d8ede06ea389c0c7009e1c4a86fc6f121bd446e19980a3067210b488cc1b9012a445e877876ea22b1bc4197833704b20d4a889c097050d444606380950e271cfc3a087430e1e1c4c38b876f0ec21d5c0dd81530a7a044287cc1a702c5112e10280b321f201440dc876f0ee61dd438787170e361cfc39687a1012a016c2258280a21f1d644158780a21b043c02a910b8ea644264268728a20f0bbc19751058ee2440e427874ca20344041778e46a2030cbc1728e46a1271b9484950ff8e3a1e0a411c855104543f63c180950e3a1d1a87dc7390e2e1d3c07350f9831e06440c98ddf21ea372287bc1c103d943d606a8162a1e709ec878c0950f3643be426873ea1db05940b381691b62366c875c04100fd43a6372843521cf423472f50e581320cda871c1c503f943861318833838a07fa391c7231065437e04c80bd06630d4c199432f8662027419750dd8dca099c32f90db813e0cca86cc38b0f4f14cc24947278e4e1e9a86bc1cf03a21a8a86ac5d50da51c9639288488f6b1ed41a150d382420b72868c6ad0d9142a685487a8a19f0a5c15350cd8d7a432e17386d6a1931af438182eb0dad429e37f90a6a18f0724014480b8ac61aa4232880b0fc6120a862c2791539430e23690b2a1830d0c15d90bf8f6a1e9642f87a4a17b06bc19a50bb85e60a9a85cc5dd0ce142de07d8186a16b11b427090b38a6a03ec24a50b185de040415350af8d7613b438187f785e21b5a3f1c8450fc51da63fb885f0ed142b602381daa157217c3fb50a990be20fa853c5d10da542962ee86d28fd3217c3f450a3850a0a0c05150a18d2e412284fc25f043d1c8637788570e4220542c9509d84ba088284dc5330c5e0e5c21050999086211440550978d52131c2328480a12b0074012839ea127071c848c25f0441423e25d84b301bd41461b09050a11b10ec1b08400a1171c0436d50898e021c142f350878ef621343cd50858136153a841c441035a12ec2a5508187721afc1db507f90561d6283ec43b20f70ee483cc5af0b721a8a83bc6a70b2e41d63778815108a215a0e4c1c903961a8a839c43b076d41c621e8400a0df19c433d825b20db1114051506b81a611da834c52f084d419e38186daa0cb1ae436c5063885e1172830c35d06be0a8c3514801909a200282fc52f0855417627c86daa0b71b945cf5059817a018a82bc3db00c5415642687d2a0a7096c32e505188760fe22a6cd710a1a35d22a4c54d013e1522827c47308ea412a826c6ef0682214c42a87b6a09707640eb8028a09314dc37e50478a3a1b841f286130a221bbc3fb904590be2142821c261044541060e6821ea07f1a943658593207b2104409c855102540ee11a90398dde1e5c41a8858a06f14bc37e50358dc214741f28514a067146428950318e020bb4817c4fd0dad33b606e815c998740bc66184c919d940be26684d319591b3635286b10d9940b618883131481245648a830f11ad40ae237847100510bfe3718293062e0c2417f50298a321b8429e84690a21409e81384cd099e2eb2813cba909ae2f62588d02715ba135c5885027899a133c570502584ea186c11a502383ca081a364c6a50d91408622884551911) (ReplayFast.packedGroup 6 0x2546c0873f0e8200b4426884f0e6a1c448fe8db903820f8c0b0816500e6084c5624875a1ea069c31d8dbf049e36d40568d9d0d361a3c0ee82e1028e47e402686f106a236ec102833d10ea43ca31dc053248618ec925c0ad230a379231dd2431b3a43d40d3869b0d1e0774170814723f206a40c7809f013a013492c82051c5e3794919924b0c7549666ce818f24b2093c886525f813a1b9487b81ed22bf457c6f1510d809a452c402878303da0054003910ca4bb457c70c514b809a1cc43ad914aa4b710e48745145a28a07ca92ccd9d21ea069c34d868f03ba0b840d4804d236e37a472780ad00aa1cbc925c82b24aa2c72921c09d012e490c14780b11b3a43d40d3869b0d1e0774170814723f206a40c7809f009a492c31d882b163a496c8f69258a4b706a46f892551cce19ac7324df19be219ac6f95259809a02c40a391f9013a027c0c781a91b3a43d40d3869b0d1e0774170924b0c7620ac37a86f30dca17cc92c91891cb549666ce90f5034e1a6c34781dd05c21b9458e925524af42346f552558eea1d640c7804d021e0454060853d02c205940dd524b8dea1bc492a924ea48702c46ce90f5034e1a6c34781dd05c20ce4921924b249e06a437a86f124ab47f470c856b0ab62ca2927d1fd1bc5492e1278d9d028e47e40d4818f013e0274026863b10561ec41925241831e013492052439b3a051c8fc81a9034e063c04f809d009a37a405691fd1c2218ec41587590eea490608781b90182490a6cec14723f206a40d3818f013e027402686e51b3a0ac49208de91c9e08140f080ad1c4e39448fe8e1100d2492c19c924f0cb6394c929c5f324a34234725524f8cd6394c21c924d8ab6445e04a91170379492e8fe8e11013e025c04e86f50de61b9414791ed0cd6394c2f98e4b23130ff48c484009b3b051c8fc81a721ea01343788db51b7e02b41278d9d06a248f4102833d110e43ce87a8db5034e36fc19e81a91b8a491c0c790f3237236e41098b4c9b3b43d48978d81005a06a46e29247034e36fc1278db5015a063c026809d249202543a0884f0e221cfc426876f0e521cd40a391f9012e01540ef83e302c205940dc8339050d0f8e87a8db5013e1b9401280c1019e100400d8d9d1b820f8c0b98074a25f43d40d48dc5248e069c6df824f1b6a02b40c7804d013a492404a873f109a1dbc89791e8a49301a48cb8db8a48f1b9421a9245a11a3702920c1a7009a0ac48db8de9015a0154394884d0e7e490412491b91c21490e0b28160a483069c6f480ad0352393c0c7804d0dca4234725806b086a025291fc431012948f671382b11b7544be0b290f5031e36d489791d68c7709240e080690dca1d143c0809503ea168c31d865f21d2399a91dc259237548e60a89215246f44e43b15235a37e2d1a890c01b012a448438852338dca44947065231858a472a917c25b0cbd48b69168ddea3fb071c8fe522d85fa3872915c4011c551f0641e87c0a45319ac32d516da2da0252913c7410129415604a845f20aa1cfa912c25b0ce1488e3a680e6a33b467408780c102c1488670682fd1c4d487e8f38344a43b05940b48d91a3d236428fec6e523f9486e8c381b8a4330134053807300ae485e8be8738a42b031c08752138a3211a429e8512a42314f4691520f834e483612c8332a417081c904c789108d481e32686f10de619c2902c6f504ae0a1c04b80bb02be058c067818ca4070c3c1388344a40309c41398c00a3ff095c14351fd84aa089a8fdc6e5213947e63d491eb00a60b948d4d0f50d361a3c09d91a905b51eae42a87aaa3ef013405681930372043c8fad1390ee547ce37a86f123e315bc2a451ef8fba1ecc39e51ed81760a1a8f5c7a905ca374a8f4c0bb22e9479e42187b88e3f1c7c3ee509d839a42723d4c7a90de246fc8e283152391479612b81fca3c71b2c8f0c6ef108221544294789906a1e228efc01d007206340b051dd8de204a6094834e8e4b1c943f351d984ae438a84cd0990ac5475e04e9112a3970d1c19747a98f52416a8d9c69b236545fe3878df68ff321543fc47a98f521b9460182ef0d36472c71b47a98dba0ce4184832f1aa638dc8bf829306021ea442f883f23ae0bcc8ec51db84f20d028ecc6e51a99475e35886ca8f6b1ea442f87b49087211442151d58e8e02528e9cdd521ea36fa8e8c0e1054d473e87a8dd28fc321543f051cd81f20a9a8e5c2a72352374a8e4c2ef069d471e1138e10a37f0ce48df905aa38b1b948df8b46a387014437290f703da457c6e751c1868e374a8dfc6e522fe0c5c60151bd9c9610dc72951b98dca46e28ddc1a7066d46e61128223004602740b150f5834a43d28dbc02d005e364c6d491b5819e06040b0474d8e9a213c39551b3a3520a9a89bcdcf0be63762198c331226e440286fc09721bd44de13591368663441c13586f104ce46cc198454d8a9a35828d9c267220e09ac372809f0356197c2e2915aa36309041218df4a35f10d48c851ad83560b1419b51ab817245a28d4c0cf21f1469e04b90eaa34b46948d38d7f02ce360a8d3c17302d2367a8d2cda11b9605bc6c251a3854a35728d0cdeb032637028c0d1811b6606446da519f831e378c0c881931b9e43d46dc519d821e031c0618d9ea337085c8ccc09522421e3a3c6c84d0f19441e1729106a2671b948468e14a2571b940e0912b2266)) (q (ReplayFast.packedGroup 6 0x45dc6ea8e27018e47dc0b2816923d2364a8bbc18f0e1a368c9258737013a013437886e5049e088c8bb80c7242a47dc3ab816502d220f40f887af06a20c8417e91e91b1145de1f186e5013a088c04b91f91ba237746e7828b0cd6377c2f99176a4db423489b4da38e1a04241f181b10e6e37346ff80c724da47dc6c3816502ce469c6d1521985fa0c82386c10907c606c439b870d1b9a37fc90c81671b460a946fe521987c63734056818f013a01343729218a4db0f8c6e680ad031e027402686e502d248668c482fd24dd4626063806724da0542386c10907c606c4056818f013e013437a86f1056237548e38067018e1c340b28187031248640dc804106a21dcc3ba883d10561c5439687570fb2044424e85490aaa462402b801b07820d541db5189812e02740188e4901060a2c20184170cc2418c725470d8562471c04b92710e1a00ac016807f1b251cde056810907c6063c04b804d06721cdc154832f23120ac46ea8067243249c48e3870d005600b40188d931c9202048f48417247a392c1028243085e43bc02d470d87c637540638067021206c4056818f013e013437a86f10dca015c394884d0e1a1d4c00d811106aa127420085491c9615bc1ab8e4924f30f2c1db51c7813a1b940df81c1238d49c608483e303620f24938927ea4330f8c154832f0562375406380ad031e01340b2927903761dcc41e872d0eae4864088849d24ff0f0404f83c51c9249f61ac83b6a4f30f8c154832f056204240d885550a921584938c4ab1c99486637a83e303120aa41978109015a013402d8205243248f2936c7630ec220f442787570ee2044492cc1bb093a46be2aa8548a3130ce439b82a9065e02b41f1818f009a1bd46e68dff00ce031c18b8dfd231205940c3815101f604dc3b1876116f2380c41e884f0eae1dc408884c5037546261f18dcd0dea1bc44818167036a368c5ca81370add1cde19c80ad02120f8c0c7804d0e6e07c46e68067242a1d4c3ac884d10561ca43a29189012a02b404b804d235e0154015802d00fe361a8d7c339012e027413682871bed462634d868f0dca46bc70281af05c237fc58e91bf07ce46420f8c3e3031e027c04b809d0dea1bcc37281f1249649646e891f923fa0a3c6ee866b1bbe462489b5259831e492c056804d00ce48543ac882b0e8a1e048eb91b6a49702b41028243221949062d1865ea47347f470d5205a3fa38720f8c0ad031e0274026920500ce48543a98759109a20ac39487450f0207c410291ed236f063c04f809d0dca48cc0e08249012a07d48a985a30cbe38d239bc33907c61bd40c48737240a019c37a83e3031201340c79205242a1d4c42687290eb220ac3c081f1040a1d5c41e8763018e059404e91b702a605442869219246638bc10681af2441486604e91ec83e302b40c7809f013a0134372910d00aa0924128800703e2465c2d1865f1c39481605683e3031e0274902910d0492465c6e7520587c602741029218a36f0f8c0c7804d0dca46dc4158759242a453a8dbc6f507c606240b280ad0212063c04e804d0e5e481402a8205243246dc0639238a43347b46e852058f021bd41f181890dca4234003809d243208149025219815a063c04f809d009a1b9488681f1049e09442d18e4b0cbe44028dbc6f507c606240c3804d00aa08148db5205a3da38aa8dbc09d0dca47b411182a522b6488239bc3e302ca02b4084818f009a1b946e68067018e48543ac8757105620f43a2876302a2054c8c88067031e1a6c347850d1c0a06bc1708dff237e0c641f3809487c70f8c39b926d237237d239bd1fb24f246dc2188736a36f01a403591328e6f47ec0d3818f009a1cdc7088de3015a48148db8094a40b47ec04f809d0dca094c8798e1ca36f49648fd8de3015a069c7089271012e027439f8743109a20f43b7875724820ce419e82871c191cde058927124b2069c0c7804d0e6e00148db810f0496452239bc0b124e249640d3818f013a013439b816100460304087875910561d1404a824b049a07fc2e28e528e6f014c902924b034e481492a816524f249c40a391f9031e013404a8745243220ac39b87b10456084c1938e26a4ab092c1208e26a40b49e40d3818f013e027402686e5240a02c490c8095049609348798e52a43349c492c81a721ea063c026869b0d1e1d0c3a2883d10561d5c08780c32432495458e927b85ca0b6a90ccd85236a3682902c1a70dea1bc4036818d240a0a941a74737814e49c492c81a7031e027c026807324321ce439b83c1107a213c3ab8741022a025424e824b049a394c2e283bca4f347ec93892590352069c0c78097013a01347278def1c3202b4034824b24f2025439f8743109a20f43b7875724820ce419e82871c5d49e60d486e524ef49cc93ad08d1cb549ce04f809d0dca10dc8798e66a4e30f8c04e86e524c649b4937d1251be949b61f1814723f2027c04e86e5249238042f98e0b0cbe49ae2da8e08a35f1b948d7526984a63872933c33d050149963729250a4c70aa4930c09d21c549661f1814723f243d46db91fb1b7249246e085f324863722924c6e52119490e04f809d225f1b94879c5c50cbd36762ad845e90eb0ce4147463b813e027437285b70cbd0f8e0a391f90352069c87a818f013a013434d868f03ba0b846ce863b1b6a36fc6e280ad049e491c43a9249225e) (q (ReplayFast.packedGroup 6 0x86c2f992749b2302c439b81ab0de2493c1a890fd24da491c6c88de11bfe38049378df6a4ff0cf45f44d91813a49fc6c88205246549fe37881ab06a2027437281bf238e089c9198de31c2a49be19e850d17d1364621c818f009a019c04a87451056200c3a1883d0efe1bc40d583511b8e07b4154927f24de36446f5850d0e1949fe2d18439031e027c04e86e51c9638442868227004e0efc24e8542a4df364419e926f0e193646033843917d23644937c50d1c5549b6378873703560d4421c83e3031e02743728dcd1baa372c6e88dcf040a0cf41138887037e364287ec6f10e6e06ac927835108720f8c0c7806921fa37346ea8dcb1ba20704102833d1b21493e1f186e5249e47e492fd1fd24d9493e87e924f087202c40c7804d00ce025487e92470e8a20ac401809d0dca497c28682231c29497e0c7924b8ab614fa923c09f013a1b941f08401004e089c89950fd81621b9439b81ab0872063c0268067012a1d1441587b1211a43f2922c55b172943f60c786e521fa0cec91f8e4a86771b7437282fd06462e341938b9f0676143428585050be217ac7008d5505670acc1559044a1fb1b9487e8de8971317cc5c450fd9bd60bf42f9850d17111cde0ef809d0dca1cdc8928db89b8f43f40f7473783be1c4c6e292471b6e1cdc1f18db300ce063c04f809d009a1b9412492451b92197c2d18dc703de1e0c4028747016202526e3c2051b7648a46e3524583be1c4c6e283e31b661b949248dc1247f14343d0c5f31a2d1c4e0ef81ad1b6e1c4c1028dbb1b8e48a41f18db3035e36fc8fe8db905fa1cdc033824f1b6a02b40c7804d0f423724372821b0f1e213c84687411b8210dc04a5229813e027437292288f431b946e485f324891c4e0ef81ad1b6e1cdc1f18db300ce06bc6df824f1b6a02b40c7809f013a013437287130f42372432f85a303de1e0c84688051b821d1c8e1c42f01291e8639b83e31b66019c12780ad031e01343d08783100a1d1c8d3c43301291e8612781ed062e26a2389c1df035a36dc39b83e31b66019c0d78dbf049e36d4056818f013e027402686e50e2607bc2d1865f1b9242346e08437012a1d04427878f089636e417e85f304351cde04e86e5037e07041138db88e2706b40ef83e31b6636dc0d78dbf049e063c3bf883d0f5e112c6dc82fd0645077e0c7809d009a1a6c347810903be1c4c39b87a1062a093c15882e1234e470c92f877f232e20f46f187af243148ae372843724ad470e12783e3031e02748e1877f107a1ebc19251a787c6372c10282b11bca493c8c1c2fd1589457e8fe8e0e8f43077c3d08de89b23094402680af012a1cfc3a1884d107a1e6c3bf828103de18cc8c147a183be45dc6f787370e260f8c6e58d910f42457c12490931bc5457e1f18dcb00ce063c04f809d009a1b946f383471bca02bc8d38df30cbe196c2d1866105021e7c41e877f03de45748af51b7844e378a8d3cde50872424c8958de29b230f8c6e58067031e025c04e804d040a379c6f2924f23960d1c8d3473783be0f8c39b91771b22372a8bbc1af1bd13646033873706721c4c0ef818f012e02740268def1b2208148bb832f1bca493c8d3c2a9051e02c41248df1087245328bbc097013a0a1c7134d91813a077c39b8def06721c4c3d08d91238e031c033818f013e013437280b10862025439f87410e862134427883d0e521c443b087c90efe07bc2d1908d1c9614340a9816522ee0d5400483b9078201628bbc097009a006c1f5802b005a100c0408d92a2b7041c24c483990aa20e43464d918492465c70847a18e26077c04e832f05521e8412491971bc51e86026818f24be1e0c402875b24291cde19c871303be0f8c6e582b1049e063c04b809d009a48543ac882b0f02497c10282871bc91cb641e875724291c4e0ef8de08e1b2c7418b8b8c889702748cb41df8e6e1c340ef844b0e260aa48e58dfc8e271cdc38681df035e38141f18dcd015a063c02692150ea621343b7870f8ab606f2225c70d0e6e077c084809f013a1bc437986e51bee456c38781f18cbe196c2da867a83bf06bc05683e3031e027c02686e503e21c4c6c887730eea20f441587150e5a1d5c3bf87450f42112c02a820503c2077c6e88e2f00ce031c04a801b086a0d54915444b815a063c0268003000a0444225820503c248fc717444b893a02b404f809d009a016c1e0844b246609248ae86398b460ef2225c02d000e000c01580ad031e027c04e804d0dca090c8db8281012a07bc0b286610c72196c2254d918e2606bc056818f009a06f40dc81651b221d4c3ac884d10561ca43cd87450f02469c02a802b0006001c0169177236f063c04f8097013a1b941218281012a07bc330863900fe196c6cd51a7835e08148bbc55b1c5d36460c780ad037206f437881f105520cbc3898353035e0f8c6c882051ba238bc0b385591b4e04dc7164d91831e02b40dc81bd0de207c4154832f0e260d4c0d783e3009a45dc6ed8d910222030c1528d9ea2ef05940d7818f018e059c0b481111b22368e6cb91a71b5d364629e89e28e2707c415481af239639041f18dd300ce02b40c7804d23fa48747078713049248fa0f8c3e3031e492c6c88dd11ba60d1c0f84d91831e492c056804d00ce031c90a91f70eb205940b4882b03e21d143c091b7068e3642386c73707c6063c3868da32496) (ReplayFast.packedGroup 6 0x44bc8de82fd237e46246ac51bf9b9210dc6e05189809a46228a1d1fb225e0ab2888d111049609348978e52a22347ec708912f22a544260a482b5035a0f8c0ef91fb2282063c04f809d009a1b9404a8741109e1d843c7908d225e17ac8848151002a031c10d91431b91442615a81490bd61d0c41e87570e7e21343b781af0a76063c0a782fd24b237a22f5c743107a1d5c39f884d0ede06bc0ef91fb1c2249746f141498292490c2f54d59a45637ca2f5c433085e439a156d133086e38720a4c2b5035e077c8fd9243029208668a9928282930ad40d79243029605941f181df23f645040c78097009a1b9404a873f0e821d0c426884f107a1ca43b787610f1e1f243ab8da3211a05246f991771bd6416c2f983ed0432100c03880851b0905260a4851f029605940d681af064a063c02686dd02d605a48849275242a127423482a90a9215540de8d59222217ac2f885f31c963554156511187c6077c8fd9141009a086c8df800724e2015a6acc2a90dba356472990e7237e17d42f782aca21347a46c04da387c6077c8fd9141031e013404a8743107a1d5c39f884d0ede0c94708913323d248fa15ac3e303be47ec8a0818f009a4a1493b82b50362490c880824d012a1cfc3a1884d107a1dbc3ab8da3222237148848deea223368c0ef91fb250a0f8c15a81b12486440412692772282063c372850d211a37ac8888dc09b4705946d18165064a1b94286908d1bd605a48f48d94856b077c93b91fb250a06ac94382fd04960ad293bc09f013a1b94897925b24ed368e6f7816702d2368a873c6e521cd490e92181dea50f1b94727908d0a1a392a942d1330a1a3862941ce11049a394a92cd25724b249d2884c1b922124852925d24b1c314a066f181671b4949d60268110a4df080c14382a906720c82934c1df23f60f8c932d1f9226f44dc6ef52638be60fc292ec3e303be47ec6e7818f009a497291fc1df23f6378c1f18dcf031e013437a8d89031205a491f8e1924bb06b46dc921523120c5c0dc523f8a1a25a28a9c24b24d1453e15481fca0ab156c82a47afa25a390231dd17d0fad0c960ef809f013a0c9431d8e27225e1e8a31dc1df064a027c04e86f10de61b943d791530c7638d287ec5f3173d416e12582fd002e00640ab83e904351ebe1f181df23f645041928e0d0496063c02680950e8a20ac3d88743107a1d5c1f183251ba2077c0c7809f013a01343d78e2f035a36ec0639263021d1ebe8fd8e0d04960bf43728b8d064e14341548e2b0802009c0fe432583be027c04e86f10de61b94192863b8c76196a396c2fd16990c961928df307c6077c19287a323f6112c39686e50f5e378c2f9922b229e0bf415ac3e303be47ec8a0818f009a02543a2882b0f62498c19342ad856a0ab482247afa3d61ebc6f14e478a1a44ca3d7c2fd20b51cb68fd86e522ee37547298e111c9e48fc932432583be027c04e86e521fa196c3d18325067a39440e281df013a1c4e2dd81fe864b43f40ef809f0dca027432d87a30de20d4492e91fb08961c4c19281c503be47ec1f1922d1bbe063c04e804d03fa391c15482c70642372439687ae864b077c93083e303be47ec8a0818f009a49bc04a874510561ec415483248e270f8c0ef91fb2282063c0268dd51ca61c4c937c6e50c6a300a936c27304ea26ca92ec1df23f6027c372809d21fa196c3d1844b0de20d44602833d1ca610cc19e83e31baa077c8fd9141031e0134389c0950e861c4c41e92611b7e1d5c1549214a1fb1bc437990fd0ced495e72781ad1b7d491e0b4833d123143f60ef86f10de618ea874c73f01291cde19e82fd142918ee31d867a8e2738dc1639260889749541228e1083bf0f8c04e86f50de21b9438987370356077c6e68de11bfe381422583511bee0cf41118df50ad60bf42ad8b408897077c22592291c11077e874809f013a1b94225865f0b461c4c1f1804d03be376c6f78067015a491c87e86e5249f42342178e5aa48f077c2258713040a38bc9148e64a1fb063c04a8743107a1dfc04e86e51b8e457492e41dfa1d2027c04e86e50896197c2d183e3031e01340ef90fd1b9602b48db9247044e009c0df84011b8e01ac6ec5247a282373c0e08dc6a36f1b9421a914ea1fb077c874809f013a1b94225865f0b46063c026806721fa46dc0588dc7086a495a8dbc09d0dca06fc0e091b6a1fb019c0ef90e9013e0274372844b0cbe168c0c7804d015a43f40df80070382089c8998435227543f62188dc683bf077c10283e30896493c318809f0dca027432d90fd248d493e6e892291bb9491e6f88de4a1fb027c372809d0896197c38990fd238f16d471950fd8dca1bd437892290ad642348fe855b1cba386c28682fd1709077e874809f013a1b94225865f0b461cdc0d5871303be063c02691d31bd2471c7278067015a10c46e3820521f943a62258737035643a4127824321fb389c9148e50a1d31cdc0d58dff049609146fa91fd1bed112e39b81ab089636466c8825104a637fa6c8ce0b049e394a225c0b10e6e06ac389809d0dca112c6f98e531cce36448928e1c9b230f8c6ef8067031e013487480950e82213c3b080970dca0bf487681550a1a439a225c0b10e6e06ac38983e30dca36447028e4f1bb6112c70c82fd21fa10dc93a50fd889638640e083e31bb6019c0c7804d0dca02543a0884f0f1e)))) (q (q (ReplayFast.packedGroup 6 0xacc949920505fa2d4c1d68b7aa527066c21680a10566019c2a191971cb6498c70c52918e7e213439491aca5031a6c3479281024a04c416c52818336028403386e500460304066822702ae054c17e9280a51b153c2a986f50d361a3c378825906660cdc2b78347095a0b72944c095228e0442159c2b325124a32947c6f10de61b9413381f0a51b05242d3517f8de21bcc372917ea303051c0c891811bd20b3c19b528b8dca1002944c44105654a0e12382511bed49de8fe8e14a4e30ac4934c5f31585497612b80a2a4b31bc437986e5086645fc873524b878a1162922c2b11589490e19e8b46a47f016c915d1870379471e02685a31b8e08148e343e38336019c1f151ad809a48aa8bfc2650cb6197c2db867aa287013491e81151b7544be37a86f122571104287c5530a1e153a876c0a10445394e132912e9c8f05242f84da3840a355e158910c9aab09141278df68f5f1bc437986e504c207c22f8c4450b4f154c2a786f50de2143e255856e87c7031c158918e85671b9484682b307c602b46f743e387c60acc7338e5b0a1e393c8498e190be6169c70287af0f45169e15986e50b4a38bc10289fa8b4b052412c90ed0665143e1f182b31cce143c8fd91091c31143e1f182b31cce10dc033819b009a094c04a8741109e1e3c702850f1c3217cc17e81c10435143e372850b838e0892283c2550445141604d828e867745fc6fe42fb86b602ec21542b38dca423415942f9a202394a159c3e30a1a1414285925b033a019c02680b1056608fc04a874510561ec417c8e1505f6392c13182591c0238ac193c20522550bee2868e5f0de21bcc17e82fb04ae0c9a17dc50d0676397a17cd25b00ce0674058804d047e02543a38805105a397c6aa86dd0de21bcc12f91fb04aa392c70086771c56198c10286411742190c87882fb05f2169c2d2861520890ace28680b107c6397c282850b24b606740338149009a465c70a824d012a1d043a18745109e20f4415878f0eae1dfc3d882b30646392c19b82a91c8d0c8e17e8322864f19dc715866317410c8e37a86f10ad649146f542b3849a052470082b31c960cdc19982a90a0d0ace70081c1049a35540ce80670dba0bf410a821b06460c9c30a830f0be20aca283c04d21ee081471c83471c550cee0ce824d0a1a0cec6f543e38dca42346d18e5b0a0e143c6ab83e300ce013436e86e5016210bc8a180a1047e096c132826704c238bc7028e4f1c3208140e0819b1b8e02542d187410e861954427883d0cc21e3c3bf90f1043643dc11682290bea0aca8a1c4432285421e1028281210e43da8a1c6e50cbe368c2da8e64a1db0d1c7204e47859e48546ac4da39b46099c9438da304ca096c11f80a10a0a142c286819d07c6019c3728e47211a43b20efc1df012944d642687d308b543b602686dd0dca35547158e01016210c40e08205012a371c39f87410e86168c426884f107a19543cd878f0efe198413e821b03da185411485770565391e6d182611c8d36566ca873784561cda6d1c1490dea1bc437986e51b4610fc1fe84010146196c32f802700420d6c89a842a9b47143437284430cbe16d472e45eb800a015a1f1c14b029e17ac1f190ed04ce368c72750ed9b8a05246d18e4f066e0ccc154833923ee37ba1f1c3e321da099c94350ed8de61b94876843f07fa1bd4200835b0856008401381490de2196c32f80a3226b02ec33d85cb03b543b61f1850d0bd6053c0a581491ab2392c133833706660aa419c91f71bd517ae2f58da31c9e099c8d68e409b471b9417e90431c3117ae1f1928704ce052419991ad0a1a1b942f5843f0146196c14291348bd7392c13391ad1c710f8e37282fd20864a12192c261044e009c21f840083bf1d0c8be8058829302c40ef809f013a1b940a4908d225e49a2156c7a11c9505260a483e303be47ec8a0818f013e027402686e5064a06bc0d691112486368c84682ad0bd61d844278741228602522f5c15302aa031c17e8dbe855b027404f81df035e44441f191fb2282063c02682ad0bd602526d1d243064a06bc0a486e502ca368c876908d228746248de50ed82ca368c921809d013e077c19281af222206b40a483e323f645040c78097009a1b9404a873f0e82213442787290ec21e3c3e490ed211a450c063815705fa392c93892632457002402b51439b7e370482d92629b47490c04e809f03be0c940d7911123f60ab46d1432583be47ec8a19243013a027c8889101049a0c948968e0ea287490c0ef832524ee05241f191fb2282063c0268095228644b40d5910107c6077c8fd9141031e013404a8741109e1f240a486e52456423491f8017018e498c6e0523fa4561b9484683e303be47ec8a0818f009a02543a1883d0eae1d0442787c90e7e213439481491b7a49d424e923f24c638e291fc09f009a0d5400483b70782015a915c1df23f6383a8a1c7451056200c3a0884f0f921d848a0818f0dca06c48a1815502a6005c8ee82fd1ca642349318e4aa3bb1d1441588032496378a8a1c18f012e1b940b2914321da46246f4908d02ce05a47258da91b2617cc02083ef080602028c4c2fd171943b68768df2a287378c9408e190a7e06d48ee8be88e931d2404a510985fa1b9487e4d599b8a14346e042b59cce1434873414983be063c04f809d0dca0ad40d781ad029244448849143211a) (q (ReplayFast.packedGroup 6 0x395c1ac83b7093a12c41f18dc89713019c02680950e82213c3e48761056600ac0048005005a0fac0a98d9b0806059404345eb8a7e0ab437886f31c2619dc15985eb23f6086482d819b1711416e37282f91c22198c84692389713019c02680950e8a20ac40191fb1c260acc220921d171116968738e1d245a416c2d291b08bd7110473086e50566384c15686f10de619dc29f908d1b2202842f582f91c96198c68985f3044638422f5c0a10dca088c033804d012a1d0442787c90f1e1d8439f884d0e520ab437886f31c2619dc159814722be439c70e922d20b617ac2d2cb8b08a20faa29fc2ad0de21bcc70986770566019c02686e51c4e38d48c0819b211a094c8fd8e2b012a37dc3a1883d0eae16948a18e2f232214fa8a1c1490aa612ec24e91428a7f066c033804d04a602543a38805105a1d1441588030e82213c3e4873f109a1ca4159853f0c86115422991ad07d51696156820d0b49464668b86331a31384e70982ad08864a3a709c2ad1c26110c8bf4e138292110c70991558336066473091551b7d384e9408443055a0acc033804d0dca384c6ff908d0f5e08141218e4b1c2202540e08741238e213c32f86550ec21f2404c866121e208ac6c98043010601fc201816507de084c0aa4e138566462415686f10de6464433d9281048a110c3d7924d0b6a0f041e283b906b2384a8c8c067009a4a0412280950e82213c3e4878f0ec21cfc426872908860ab415986e50caa4a0c17e91b102ae2e2c00b801508a2471c1f59190a507110c37286550cb609842da8e1aa5030ab415984430f5e46022f5c2b300ce01342f5524d80ce013404a8743107a1dfc3a0884f0ec21cfc426879b0e520acc3728df51c22081470480590b460014003865502ae07b43308317050148e672585f31a2548568af82f8a3630acc033804d02ae2e2c002801500b209cc10a5181a4422e328afc6631a3144b66c89283220144468d882491bed16960509232855b1694156842d086610bc72990e6855b169412b8149055a066c8c042ad855a16940a48257066e0b3c1548333225a0c5492691fb0dca485491c42ada49a16940a482ad1ca644448978e4ea22347ec1598149225e2e263728e191cce423417e8b891cb50ab6033804d249a169412b9111012a47ec15986e52502457c1565281a49a394c2d2515f8e8a20ac40185a523f60acc8af524f8a761e82926c5a504ae47ec0a4924d062a0cdc896918105520b3c2219101242b019c0268e0f049a02543a1883d0eae48546de51f5a3ea06f2926d24d08823982926c5a523f6110c15986e5249a0ab670882f9211a0ab2926c5a523f6110c10c8067009a02543a2882b10060acc90e91890882386290ed1fb22bf2e3429f82fd0ab6378a730c19b033a393a3d0c6f50de2156c94945a582921e842d2842d251a36622d2d15f0f42052415986f50de24a342b585a5243a37822d2ce6104b2052419983150dca169491cc2f91bcf428c32d45a59bce052412c8333067248e42d24de78292096419983471bcd48e6033804d04a249328afc7a102920964199834722be06446f3515f88861e84880825902920ccc1a3915f1bf9487670292058ab6342a8afc1490f42096419983470672019c0268251012a1cfc4268de70ede48740dc5145a28a0252730c19d032237ba728c24921ed2d4e42787c88f431e840a486f50de22d4c2874e1784aa028a5a9c4410f430acc033804d0dca1e846cc8b531c9e06748468e4b1c2e364417c80950e82213c3b087c9240a4a6a70bc6e504b6196c3358e509b331b94218924e96a7066c3d082b300ce01345a98d91012a1d144158803252a019c0cd804d012a0acc6cc83c91c2e46243a2882b10061d0442787c903360acc03392969c2f0f04033819b009a02543a2882b10061d04427876105660d5400b83b702ae127417e83e30a86457c73081311b8936663a0884f0ec21cfc426872903360acc033804d2522366417e85eb8bd6055a6ccc7451056200c3a0884f0f92066c1598067250214fc61e855723fa44cc70b83eb079610147094b5385661b9412d865b211a19ac8cb8b531b3246246fa4d9983360acc0338149009a093c04a8741109e1f2472e83eb0812366405d80a29c13013404a873f109a1ca402c80071b8d2d4e704819b00ce013412780950e82213c72e87610f1e416c91c47a185661b940508b53211a110c72582f9232e1e84708529ba4c64a668fe8e10a40b1b948468e4b0566019c37a86f306aa005c1ab81531c92059472883cd0b3e012c8f4842707412d4e21682b300ce01340cd84431b2202543a08745109e20ac3e4880316a648148c49297a50214fc22783eb23fa44ca940d1fd1c31481602682b3088610b4033819b1b22025490281490e82213c3b087451056200c94b8b5307920f043a38805105a1bd43788355250212741dd85a30c861154949c56b1a154a060cd842d07c6150c6e28e6109624a02902c741109e1e3c3b0819b00ce439c902905b25254a5e0cd842d252b381429f855b1bc12d4e372873f109a1f4c21682b30de21bcc9488b532526345c61e83af1a221acc2bb86331a32116c33885d90bba184c687903f1a354a4e3a0884f0f921d840cd842d01360acc03390e7240a0fac17e8403080a10240aa8e571b360594022808096a71b9484687451056200c3a0884f0f92) (ReplayFast.packedGroup 6 0x58c060802305f61d2c8fc806b055637fc8fd8e11089617cc17c8265171235440d08e4f1b3311148bf4d51809a1ebc04a4b89885a394a3d7c04d0e8620f43ab914f021d0aae15681f123a60aac0c98de885570bec0f88e27055a474c6ea814902c6033c6d4874b22b21ca442687530e7e090c03580c1009a0254088842d086a12742a98e4e83e31b9484681f08453198c22d41f1855a47e40f8822923f6399487a8e4703e208a48fd8e650292058c06780c1004a008c17d874b21ea454c02682ab1b8236ac70a802f00d21ebc04a842d24b11ebe026873f0e86213441e87290eae015c088810f0782127415487ae855707c411491fb1cca05240b180cf0182009401182fb0e9643d48a9804d00d6470c15691f923f61424026873f0e86213441e87290eae0aac2f98da5232600bc154805702220f0424e87af83fa0ace05083b685571d0c41e87570e7e2134394804d1b6200bc02b81110782127473485bb077508a60f882fb1b221ebc87a82ab05f607c46c887af0e9643d41148b89056508a60f88d9105f61ebc87a874b0292058c01180c1045246e40a48163019e0304012815f02ca43d489f8e57210d1ebe15681491bbe39946e88dd91b9a01ac21b87af13c3067c4f0916f1b651ebe10280af055a013437280950e7e1d0c426883d0e521dfc3d78db3056207b40df82248f5f081405782ad0f5e03348ac8d9e8f5f0ab40268055005600c40e3802906b2375a2f5c33d037114267198dc88a0738ac70685f31c6908a637280a1044e36620f8c2fb088645fc22182fb045243d40f882ab833e06546da41f1888605242d382fb088608a487a814902c600940f8926b0bd507c617d8443045243d40a4874b02c607c413080c1004a355415582050a0617ac2848d571b8117ae37286550d1e1bc4379869907720efc26083d10cf514260e08069009a168c8e3915d086a1e0c6e288050562452a155c2fb1c5648f46dd85eb00d6463c155849d077d07c637886f30dca07c2281cd571b710aae70685eb0382471a114cd55055a05246e88dd91b9a02bc10282290aa612ec6d9819f1aad08a615687af1b9e07048fc85ef0bea01ac6e88205015e354402686dd0dca27846ed91b71b8e02548e387430caa20f4330877f21e243dc11482130d6a0aac5c685090a0641125c4ce011b4637023a5c0ad015e37922f8c14902c6033c7068da522b237d2225d2550896383217dc2ad23f21b942f882fb05f2494c17d8b8904aa384217dc5f102921bd437986e51c261d2c8fd82571be239941fe840105f649723a5c6e5211a1d2a72ac02502c51d2e2f88d911c260ab48fc8149009a1a6c34790e721ea057c0b18df105c2059401280c1019e09548998553093a395c73185f31c0237046d581c109560ac40178e5902261d4c3ac884d10561d2c3c080e903ea11fc2d18e5507720f3472e4e63a1ea38546dc819f227d395e0a48553009a37246d88e1d1c16067c158802f038212ac82d8e630ea61d64426882b0e961e0407481f508fe168c72b83b9079a39a2899c25521ea0ab48fc89e1210e44fc8998e011b820ac45628213142544fe0a48163018243d415691f9009a01ac21b85f31bea36e4158810f0eb220ac3a28095015a378a843c2ad13c205240b180c121ea013470e8e6720b601a492d875910561d148438094a25b18cc4fe50e7a3fa3992843c0ad1be537c637a8df09ccb0ab49324e1b9b7247dc6f14e13814217c40a486e51c2639940b1802303fe42348fd82ad23f216ec70d8e690be63972709c2ad088227842f88d91016202840a486e51cca43d40b180230182089c8468d99885a0ab48fc804d1c2601a404a8743107a1d5c82d85f31c0236646e0505b809a37246cc8e0a9c2710b4050804d1c2637d46dc806b056202548a391929ccb0ab48fc86e524be377a723c19f1b923704719c5f31b713666158810e8be30ab40a486f504b636642218e530dca096c221865b0cd617c415681490d361a3c851853f05c243d46ee4e29849e37d22f8c25b055a052437a85f11b3337540af8163019e110c6cc4df182be058c0678d999c66028a2f8c6e50162110c846825b0cb619ac714824b00d20ab40a4804d0be227846cc80950e7e21343e98e5d0cd619840588631055a47e41f290631cca156c6f84e33817606325c4c2ad02921b946ea8b891c2138a612d86e50886197c2da91971c35384e15681490dca376470a8b89a2ae058a4f0c19f0346371487a8dda855b02c415647c98f7a1eec1a247a388664402386c04d210d17ae71584351c5d169619e8b3e8a7f1c345f442ad855a10cc2178d991c8e439a19dc2fd05622af2159c6e522a10ab615682b30de21bcc70986770a7e1e8c88085a50cc62784102833a8b4b0ab4709853f0f46440489686f10de619dc0338147029201342d28095033a44fc8b78e2e8b4b1d0442787c90b4a383412f92328b4b1b948468e2b0566019c2f9926307de344c1ab84511c5238cc1e68c368a7f0ab437886f31c2619dc159853f22be384c2f591fb0432019c02682b3055a1bc437986770a7e416c0cd80950e82213c3e4878f0ec21cfc4268729028e16922f5c5eb02924554709853f055a1bc4379867705664854709853f055a1bc437986770566457c7098d9100ce013404a873f109a1ca429f85eb21ce382c1028b8900b20f041e483c51cc6))) (q (ReplayFast.packedGroup 6 0x15ac7068de31c320cf4256c50d0ab62f8217dc6f100de0d4437a869b0d1e1bcc213818905f611142a785530ade12b41f4c2e110e50bee37a86f10ad60bec17e89e10a1a23e45af8b85167e287c03881b51b090bee37886f50ad638346c48de31c32102419e855b177506c66aa819b00ce02246b28d671ad2014405b842f012a1d1441587b105fa066c04486f50de2358c3c8833d088a153c2a992190ade0ac42568d5e80df01bc0d88dd505f647f46d242fba3fa3764217809d013e1b9432f85a300d637340c782fb016a372a17dcdcf0382093c02880891ac202543a18dd3107a1dfc09681f5056236ca0d8c2fb253201bc17d8e4b0e8e0be42f983e90d1e06c48bb80891ada027c04b86f50d2e1bcc3b1803901060aac21085c906b20f3c1dc47639c961bd437986e51b26109c0c484090ea305a449c43e9835a0fa23a3c2fb00de027404f86e50cbe02246b686f50de21d1c71b803d0ec641623a3cab905f601bc08481ad24ae37a4943924e85f71a6c34782fb1c021d1c1708dc10562460c93b474785f602246d18d7085f747f40378d9f0d361a3c3a882e10e8e364417d80970dca21cc01c82ab07c60bf487e8e68856b17cc15a4abd811215348c48783a3fa359a3a3c06f245239748fe869b0d1e1d44170806f00ce063c04b80890dea1bcc0a48d9f10e60f8c17e87471b6e35946f0804f018e00e421780b5012a1d04427876102a205946a880808e8f027404f86e50cbe025c04486f50de21d1c1588d5f1b7a00e4031876382720ec48f847478382014404e809f0dca197c2d1818f0dea1bcc3b18ac3157a07d421083e70f0601144028747012a1c341e7905887c7025c04486f50de2359c6f18df51b7200e421780b507c612742a480631b0313ec2b748738dea1bcc21381891b620bf43b18d81056237844398d869b0336d44398d809b63378c6fa8d891b7210240b482b111c5367e3a88ab9836201ba3a8d1fd00de06b455c82fd0ea206b46cf4ab98de21bd42b58de3250a481470c49e19b2e37bc439c169081223d23c8c6f10dea15ac044854d1aea358c2ad8b848ec71b945618abd07ca2ae2193c133030d0c8e17e926885f702246b382fd1bad0aae1ea806280df47f403782ab13c23752155c19b033239848b78dbe80df450437a86f1064e0aac6d282fb00de392c17c85f30646143c1f4d2871b610c8e220832280df1a6c34782e105fa01bc70092451b8101be34d868f05c2052417e8dd7017a01bc6f382b122123722037c2fd0dca21cc55e8ac307ce143428485f307d2031c7058e67088207042a9849d07c6045c3ac8757105620f438c87910ec6006c10a8151005601bc0b2807f1b35379e8848e0a9baf02243728d651abe49c46bc42fb8556369434d868f064e0b847088df51b720ac489782fa9aa3108419dc3cf00c50bee9428b1c8557022412d82ab064e0bec221912f04b62e2434d868f05c202246b28d5f1ada153419d43279aa20c9c6d24db19c9e37a437a86f10dca15ac2ad8d049b4b44dc8f54da3825a38e2193cd51064e45bc191cda31c960c8c72d4da38de21bd42b58da31c9e44247334da38dca14348c48de905f2156c2f98d049aa3096c0448d5105570aac6b04d51864e110c6a84d9f811235d40968e409aa345bc12d80891aa22e242a64d5184b602245c682fd1ada2e2605e80a28f5f02d46f547a385fa1d462868b8c8e9702d46f4470d811202d46b143279c2a0bec70e84371bea01446e781492282378c193916f1c3a10dc70c850d23b90c9e05a809485f7096c0448d67055702f40f8c443014505260a4824b049237fa0a4ce291c2102462868e40811307c4044814904c60cdc16191b303e20c9c044c6e5211a07c40a486e50112058c0119091011243d40f8809105564402156c82b0ea10aae17d82ad23f2467c2f991a0812307c40a482ab04ce0ccc19b833905520244222928e812305240b180c102be059487a82fb012247dc0d08dee812336d40cb8dc481130aac0f882ad1b9a374484982ad05f6022404881f102921b947328dcf04ce0ccc19b833905521c3433084430cb50bee92480b103e20bec0a48263066e0b0c8fd874b0f4605240f8833700a646a23d1c1f102920ccc15686e51cca373c1208dd10886379a3a5c1f105f60524131833705860ccc378874b06a605240b180c10046057c0b281f104c60cdc16782a906660ce48fd804d1be2386c04d842d00d2446c04a87af1b691d2e0f882fb064f0524131833705860ab46e942fb83e21a6c34782fb064e43d43a585f1a41e48ec1a382dc864f02b41568dca85f707c40a4869b0d1e1b9417d823f06660cdc19c82a9064e43d40af816305ba059401180c1068e089c8888e1a864f07c40a4823f06660ab46e682432382374217dc2fb03e21e8c17d842d03e20aac94742fb85f607c45c4825f064e01a40358e14864f0ab48fc82ab03e20bec5c4825f04ce140c880804d012a1cfc42687290be217cc1938e00971305240b180c10046057c0b290f503e201343728333066e089c19c82a91c3601a404a873f0e86213441e876f0eae06e40878db485f70aac1568dd11bb237342178205055a376403581f10292013404a90930e8639946e7883d04ce1dfc8bc8336855707c415681490d361a3c12c8333066e0d1c8e782dc83e31b940f89251055a07c48e98dd50292) (q (ReplayFast.packedGroup 6 0xd3c14791ed0cc238e4134853f05f20f9c1f28dbd033e0ad2190c15504b602f4177828685f3013c0288db6856b025489a873e842b43d470a8df51bc6467c6dc806b00a20ac421780b5012a1d0c41e87570efe043c02886e5018200540b181f5013e49020aac1470f5243d40448d651ae2358c6af824f032a0ac40aa8d790be61e0a0aac06b00a20224372825b0e1a10bc04a8743107a1dfc0aa81f5037e07041138d6682ab096c37285a30886197a037c06f23f6055413f8da482ab0854725806f23f638440aa827f05f217cc71380891ada1bc437a86f30dca19dc3318b9d1a26052c71b832712f50856378815506a201bc8fd82151c5637ac70a833d0e5908660e281da842b01bc0aa86f106a208548fd83e306420bf410c82b50dea0f7403183db088215bc2a4854f0762027441943dd8dea1bc404b809b0a1d0f6e27d84eb0a910c8637886f30cee1cdc70642b58e8e1e8c17e8e2f1bde0cf415a42198dea1bcc372803b0072459401f91a5085223e447f83e511e908568fd80891ad215346cc83e882ab0854725806f23f638441f182f90be602246b680bd1bd21bd437886f30dca05543b186710072018c1ee83db1c9a15bc2108e490ac210146434215842a169c19080891ae201bc1f18e5f23f638540cd821922821bc437981550f5e19c4219870f01290c8602783211b811c3e05e82570e8a20ac3d8870f050d169e037821507c6169c05e86f10de60554338844105560f542dd874180420ee2387c2fd017a066c12b8339243249bc1548d59003e47920aac0bd04ae1bc40aa828e8b4f47ec0448d792212359a134c0b50156361210ac269042a392a134c06f04ae0f8c55e80bd04d20a3c37886f30ce200f40e28d5903fd12b68cc821a87c701bc13fc4431ca509a63788155869e0ba48ec406f82aa37640378dd51aaa374437883511b960cf4134827f1bbe374437886f30cee1692190c1ad22dd09fe6ea8dcd23d609fc1f3927e84ff01ac1f180b3032a014404a874510561ec439f884d0f360cf4372926704fe0c848218dce864337740448d6123d6084c11583211692360c0f280b91b0e2d121f1c4450dca198432a85b51bb909a603781551baa37346aa8dd11b9602cc6ec806b032a01446ed91b7012a1cfc426876f067a376c6e580b30e1d05560aa806f1c96019c6f4819104d246f41f18e271bd237fc17c86f106a21bcc37286770cc612b4892809d0142169a256c0b300a2090c04a8741109e1e3c3728e11038217cc10b920113f10f8e7258e4f0a1a393c17c8de91c4e1bd437886f30cee15ac2ad86631a0d09a613482148647098432f42fb807a018a134c4450de202246b686f30dca169c04e80970cbe196c33d803d1ab108566f48e4f0a1a1e820d8c4410a9d05560d8806f1aaa1a6c34786f106a205541348e011c5637ac028833d0166085472d81ad05c212b46e0426982aa027403781b104d206b48cb869b0d1e0b8437883511aaa1b9417d83e31bc2378c6f98db505620c8a1f1c53f0336019c19e80b3238a0f9c284804f012a1d1441587b107c617cc6fa84ad85622b5a1f1c19b1c163874158921885f71b942819221246909a6378806f06a2022413487611ad10ad63728b3f056a2d1a0aac6f100de0d440d88d550336019c0aa8e011c56397c6f58051067a02cc56182151cb60bec2a783e30eea20ac3a291a6842b37ac0cd806724b602545f48b4d0e7e052c426876f03710556378806f0dea055410a826905f6143a1f1c55503790bee37290ec84d301bc0d886f106a21bd437986770ad609a46f98def0a1a457a134c6f10de619dc19e85a5095a399a10ac6f106a2022437a8d69042a44ac71742158d361a3c17d41558de201bc1a881b104d20f8c0aa83e9042a02e422080a28e6f38746f1833d0b4b198c602421580de06c4378835107c61bd40c485a50e6e01bc0d886f106a20f8c37a81890b4a07040288d550336019c10a884f0e8221ca10ac2fd00ce1e3c88482150456366a2d2cde3248e36221f4c0890dca35e46b38d630be60bf4921415580de1bc41a88d510b4a15346aa81550f4638121f1c6e50a0648845cf41b1836209848cb41b180de06c41f180891ae21b9404f809d0cb6197c04b86f106a237ac55c8d871cb90f8e37281b1013e027432d865f012e01bc34d868f0de21bcc1a88d91035a0b841f483e305fa363c0448d651ad2358c6af833d05622ad26c3c0391ab10f8e0d68d5507c50fa634d868f0362025c04f86e5013a197c32d8d91035a0fa239bcde10e6e361a6c8c6f100de0d44379854d0b4a363e01c867b1ab3174c0314d518de201bc1a88746836301bc0d88ac39c2a0bf471586f106a237ac19e8b4c957338546ca8e2a93c31d1404a47618d361a3c71782fb8a1a0bec29f812d05c1169637a81890b4a0bf43b089e10a1a37bc39b8d9693c32cfc50f833d045636123b0cde51b1e38bc0b4850d11f116967068d891bc638640b4833d0a1a242a2a6c0891ace35a46b1854d05fa16920d8c1b11bea0bf40378df70dea1bc41a88de1067a2cfc28687611c091e46217918c85f71a6c34786f105b20d3429f41b180de06c46aa86f50de20d4417d81550ec311142874155817201440cd80670e8e0bf44398741109e1d848b4879102ca05540a880c71ab121ce2178095016e02d46f247918172459a3a3c6f10dea) (ReplayFast.packedGroup 6 0x1ef43b647a3901e20323d0c80f0ff91e5e40787ee8f23203c3f3478f901e1f423c1c835103d1dfe41a88168e23217c388477990be20823bac85f10391d8e3d9882e8ec31ecc403475f8f661fd23acc7b30fb91d5e3d987c48ea72014416474b9056200a3a3c82b0fe51d1641587748e1f213c38746dd909e1b723a1c84f0f7d1bbe42e86ee8e7f216c377473790a61bba38cc8510ddd1c5e42c86ee8e2b215c377468d90761a32388c8370d19188e41286228e1f209c31141c38ef2070a00dc71900351c3638a801a8dbb1c4400d43d9815a01341ec460b80a23942304c0c7009e44a2303c6e12425181637f90a48c071b9430245f58dca18222f8c6e50c0d17be372860a8b4f1b94301409187c202422a6c6b9214d14fe1b090728a1f00f482c4509811235e2281c0891ae5127e0448d70889702246b74429811235a2203c0891acd0fa60448d5c87cf02246ad43e3811235da1edc77303710f6690d805486ff15841e4923e869b162401443218e161bf217cc8350f2d0b86384903684d31aec36941499f660ac47a3409180de1a6c347809121ea17c2048d1fd04d247ac03782590292472c3728d1700de0cdc0d7809084d301bc0a491cb1ba6052403782692396383c5c68213151909a60378259066e06bc8e58090829309a4347869b02920b7434d8127054d09fe3d987cc84d305240aa421586fe10820a4c06f04b20d1c8898332812b21343af406f812a38e404a8e3700de052404a815504d2051c34d868f21ea0b6c3d486f1069a085413f926102c509fe19090f50046033c0fe813f01320f4c031426980de0c8404a90f50dea1bcc13f809700c60b848da8269027d0b8637a86f3084d09fe0378321012a43d437a86f302be058c067818d027e02e4031826987b2108204ac14900de051c04482e123f6112c04a91d31ada392c6f48e27009e064c099806b016636a406181391c9a09a40d48e4f07c6101a134c06f028e474c6f481491c4e392c0c9804f23f6112c1f3815e812b1bc40a4835100de43d404486f50d1e1a6404a8d711c5637ac6e0813301660cf409c8e5904d206a472d8569098212842ac8bd884d3396487a8dc11b56030c0278deb2342057c0b281b90ee620f43ab8111093a12848f98e5a812b052417091fb08961bc41a8806f012a04cc09c82f9009e067c13f809d03520f8c1348da11bda37bc06184a107d109a634790f50d32130437886f50ad2067c13480b3067a0f6a1f1c43524e50f6e027806b07b605840b2911884d338b41348e2e87b7013c01180c103fa0aa41ed810e84ff01bc0a491fb08960be40cf804f02c60304217827f07c60fa61ed811087c737b424e84a123e637ba13fc06f02be05940a491fb08960be40cf804f00d609fc059833d223109fe037804f029247ec22581471b4e09fc28187a905520adc1edc75910561d141f142f980d605248fd844b0de20d4403790f51b6a36ec19e82f907b609fc8df42f9a3f61b94442827f0a11025603590f5011235a48c28d5f1ac6013c0cf833d05f2357406183e9035235d421a80950e7e1d0c426883d0ede1d5c0de810f02220aa429e853e87d3022487a8d5f009e01ac0af816503721dcc3ba883d10561d5c3a28111012a127421684350aa635d217cc0891ace35a48da8d5b04562912170c14900de43d40a3808905f20b848e98d6d1c9637fc6f48e27032604cc03580b3048636a406181391c9a0fa40af81a91c9e10c4203c4a125110fa67268de91bfe090c0c982f907cf05941eec0b300d61e442b0911f0e7d0b8603790f505f2052404482e11ae2380471591a11bd6370409982b101660cf46d582b702721d4c72c884d0ede0c9e2b081bc85c301bc87a869b0d1e0b84378814906a214fc6aa81470f520be403583e7064e04e41ed819f07ba025c05283e901290f76037814921ea1a6c34782e10de20d4429f81470f520f9c193813302720c841f28063078243d417c8d5500d60f6c0cf83e30e7e1d0c426883d0fa61d5c1f481a9080e05941ee80c31b4e36b46d7855708b202cc6d04407833e43d417c8161233a030415881111c06128470243e9a1ea0be40af816302ca03041ee43e380d621ca1eec19f0e7e1d0c426883d0ede1d5c08782b11bee378438b85ea87b743d46da8dbb032a02cc19e80950e7e21343b781bd0372370c2ac81651b8a06a40af43278a7e051c3d483e700d6355487a82f9011235946b491851abe0ac40cf80950e8620f43ab91a3056f030c0874149829201bc87a869b0d1e0adc16d91d8856f052417291d884d315642508cf082ab02246b5414980de055472591fd011235b419080bd00c60f040358de9028e474c0c98dff21ea0be434d868f05c21ea40a48e110bde17d43a5842f012a1cfc3a1884d107a1dbc3e987571c6e10bc0c980891ada354c36e8133027236a472680c30ac2043c088845903760abc15b849f080e05d4822421584d214fa0aad1fd00de43d434d868f05c208543788327069e0552190c03b07b505560aa80bd028e1ea487a86f50de21bcc01e82910ce2415c21083211c710f6e37a91de864314fc28483e506422bea193c6f102aa02f4379803d05de0a44155867086430ac46fa85f31c1508568fe821484d30f946de8afb056237f210ac06f21ea1a6c34782e102aa02f412d8149042a01a40a387a90de200f482c83c10642))))) (q (q (q (ReplayFast.packedGroup 6 0x7fa839c257106541b6090846d092613042208d72a0b7074c0ea86a2a03701a412091d486bb0d7423683a50b9e0e7a6b9c3591ae5405e0638e469f4301ac21a87b09ecf3da42058f669f37155c2a04efb880a104477d4f999f32155c2b08f9a9f33405c2ad8f989f3f3e8480d855b1f3d3e862ab85611f4141661e28ff6a0af110c1de504584aa40ce0e3821ea05b3be40198f16a04b185c7094f778aea40fa7a8c5971e8f40f43654f23861e0d0a790c47309720d943514f018aea1642734c409080a3b22733c6a51ccb1b3418791e09cc70c3c13a904c9cc3199439188469cbf17bc31483f89cbb136c3af87329cb700b420480749b5b14341f54d71885e35c23c6c259050d006621b85f3049a02ac20480750e6a1e343d783ed07de003400c8dad029a086a72cc2590669395e3d1873e907700dc41d4e538be61902728c25f0145393e84690511c9b18a4301474d878e11fc3a680569c97030c0638eba8e9b1d340744e4981b6058a723c04f2511390602580289c73161471ac6c10d4538ce04d80990cb538be050809b03fe007c0314e2d8cc60a02715c1a501aa0492714c4ab1c4f11041de4df1887637c270ec19322920452196c1a704be0cb2148c0bb01050a2614880990511386e12c83369c3313f48454e159c2a0c24186830b1185385648183111699202e37684c5101538367068313061a28b2709c5730b25384623284c50905383634a8e0512061a54702830b11b5382e179834e9c0b0bcc8e64e038e061bf2700c52d0df937fe29684929bef1af42eb86ff0da9056e067815a9beb1a5485d4df38c4a1bf26f8c361077137be37f86fc874f18ac33d439d873a00841d34ded808a105c6f5c35b073d37a63c8873e9bcf1c0437e4de58a32158a6f1c7e110261644343848084731ba4376806500d208e26f0c5d90b41377e1cb84989bbb1b0c16d4ddb8722376623684969baf0e4424d4dd58e0a15ba6e9c69d0b42012c1ae839e9ba311b424a4dcf8d86048416d4dcd8e0a1bf26e5c57d0b4d37263c88dc790921b226e2c7e30905370e12f83329b831c1c37e4dbf820a12622c0c5810afe00a26d8c51b1b6136f68f38342847309d411c4dbb85de0d4a6dcc137030d36de8f086c89b6b181c3fdc7fb10861b226d9c7090df936c623385149b5f097c8dd4dad80d610dc3d84ac386b249e2039c1b9158601ca6d5c3fd08020d6c82f4da99b5606646d44dab9b563c840d08f769b57067c0cd81a31e4536a60ce819b1ea10ade019804f0152369c15b913d0e69369e0b980729b4b160c2d34da38a6206326d0c0390101367e0d280d502b515b627d85678ada1be42b34d9d80e62b0c0dd4d9b81b6056a1ecc33d032a0f626ccc19f0562043a6cbc1db05320a9a6cac359097621ca48ac6271229364e0d78550869b162c1a64d918b7a17043514d8f8a6a1bf26c4c36506c61a8a256c06904960bf42564d878a5e10823bdc77b03dd05260a48fea9b0b0d7c1cf4d8388ce14426bcc28b1aef1c1c1a74d7588820efa6b9c3cd077135c62198f009adf10c43d84d6d8356028a6b5c02d078a104402b8d69a42e01d26b3c25b051a18b433686fc9acb18a42fa4d63a17e0d026b0d13d2239357e2be85a09abb096c143415184b619ac145409585fa092c04a878d02a2005410d415185fa066c0a84d5b85520cd26acc1af1579355632480a29aa703340924d518b460ee2683c1bb00ea2b0e8bd8770906f111441b4abd84ce41b255cc44109760ef248ac57d0be923e63a7873891eb18942fa48858c761162439c441076d217e33085e090bb104403a485b8ac206ea42cc3cd076d215e088910f03e9006e83f801a90ab026404b833290a7462c38c485185c60cda427c359073d213601383a0908b0f2402d483d8f62447241dc47f01d120de133865c906b044491b8152905f0d641df482d896e41ea415c49d0b460efa413d17d00b120962218359077120863d486ee8f3b09043ce8216903f185c39b481d84ce0cca40bc359079a0e8a40ac6290df9203e83a8590901b45f402d480786b20e8a402c6ef0f520d0a1afc35f06ba1a8a401c043083e020a3fec6ff0db51fd61ea82fa85bf119c1b7848085af0b5c34a82de86ff01341bf47f380a2371a3f7c05122891fb61b0907c8fcf02c492547dd886236723e8c24524cd1f3e0359262856f064c15b47cd832649d202cc04d00b10156026805480af013402b405b809a016a2fdc6df0bf517e636f85f88bef1b7c2fb45118dc214422cac6a70b290546033815083db01440f6407780ca01da10bc069042d054e033815282af019c0ab407380ca01ca1f6c06b07d907d602881f483df01440f741f380a207ca08bc04f022d044602781108227013c0894115809e0452087c04f021d0fae03583ea87df01ac1f7407580ca01d2243c6a9090d1216354848489071aa4241421b80d2086a1f8c06b07e11b2e35286ca8a2b1b8428a45138dc2144a3e3c6e120650c1e3718306860b1b8c18243038dc60c0a180c6e306011b3e35286ce89031aa424047c5a05a24523dfc30f2049165e35385968b231a9c2c845938d4e164a3dec8450fd91eee42288148e6f215439b41c390aa070a3d9c8550f9d1e4e42a87928ed721543b5470d907a1c323a7c83d0e9d1ec642690e88f5f21343e347a98f7a1eea3ccc7bd0f311e2e3de878a8edb) (q (ReplayFast.packedGroup 6 0x24ca951c94f0a56319a402c1b510094a863578bde9a4306d490f4cf39a421314679529f86c210ec1fd49558992255294ec467250d4a6e36f85750c221c8294cc2670ced4a5e19e8886a52b026c20052938d5e33ea948c14b12454a3e04f83349b7f14cc1cc8dbea4a71abc929528d8c2e49e290fd21f0d914a2635886caa50f1b7c2bb86ad107249fa942c79110314a0e1c6912ea50313246db527f90821b2a93cc73710821b3a8dec5cd237949de7c1855b1fad305e26684d7182d49d623a86a2a4e7378c4205059a0b23a9a243c4d3090d354e6a98142a4e318447bb526f8c66334a935c373212d49a6025842aa4cf13442628c2ca4cb0e3c2155263836a497e6de86cc8ddf185c377525b86e6491a92cc8410d91495e130867482f706d40bd5255899632aa618c4d109a613146184f9984c2196a789c4c30aae15847cc847f1e25494e2668db6a32f02c48cb4d9d81523672256c19b09590dfe058837ea42b02c490a51bf815246fa716c0b71c59494605681ba9f3710c47cd506d89c241b27b1c6111ec5129e35784a68dbb014436e4157833a055a42ec0ab10b9369e0198da6a49f1c1433d524d8c5a19ea6b5c0ab1ad51f7605a87dc8fa302cc3e847cf886e1f3a880c52d220148e60e79238a427012c90951fb885e47ea925c1a902b9492605d91e4a38300cc8e052478c223c028a8c60f22a138462908e10a48b02f4155505d8e0241728fbc161004a1b940af809f0802069c0374dcb8c4e372a8f5c1a923ed16c62d891eaa23b1c0488e524381f245728b7c03922dd33b60d48ceca08309748205241888a0984051523f888212ac561502990861b2a3fdc6af0ff640a291ec61f1c2548ee12b8202a4730afc1005237838a080272fce5f0c0548d635082dca467030c01787cd245b442c02b43d9805e0f626a9cd53028948a621f82610c02196233cc1c10cf124c628d8930a443400480685f31f8d3d8e1bb8f009dc729cc30d8cd4894f132423284a6926314a429389309dbb3b747718f62a43b14b424a46b38d661abc6a3521b8d861b041dd5219989e18cc62852178d8612ec16e4abd81722af290ac3c90ac2117a6d0c0b91b41484e2cf9205838e076a900c1a902b547f62c38028a17f148426990bea3f70d5c20283eaa3f316d48c851f781ba058a8f9c6ff05e61b528f8c6290b120fdc2d3465783560cd232ac6550142195a8f5c6910d2e1a7486b91e784ae07fa8f2c04500fd478e30e8590a2cf1ab42b991670d95477e30e903ea3bb14dc0c651d38a6612628e7c51b08ce12028e1c8410a36119c8e151bf806646fa8e5c1930166391a8e3c2a9065901ce0b980a900e547161a383349dd301940358ee8a3871f842404edd82e6059c76e470d88060e7a0f3c03300ca030c0c991c101521ce439a91390e1a1ec40f3810e9b8f09d418783448f2f128c3cb8dc6a38305cc8e046dd80d2070436e51c1815201d28dfc1731a0d23e601980a911f146f62bd85a08e3f1c7c22e51bb84260bfa8dcc7250d9d469e05691a6a36f1abc36451a7818e469a8d9c0af040a090c3d88e470e52001402a4f7d9e0a05a47be51b183821fca8b8c24922e141b6361906c893f46540f740918122127a7d4c51b1f51469e0b491a6a35b15d43088592a35314cc6e84f5d83263d728d3c065005a01d439c873522fa44e43d8805503c2043a47cc17311f1377e23685331bbd3876158824f1c39456e29a915aa02f066480b48f980ea23e407451a58c5616828d1c03100ae0dec3a1872aa343187c2cb42eb8d7a0bac89b519f88ca12028cec279068943060cc819b218146664ab84cd12d5465e22c8827904e1f5a8c9c021004e40ac24b47cb8f821f2a8c8c443077146362dd8832a313026c04c865ea30b105c8c1c35b07f1460686b81fc82af14340ab517f809e06848ea4679849207d233ac6750dee19e28bcc0d9096e04928bbc199018e059c41a516f8172018a8b4cdbd0d9d0da6351843f0bfa0da41fd51679082204c2c847698ed205f28b2c6c30d45456630e9158a2bf14c42b5515d85ca433a8acc3710b21455e1b98de2a2ab1bec8a9c189030e0104041512f8af644ba6f5c5a1009637aa8a8c6330bef15dc2fb514f87060e54014514b8c3e0c3c138823ca2930114043514789fe17828a2c81b0f16081a8a1cfa71f6617cc7dd514183ca3ee289fc6b9226f1c0c36a477b8ef6016289acfc71df208ac7ec51338a5e1c2440a512f8b9e1682895c4e921d144a635c86d4a23f1a841534e579cae158a88ec4e521d1446e278856ea2331e4424051138a4e36da346c7910d19444631586fca21f0f9481451098c8e19ca786cf0d1e0e05a4762510189de124a87ec6b1207d3b6e29684dd1ba13b5e321875323a93b5676a8ed705623b6a845c6ef0eda05fa843c6a523c53f2e2ba85929f53119c2414f3784260f947e58f3705623ea22fdc3e50bf516b62d686a282531be40944f09a10e3dc2770cee11e113c3e35890fc9dc3422c787816f1dc13d86384856e9e133c247b050fd85761b24393c727109543de2878352a1e31e4442486cc90a7052c4298300a1db1c9424150e98d761b5a873c7230e2d37166e287149bd337a424050bf8d4a1b2442090a790261cdc3418592a14b212c3654f099e1205cc76d508b82ce05a47634ee382de3b8a843cef102d23e1283ec25d039a) (ReplayFast.packedGroup 6 0x32ae65584d5099230b2655cc1f099e32aa652cba7099e2f22613cca509aa13246134ca5994a133c60c53dd88ce146c9a953db8d7e17229ecc0f9030e018c9ebce2b02794f563588b32a7a738ac0c350d98a620e2c86c846f27a21bdc21090710acd4f46298856ea79f198c38f53cd8132025c19a53cb86b20eea9e4c51b0a4e31f29e3c6c10b914f1636f8cd8a78713ec6ea53c189c637529dfd1ef08b94ef6233851b028e144c29d8566a6a74d4c38c53bb89f60f7a9dccd170a36336286ac6b90e0213e486a53b78e0213e42b753b58136154a640cc810a3614746334c819976149c64053b386e24682657c46708d232ba9d8c53509294ebe1878aa0a75b185455053ab899a32a2929c6a524a54ea638390a306a54e9e28e8c86a74b1afc35191fd8b0a47f29d1c4c919e14e869828028a73f0e1424c539d80960e8401381daa7371d643bb4a6b899a134c535538b8c224e2a87ec61121f936d62668db4a733137c6e853978c5a10aa9cac7930f6d4bce239858525e54e4e2398e38a72347bc22c538fa1561f1a87ec57521f94e3630f861114e54e2e36488411f97204c7e54f23861e281a410c30f10423c8a942d2851ec54e261bb8373181d4e1e40d878b20454e1617385d520c94b2e9658cc6a707040c03e91dca7031eec812534ba69634c29bfc5210a3232f283ac53720e94df61b98c68a56b1bfc35e82e72569181635d84e90c094dee0238218a6f313a436c4d379a6e183c9bbc6150c222a729bac52114d941d63168dee8bf315d42fc4f018dbe41d478053738dc21b7c689537184f22aa22d4c5770d6a18cc0f285a8a6df0e2c99352ab804e11da646d2ab19194db66c483bea5371a9c94d536ba50a165a0d8c1b1098136d63578db4a6d309c4811536788e6412a517c279145d4d9617791cca6c710f41fe536184e619929afc4730d454d7622a8d4ea6b7113c628535999064d5e2278c3ca6ab0b9c8675353a156144a9a8cbb5061e295217ac4ff05ea419a5d8c453089e2ec29a7c2ed0db14d3613a8664a69718cc6945097887a0fea6e4c6af1b92425a9a4c36f212d4a060a381869bc318ac6f04cb38d5e4a0263ccc7919654d1e1b791cea68b4d14310861314e54d16631861514ad1f1e23387c6a06b119c81a4bb9803e009c1cf4bab97560dbc5dc4cb399664d0e291851918b532ce62e851d19654d063408de89c6b15ec71a531d8dbe4c7299fd33f0c26185452e533f990e1884549533d99160dbc6214ee39dc6183c30a8a74a677331c26b8c24a67309cc11a4b27964e13445744d098a42146c6844c3198622f2a80ec271068130c626b8ba698372c0426a8ae0982f306c6188c172671121e290848698533e942ad901c9837306c614933a994f146465d4c1b994e33142678c1a9853132426a8c28a67731042638ceea67332bc2658c22a66f1ac43568b2ca66b14d407d849908de4cce238904aa027026c2a54f958aae15847ca4f939f26156c8094ad3831a02e409e4ad195aa2b4c8a88ad0a6631ac43578acaa65f028404d828a9a2b1b8436f8d1497cf1b8436f8be6a65b148c28c8af0a65703a488281baa6530e5c1ad83faa6330bd436d5317a62e184c30a8a68a62f2ab43108c9ca29b4c5c30a860f156142de0a390b69933326430986150c1e2992545c04f22992a265448d130c2a2a2a544c60f0c362a22557d3190c2a183c5574aab9556184c30a8a6695572aac3108c9a942318543078a10a64f14d407d84f509354c96307861515294c8e2e4932188860eda941c62f25054c7e58c851d15e54c763708d16a63713fc83252cf8dc24b3a98ccd490c362aaa98bcd4b0c362ab2989c5210a3232da64cd3131932188455453158a4a148c49c53138c32186c5314d379a6e186c30b8a9aa6231ac45984d379a6e187c554530f8a46146463e530d8a4a14644b2417b8a4a05ea985c4690a214c2629e8b16a60f148c28c8c7aa60b1b042c386a2a607010405d807ea6034c0428c852319054c06645851d1a15340e642851d1a054bfe28c88b8a5fb242c28c890ca5f71a946db5099a1321b2297cc36b1e8d40f681e86c8a5ef18ac2bd85cb0b414bd63568c96a5e71afc35152f18c22185446852c58c224b12977c43f0ce94bae97585230a4a24d2976d2ed177614ac48652ed8a46149448252eb990a14ac4b552e9a5d2322c2958972a5d3148c292893ea5cf09c482652af8c564aba972ccbd0a3a31a2536ca6d0a3229ba971d2e30a32147c4a252e3996614944a152e1850e19d27a3c6111e8e3c0296fc61f0e6d4b761b98f012233446440c52db88ce33962328ce4a5ab14a496a41e780a2079a96cc51b0a42341296bc4d106e6120296ac51b0a422582969c51b0a4e320a968c7bb0f714b3e2338de8a59b0ddc6f14c798a36149c2908c78a597146c2908d0aa5931bfc2ee86daa58f134c58f52c58c2a28ea961c43f0ce14b062978564a57f177495ec4ff0db54aee29088ea8eeb1dd441f52b98ae61ab481f5225a44a19ea917d22f0cf54ade36082dc84d313b41344de98d5237a295ac5d10da94ace35686caa563010c04352af8dfe175c33852ad8992134c67452ab8c224a9a954c26b0cf53236646861f0c3a298a646ca9b0c423232953c6150c26297a952c0710e7e1e3c20a493392664a94496852312894a96292852b18b924ce29385210a52))) (q (ReplayFast.packedGroup 6 0x62604b81888b37166c59353e38c264f662919252a1a7434c603535f8d864d7a9dac1d928054d9e0e28c309c730a5c71c4ca58c9632ec33b4ba9842608d2214cca5099213545d443e780c604f2198c42906620f9a9acc6e10dc62e329a1c389267b11bc24c4b5f96be2e1428e8b6096cf188430a8b6696bf14642918b5ea677191c30152758c4218545e049a38d7e49d20acd1890ce903c60ac80f1134506260b18188934703e40c649a19342149c4d14db786b2412a672d3db0a7d101e05084069977095412d8602995f15f43158647208a180a428cdeb1b950b7e12a821e82b314c429a91c30a6e14c473288510df218ac0ac85cb0cf505666db86cf10821f843528159263a14dc29a851719764c5c16f830924f105664288db70a6214d437c8f3721a2470c1f085370a6a145c6578cbb19ca0562657c5350a6214dc65d8caf0d9d442602585a09e6f18ac2e5910890a336dc07891d710a2473407c829b27c521466db91d70a6a14dc79b85310a2e03c4152818502c6425497b924323ae058c28780d5027a130c428529d861e424e1848a2c8f1b21543c6501da31235720accab31946337c0ac8d1a880f026c1434331a1260cc4115840690bb00d442e4db78e0e03c46db4f37a08a18ac2be90d10c0619ac6f54db7a6ca03e4177829b030a43e41a74c1b86b600a2428ce650d4a306a1a8c0c3022103c607880430e0e18ac1a886fd0d364d921a8c7070a6e020c04c8097013602ec9d4885106a133969ac8ca298374c5c98e93370d9221043f082df253a0c2c6db42df96f22e345ad82df16d50fa6945806e81e303c499a83e88b37306c26b859a96a32d4479b4cafa48632ba5a8d40526cd2926187901c88973a9c7ea82051f690fa607892f722de18ac67287051b9a1b940eb8225080e0fa4152815487d3112c37283e92676140c1e1847f16a2307c1098a48a67738a48af5329835a04f2980c097276937760908c311bba4b3e13181fea41f099c32f43d9840a0f626b3c441077133966b380f125ee18ac67251ffa80e2aca869cba3062e2cd26b3d0d301e24bdc03691c31ace32ea8b2c6a524f1434e07892f71be243462be862b2802372a79bc29722c9359e92193f91ace39966998deda7e6328a6b3c30f266e399437193170d9e4bec42093430f262a6469682130475339629b8df1084132ee86990d0995f2104423884b0fc21e243d48caf197633946278a5513824da45754ce58ab6113c5349203139132ee42087e1195e1fe463c8bf30a22119c634844f184932be6858cc7267a473a2e1ccaf19ca32ea2cdcadb15c2134c57444898c4227220acc30f0c424b3a078c62b0b36172c0788705282903c60228489267612248b780450b3637b41ac839f0a6e170c60b85030af6075c03d85cb20964fec0788d670d264c8c0ac91ff0ce9056629b864f0c9a05626b3ce3527b1170e2bd85cb0c561afc82593fb01e211d435186f1241e19ea244cd670b3615ec2e5862b008a130ca0c8535072e0e24248848922d6026404b809b0176215433a867b0c8e1bc41119329030e507401493fb01aa1a8c71a86ab0b864c0459a8ba31a9a328c79b8d1aa6031a943648841263a4c5c980873727d70c2c1878b4c9acf01149f58d6726770e240eb933aa807412c9fd94029acf37b42cd857b0b9601141ac839f209601ec07894210a6e483c8f68d670142095ca0f54218c56166c2e581d706b2412c0788045073e01ec33a867b0c9e193437c8158a83f4f6c1db53eb8b3615ec2e5862b008a0dac03684c328320e5c1c4848922d602ec33a867b0c8e1bc49fd86a30d562acc36488410f662a645568a69151a0f949f5541d8046058aa0dc6c127ee1a8aa0cc59b0a021afc2bd8ded008a490c197806f06b212a4a0bd3fb0d45505633d922523d9500e07882a68b3701142cd80bb050e020c05083870771166e022859f0b36075ca018ded26fe245433a918901060e1c8c85403872e0e248b5809b017619d48c483f92805504e18b8b9ea823188411e540f86b24fea732c6a5262e2e7c5628b950dbe4d0c732540d933a26a418b89b2a6ff18ac11293ff1b954b2e9bf92caa8170b7406c86a2a8134fdc16c54079a9a084c5d154058d8649d2a01c62b0afa50062fa81c727fd4a765168ab3155a29e45468aa714260a4c352929ca7ff17d4325821ea7fb03c401453fb85320a6c01453f9945a2a645598a45262e1b8c18493430d4a4cdc6db53f7853a4fda943c6a5250d4fde14f8028a7eb09940ff50dda1ba01ba8d9c05123654fce2278c56a7d7148c9f553f18ac23e120acc029014605640c3520f80de483c0c353ef8c262eea9f6cc8b07ca342a9a1c52126854fae20a844f0c26314292fc3170612497a9f4ceab1fb24f9e1028fb8a67714d4815802901e612526e6c5311b99470e9f391c326754d6662b836f19bd434e5da8bc706de2f5a618c6c321a52fce9ac8d0a97ab1a8416c4b27964e2c2a5d6cbad17662f542688bf2975b30c426a84d317594f9e62b8cdf09a234ca8e1c4d509a6310a868cc0717fe2f5c5f491c321a14f9636286a296f712048e7846516f5034e06880d30d454f8e0b18184a7c31be40c344ad838212b2972c61925f54b4e35786ad19ed444e12d828ea0e31a942649112a0d318648434db38a6236ca6d5d2d325c90fce8348dab07e641c29efd2f90935) (q (ReplayFast.packedGroup 6 0x546e75e805f009a014c0528ecd028a0b1c17482c51d7e3b1c12781950f62000c7298661051154660ca82450f61017e02f951b281304c4762405f825a048421784331d963b4c1b094610a7e546436085c500be5022a8dc121085a35fc0a282cb05823b442198ed30b6a4db2a8cc42d086210cc7678ed306c20edc0308d589c830d7c72055178132026c32e45b7847e090412182471d823afc2db8ed2aa2b0d1c762551388663b4a02cc0b100b154461638ec4aa1f0954143550d85863b12a85c6091d7554261ab8ec92a0f0f3ca5c51b180d246c2a82c2a92a073b04196c32d1d75540609c8ec4a9ff423476547f384861fcc0df81c1213e3b02a7ecebd017e06546ac8ec68ef7000c008877aa9f716d476854f9893a04426abcd571d7153de19e8ec68c871d4c32154f59d7a06440cb8ebb1d9e53ce25d8e2aa9e302b475e482984a610cc1db83b9093a12ec25885a31d9e3b340d186431f361d2c41445b3825a3b122d6c5b30b5953be1e691f8a2ab18b48aa54ed8c3e187453454eb89a62a3a786c4d3140d05be0b78f0ca9d32ffc5cd83171659539e5958bfb062e2e62a72c4af09521a8aa71ca4529c3284c18b8a2ca9bf12cc25c90d6a9bb1b3459554db8ae616aaa6ccab31532134c53c41b9815a06e2a6bc4bf0d45535629b8420a8b310442028eca904f02c44139458a9a710143e554d188864cec2e28027077d533e2198e52a99b1014a2c85f329971f545a983eca8b31014a2c4e5381620f2422f863b00ad09361268e52a9931ae4a27c647289d531e91d9463081d53165868b79062e2f5aa61cb83162e0c5c5ef54c188d2128aa5fc8c5176952f60bc914a918b0c3c18888c4a9771bfc31286710c8e38a471384b90da552e601f80629dff0f940388efea96f14c49e150718d5e41c2854c4650992120a76fc6cd21520bfa700c7051c013b7676e8edea96b13bc6ea54b38a5a13bc6eb54b189de4872a57c4e1020246a274cc2f326f1398e30d8e629d233a442f98e98a95b05a40dd54ab89220e8aa54cdf1084d529e31785a0a94b1b7c309852b0e6d23ee357903c91ef529447d852111ed5296292852916e1528e5e58525120d40f681e9246a74f14942908946a5fb25a42928d0a97c34bf4292851f17c14c3e98793a71a094c36986896f0a3e3412a50c6df0c1e4beaa4fc3130a4a1cdaa4ec6fb0ce1526e30b8664a933030c0d081109ea3185c7a85497a2f64702a4ac0b128593c063088f009b7b1ac46de5493a2de04f29edd3db0762179a6fbc2e71bed52467dc8f4b05623fc2a47c317291b1b8c184904ca91712ac29f548981a600a25d4c30b1751378e6f19258909b007c4265487861e0d027f0c3c51fc1520629983970925501ea038028a8730794a1c53f98332064473e532b809a02bc12089e0a5c713c424d52298186064c9954ed98a6205723e5c35707da1f2c1bd403980724fe2410c3e906b601ba207c58325c505bea40816f1db108a633592288027002405880590e661d64398871d002610cc3318e2d0452077c13e9215063e103c2068820a90b14d424c54838c8e3692a40c1731db12f563498bd49edb01a40338f6ca8ff029c02c547d8d6a07949db4f118a66126a785c6a90a521cda76fcecd1e1605a47884ed99dbe059c76c416f82de3d7aa3dc2a506a551e60638110a8ef416c10f5475834e057aa39c43d230516de0e685b703fd51c6060815ca8df1b1c2f3546d8e8a06f2a35c02d00ad51a630d86171499519e35886af15b9446e296911aa8cb0074a32430185260c02a32c025074147d60c991f5021d1d5e3ab873c9f2b1c042b7485b816a216a7c9cf951f2525b647588bb03ca25b2a31c1cd04ba07f2a30c43b06c20efaa2fc21928870a5c1718047054d0af631394428573013c02882bc80370af415c804f0035517666784f11a45516e09081429bcb14f46f247258e4a46daa2cc42f08b5139638084e49caf149472b53798d764de2a2bd3fb005203b415352bd85e61bfc95e536785ca0a5c9b38ddca8ab040427a849685730ae415e819f0221514e35086950981514637286291c05513e2c185c8a89b0b8c867544b861a1cda93cc6a50a560c4493c4c1b8096306a6eec2e51bb908a605b822883bf01340ef54498b7635ca111c1a109420d420eac223043e07542d354478ab2065c928474d805e1d32a22c47f06f13e663008f98a88715f43015441815e016218cc319068150fe3978056a87b148c39b446b818611ac252543b8296181aa1cc293057150de23284a2a86b02b40dc9433a30e015aa18c3911bc1426629084d3213143b687686c8a76f0a4c18b82b8a67717149fa417b862205ea716c2471c59139635d84e4a5c7189499d52d58a5e4eda2fcc6110bf1457e384915ea34f4b5497143258c020c9255ec1af1579369e0548da6a0631af48184e1d80a23872860c04f234d1c6e027871a884b06448604423884a1bec211542f83260d42a16c3c50062015a3c0c7810e5e015400381eea857019c80b52df8d4e4b7a853c6a7214d50a628e87148b0b16141db44e589ca1b4aa13c8130b2d509613c904ca693149c9a4542382025072a10c049073d5076278921c9b7b36f43655419836a14942b1522fa45e19c2a0ac09d013e196aa03d3f72809500e08c82dca8030c5c1a053f98172020a9f9c57f07121682593c3590b41) (ReplayFast.packedGroup 6 0x533c3a4827f004a53447678ed128c20eec76583cd0a1a47ec76454d1804a35d2a67c0d701aa10e421b8ecf1d96423ca3054cb9da6501475f805101aa168ca6584330bd2168c7698ebb0336019c84f91d50ea61912a65c0d51d76066ca028ebf00a2427c0128023044e3b040e082fd2996086c76285f3025a3b2c735843323620814761840105de101aa65c067213e45cc913843729fd5016a8894caa1e716fc2e386a2a13f427ca67950d053e43cc84f80251afe094c1258ed31d8217142ff94052a6d533e84f823f2997008c0fe50f3a13e08fc01181fd213e43cc76982532a1943ce221909f047e43caa38c5531d9d427e75f824f1d8e09247608023213d17f621f85fd080149160d194f5058a3b1a8bcc3c10aae10c4a858e4f8eb254fa426cdf11cd6155c218950b1da20f34764942d0e661d640e8ce1d0fcd073e0cb8ebc839b0134218950b2a91007e4268d7f29be3b3c0e781d129ca3b342ab8ed3039a3b04013801f22f20ee4a2483c11d92393c2198ecb28b243942f98357299545e67698ec1013610ec1d68ecb0bde17cc8bc80631cd545e61e48c50909b009c1df94612a6e0eec7658ed308823b3c216884d1da136660cb9054909b0f441ea83cd1d9a39ac7648e690aae0d5c3f387d516a60fb40e385f31d81122e31881bf004e007c6bf85a30b0e3664154829d260a1b040fc84b70b923afc922825103ea39ac89387292a1650b4764859f079a21341d183b70a7e122c050809b084e19bc1454d998046023c6bf8d991d7204948bc86bf039136662d18d990b6251c403481c71d8151c6128804f0866542c0df808f22c646540fa82b11d8a3b1c12c91c48b63064c75e435f833e013ca8594cf06be1ca48be913d022a043c24e800f28e25344769435faa1635fca168ec906be015c1e083c91da23b342d885bb29ca0eeaa67c19f009e542c0018005021e44e483985c51da651c6219825322c551060288ec100d21ca43d8942b9d8e065475e522d840a51028d4c3c10ac2542c8d48ecf086254fa8d4cec90ac23b441ea91a91cd63b4c0188663299d46a62b0950b088609ac1ea85b51ae639ac05f8ec9285a1cbc3a294fd1ab253dc0de50e5aa163b2ca2c842f08b1405e221808f04b62e221eec4a100a201ac0cb84312a16023c12183dd202e391c0b294711d75392e056805688c3118476888898042491476185b71d7a02cc1b08ecb00d60d6476480250846516421795011d9a15841e1845911121f4c3d8951903223b1c87c8eba88c3359c2308d999d7e22162dd8ed088c311041db84bb1d7212cc24e8d670b46023c6bf84612a163b442d785b51da60944a978ec7007a018ca0d90e488c310cc76991f91da1047e1548336811f047c735808f0782025c76281391d9a52e41e18ec8823f023c1e0950b2a763afc04f83c9078a3b347648ed11ae62b0c91f85a30b6a12742588ecf1da63ae4aa082512a5e50ac76381a71d75023ea85953b1d7e023c2198431085e3b4c7678ecb035a06bc0d483611d723b1c75d82b1023e39ac304907f1da21cbca778229a85a3b2208fc08f085e3b2c2188ecf023e3b341e9948a823f54ec75f808f08623b3c0d78ec7035a3ae41588ebd0352392c2178ecb2a1615846cc91f50eba46a43ac86611c3a1182047c18f011e3b1c0d581a7035e3ae47258ecf023e3b3425081110eba1d847cd411f845254e2047d50b023e08a4735808f1d7a54ec75f8051031e093c4f08745110a3ae40d68ecf0ab6415433081bd2353025c04e8339067a0a3c7614885aa763afc028950b011e063c1279163232a0ac40fa80150e35023ea85953b1d7e027c0358067011e3b2c75d8361034a069c0d48eb91d8e3b3ca97849d09420edc1e98ecc8453542ca9d8ebf0452019c001800f1d7606940d38eb91d8e48b46cc42299da23af4a85953b1d7e027c8d48ed30b6a35cc764954b049e09241218ec71d823b0c0d782291d9e50b4a2c855b1109552e04f91a91da616d46b98ec92a1654ec75f8051031e55268b1917d285946a6a85953b1d7e01440c7809f04a2458c8be942d00ae3b24015800506b20f342cf83b7102e0e8424e91a91c8e12c475c550b816a3af208fc5a32a1639ac414811eaa7f116470ec40320a1047e75e953b1d7e027c1dc83bd1be20d6424e8ecb084601ac734811f1d72387476381a7035e3aec767850d1819542ea9f953b1d7e093c0f581e31d8e442ca85553f8b46027ca9f8ec92a8f35cc768553faa763afc028818f006250b4a9f872903ca44f43d88067001e3aec08781a51d7155161e88ed0aa8704e47665541887210d47698ecb06c247e2885d10b00b554fea9d8ebf00a2063c89d80671d7606940d3953ea0b7416c113553f9aae3b1aa85c1ab034e542c75c550daa1a3b1aa9ec52d093154ee04e915d21c554e6a808e6aaa6f110c1df553583560492a99c42f2a630d5c1f6482987aa3b42321ced30cc610cc05b85a3047e028424e83b110523ae4027819f2a5e3afc12e8ec10c86406aa97c19f009e0ac442b9163231e465400a81f490af003c008885690530ecc414552d9d72066475d86bf014235fc1d981c90052036ca95d07b1da154a615483392799549e24e8ebd09d63b3409e856109763b3c21881970a81549603080beaa4712ec767505588624152a90d1311d89547e2c1941aaa3b0f542dd8e2f0771)))) (q (q (ReplayFast.packedGroup 6 0x14c0ab88271d96004c1ef8df080271ccc3ac87310e3a1ca489e83c9040a090c05b808f087637c4a308d73093a3b248bc8ecf09763ae41148ec702ae0a0419c80130216356c08a410b8126045a009c0310e52449c39583c9040a090c05b804d1af635f412f82671d823b4c034860b08661ec4009810b0db908a675c819f1aad06761ac94ee8227065c7d040d5888a154a045c0db01ba43ca008c0d51d7216c406a8eb901160aac75f8ec505623b1c1148e6b033a044c2d182a9213e023c1628011238a3b0a008c0d51d7208a4735819d0226168c84f80c1004a02dc102801108861e0483f8111093a0edc1e0877b1c11004684f80b7033a044c2d182291cd608148d88ec101aa3ae404582b11d8e0aa41f887f30022019c19c832c87e3198c7694011816e1fcc1408011093e1e7a162c25904be3b0c76080b7040a46c2155c885022508a641480d5004a0074230806301360edc84084752a02130210dc4311d9d0676089843329f63b4a089c0d51d7216c408941578cc2198c41b8ed2822f00c4a85882708b638747654113804a044c1df80d502ae39aca85849d1d720304088811720fe10cc3978ed3285a3b24a778ed082af009408987ce822f009408983b907820efc24e80d51d72427c06081111c8e41fc001943e8227035475c909f018210b4220843b1d9e3b2c0d0806b2a16391ca8580d51d72013c21684411d9e068484f843b1d9601ac3d88729004a127425083bb1d9a0f2c1e98ec9285a39aa045c08b08823b3c06a8eb9085a0684a8580c1213e10ec765806b0e35022e012808b0772168c1db909f2a16055c76784ab1d9a1184735819d02260f24761875b20fe045c87f872f1d7e015c00381f4833b009404583b702ae3b3c2558ecd213e044c3ad907f21fe0f24397811f033a3afa0abd50b004a022c1dc85a3076e11d424e80d51d72427c0608d7f034210c48c7806710ae3aec75f80db21e5022e0ab907f0e5e08a4735808b1d7e045c761811f816e50b476494491da1045e011811704ae047a045c2291cd6055c83f872f0eb643fc1e0909f033a086c761808b022d08a60ab875d0eb20f041e783d31d7a3b24766856121ca46a47618117202e544a10dced1079a08a20cec205245a001c0f6415781aa3ae42d881568227035475c80c1093a044a0abc0d51d720304087411781aa3ae4027909f018200940ab825704b2095475f8ec71d82067c03481172a16458a0abc0d51d72427c0608025011e35fc0518b89014a39ac75e8193021e1c6c83f806700061cbc75d805701b603741e0952a823f10cc76985c503fd045e89c9195022e20ac33c40d5a13e03040128d7f01aa035c06c8ebb00ce047c0ce821b1da6096c133826104ca3b0c7638ec11d7e02dc17e80510556534476785fd1d96055c21a91228557086c9188ed28437036406b8d7f058a086c08f82ab1d86095c75f805101aa3aec0ce8067213e533c91385b329e239aa10dc0d51d76047c1558ec304b23b1c12a8ec105fa095c75f81c10142427c0129173043617a42f987ee8557047c05080d901ae00940118d7f05563afc87983bf02460802155c11f013200741f882051cd60aac76843f1816e047c1f88ecf087212b42a18e6a8f9f20a41dc4543813220a417d44ad833a014406a8ebb00ce427c8b1917d023e0284012811b00b60f041db43f1823e036406b802501420fc20cec11f0142035475d80d901ae00940ce8ecf07e335fc25d83bf058b41e4768411f9d7a12b4769843301aa3aec0c882c5023e3b2c2568ed3011e0fc405180a5280a3afc0288067213e00948ea87530c8a17a420042c5823e3b2c1f880d51d76019c06b909f004a168ca3083b91da2423c6b983d51d9e3b240e68e6a83371d2c2a1411f811e066c763811f02460cda08fc4ad1da610dc162808f07e2028c052819b1d8e501475f80d51d76427c01283bf0b46047ca3844ad811e066c76380d901ae00946bf89df095a1a8c19b81230f9d12b6047819b095a3b1a918cd7f01ae03646c849df87e2066c76380d901ae35fc6c8920e8fdf1004765411f80ce067408f87ee8f9f160ca9b42c5811e0fc4051819b1d8e501475f80d901ae00946bf8ed120f60f5473582051d863b141628347279912b6169833687e30fc4a028ebf2a1612b4760842d0136066c763805101aa3aec033909f088210ec2218ecf1d963b4c0ce850d0e9209fc3e795091cd6081476292311d850fc6a028ebf2a1612b476080d51d76110421d84431d9e3b2c769819d0a1a17cc1f889de895b066c76384ad1d8a0b14a7a44ad8876035475d94051d7e110c011822707e33b2c2168067213e01443a4827f0bd2372c1f8850d08823b3a1f8c42d004a00741f883ef06ae100c76483a1079a3b420cdd4cb0886532c06c80d71afe364401294cb0336542c06a8ebb280a3afc06b80d929ae197c028808f1afe17a4a7b86a30bfe12b2a7bc4bd0aa5066ea65950b01aa3aeca028ebf004a035c06c94d703361d9406080231afe3b3ca7b8ecb02ae0bf476082270bfe1a8c25f9536a9ef3aec20080510bd21804256c4ad1d81535e6bf94d11d9e10d476585fdaa6e17f4a6b54d1897654da0cdd4cb2a16035475d819b280a3afc028806701b2035c84f8d7f13c210c4767842f1d9612ec6c89460a997542c76994cb0236035475d8067213e066ca028ebf00a2) (q (ReplayFast.packedGroup 6 0x158400f8e6b0792159c01580a5009a023c08983b113722b84447810c8227279c59088a3021b07843d8408f80263af400884b11d9a158425d85671d9e00ac052801f1cd601342d1884d1d96044c0f181eb132d01668ec805880571fc439480131d7a004424e80a5003e39ac7688ec502623b341e485611c9650b426c802b1d9211e402fc59f102d0046a048011011e0494009809b003e35fc02f8ed3028a0b2c16094fb26d9042e26684d31791017e02f805980b23b0a02fc01f1cd63b341e48011011e049400980a5013635fc75e81450ac20b2c160951b26da3624394848b005200ac02b4059803e004c13580be8027055c0098441039e3b3a009c01f1cd6054408f8ebf040a055c02f8eb9033e3b1c04781a11d9e356476986631ca23b040c98013048602dc02c87290e62449c38e860b22e238b413e810d1d8a168c1879461105e36f476584231cd20bcc63a405f8026017c0a8811f1d7e090c00f8e6b040a004404781250552016439491270c1607b40f98ec1000e168ca30882f01463b2c7648261049a3b4a02cc013003e39ac0a8811f1d7e081405b805900b63b241e0927c8027007c7358151023e3afc10280b7011e07347638e511d82004c2d19171224e1ca408584b1108a3b32085c01f1cd6054408f8ebf040a023c0e68ec71ca23b0400985a322e2449c39480591d920ec40ab8eb903423b3c25980a3009654b2009c1cd1d8e055c00f8e6b02a2047c75f8205016e042c75c81a11d9e12ac76683c900b63b446b980128217017c08f8ebf02a202dc00f8e6b096212ec7668ecf0792155c42681171d961f5c22c810b1cd107360ab819f03460b120abc05f02a2047c75f8243003e39ac10280b702ae3b2401883c500b2077c3bd872900d6168c4008ecb1be2549ca304157839a3b0402f8151023e3afc121801f1cd6081405b804d011e0d640ab916300d63b2c21d8e5101463b1c130821b0b46190c3bd8229878214fa10dc06b1d9610ecaa34157839a3b040a8808f02ae086c1dc8e5101460edc76382610c85086e00f8e6b009a054405b811f1d7e090c21d8ecb040a11047678fa10f36110c769866305020ce40e68ec1011e086c6e18ec68437054408f8ebf048602dc00f8e6b009a10ec765820508823b3c7d0879b08863b4c33187d11d79073602f8151023e3afc121801f1cd6081405b804d00d246c480d91630b461d4c8be80591d920d640ab8df123223b2c76985f30cc619020abc01f1cd6054408f8ebf0782045a02cc031078a016202fc4311d9e054408f8ebf048602dc00f8e6b040a017c1148ec708663564769405f8022023c02f81250976086a08fc11f02ae097476082651da602840a880b7003e39ac76894490b763b246f882c91d95047e0ab823f04ba3b040348ed1003e39ac2dd81cd023e3b3a0f8c2a11c81055e76885bb0556023c0f84151803e39ac7618ed102a23afc2dd815682a33b0c04783dd02a210cc769825b014505467618151077e3b04124950b003e39ac02683f100d2458c8ca867905521d243b083dd1d8a004404780a304b23b1c1588eb9024a04c424e84bb1d9a3e6c76743f187ba3b0c047942b04b2028a1eec3bf1d82092400f8e6b1d8a542c7618151009a028421684410876110c7678ecb1da60f7492281a11d710f762f980690e921d8c31f866105150efe00f8e6b1d8a542c7618ed1009a023c70b83bf2a1e484c220843b088619841a38ec91d9e3b2c7698ebd1d8e0f140358251032a41521dfc25505150d7e83991d90b96517a126c3c528b2209c1ab80590c661ca43d783ec82a30544a87950b1da205441af8ed30b4609346f88ecb003e39ac76082c91d92101c6b942c98be610dc01883c528b20d5c3e594cd0b1a217a126c3c105923afc768815106be3b4c12883cd1d920efc126435f8cd6444a126c08f1c2e007c73580312a160b2475f8433014609641af415185923afc2d18ed1011e0544330866b05063b4c128824d01460efe220843b1d9e3b2c03581cc849b542c0478433003e39ac02680a31be211047658ecf00d6545476381a30e921d8c320824d0bd2141c760415185923afc2d18ed1003e39ac0a8828b1da6028411f825904aa3b046b98ec900620efc2f083b91be224541aa8ecb086e007c735950b078a4864a6643bf803e39ac1e0950b08660d7ea208e4b1d7907361e68ec9003e39ac0e781cc865b44b44fd42c98b46007c0ab8e6a858f435c0ff42c5aa463ae200fc01f1da10b0e0318e2f0e810806382949c803f007c76983d5111247e200fc4330c620b1476185b72a163af42d98eb903260f54762801f1d7e0804034806b00ce3b047658ebb0a7e37c424e85a310ae54bc76382a91b5d08061ea82c32a1610cc2d98eb9009e0b1476185b71d7a064c3188ec5003e3afc331855b0e3e100c10090511d9508061628ec30b663ae475e83dd2a85007e1ea8d7f0b7654747179239003e0d941de935f04010b1605e87f48587118476742ab803e1c4a08fc157088235fc76182ab077e127425d94df1d72047c394913d040207fc1548263022a067c76342ab85563b341e4950b004e0d541ac83611d923b2c217907d27ea3b04769866329990aaeaa28e2882af48ec76282a9058e0b0c16482bf1d720d7c7634117840a02dc406410b86b202dc22f8ed10cc653bc76940139d9200c41e484c3040a) (ReplayFast.packedGroup 6 0x16aa6bfc71923160c0235ac6b52871129638382850c56176433d446b8c0e05ac6f243db88ca1abc26985210d924264420883f0fc21fa4854919f094a11ac01b819301ce02d43a783da9afb175489f4d7b81fe0e4c24b4d6f8d5237126adc3810925355e27890b29aab147c0a593529a1339843654cc58a4e4b32653c4d5268d1fde35c87f6993b0c4c30d871490a70a4c4294b89862250925a8c3110e292b86382852f0ad5279e1b592f693bf175498d49978b9a0baa47ac61b267123ce68c814b12fd223e6a38d4f0c663532444c6110c3e28fa442c2e528ae217e07e90ce90b30c4c038852b207208f242bc6a70d523072426c57d01e221161c68de0905717d42d382610cb920a6034919a904f0124a55468da7e23fb2163c4650d1a3842131c2db05ba098c16347f38dfe1f3a3f8c2590516025c70d47a182960c020bac7a10ff21cfc40481750ac51fbe3f787f30fe229e44ca82f3104e20a42ea8a5490532a9c33084c321d21c0c14493671426079491b8fac904f13145424817862a0c02406c0f902891fce53c87f30fe12006371829310711fce2628a850fe61fee13c89948fe742bc52247f18aaa53623f7c4d114f11d5e01a83790eae01d23e8c2ed0f9f13b487447cb835a15423cfcc5718861334619479b869a23d23cbc70705f91e3e23286af21d919b60c981ba8ccf19b433386fc8f031c0c705477b8ef6230c18488c08ef70c3c18588f28ecf0c4c1888a388ecb0c4c1868a2a8eb7102475947499b120eda3a0c6e328951cc620084228e3b0c5c5da471b878e511c8c38e4a8e27216c882883a8dbb10d46d6418b808e010c0c546438e2a1a0c2c846419e0a40646b58eb68c7315142b3460b852e17f671c93a08b6f010404044f389e614cc2db84f7194516de27985b709ee13d462b45f39b120eea2dbc4f30a5a113c2a0c4f71a6513ce2798533193a14b469684f526b513ce279852d0a664fb42a08c830986138463b85b38d5e14f423487968a8314b429993ed07ca13d49ab44f38a5a14cc27985410b66184c98e8517098616dc62184df19e21abc97d852d06262a622dbc4f30a82130c27a8c3d09c21fec61945b389ea30522a0d31d0a66150498b84c30a66320c35285170b661cfc97d87a10d0214540a58b6a8b6714cc2d8c31314d1150698e848f0986113c309852d0a2e1504691857506e2456440c878f082a01c454c45418a5a1144698861325ee34a454c86ad0a2e0c4c97d44f38a6614b44b9893f12fa150429684f3130214cc49f896907ca25cc26f854388b6257a279c533127e14b44b984f30a83113c49544ad861e08f413a827113f9127e38282fc89174fec1f486a288c3009c10f822504c247c222dc4cd0ff50fc626992fa87d73a741e28fd087bb008c00e81da877f1b8c18692fa871718b43829036868f1894828948285fb1b946f942cb89fe1af436c42c98d96482410442c58c963552160c37723c50aae1cc91d285031a0c81f427f8df210aa13ec29705ca373a13dc29716a10976685824d8d5a34443588b1d0d5e339c10dc12109ce07bc0fc83b305ca07cc023803d028107ce01480ed22b907be14b82e5186107b67f88fc705fa3dd20f5c2970af62d420f1c5291241078629e8cfe83bf4fd430141cf88da52020e6c4e11ba106e618986212549055e1c58f1082a70e4424b869d1bc1054631882bc823f0dac2cb4113a7c20d4a086c30f25bd02fe6848ca71989023637c80598dee108202ac6e10d524f72015c43103461ec2004c4310156102428681530ece1d9413f873b07d6002403a401f816a35ba00ac6550cba10fc2fa401387ea00463148da4800f001c0898ebf048609441278ec31da63b1c7688ec5068e19ac1444007803e001c05f8012800f001c009809b08663b4c76885b50cd6414a003c015000e548475f40078056004475c8013014a007c735804d1af635f402c8ec3011a0ce400387290e5e1cc43a2871d1d7a09ec1408193037206f430d87b10a4a0c4c033908a800f00ac00980a5003e39ac02a810d0006001a046c02b002a023400380110b623ae2086c01300223ae40d08ecf014a007c735942d00b63b241e4923f1d99001e02c8ec30056004475c8013014a026c00f8e6b009a1ec48b1913b23661ca48ca8007093a016c0f783c10c7102360088eb90026029400f8e6b00d2019c0468ec11d76471c8864059805600540088eb90026029400f8e6b1d7a064c8868ec505520d1c02c806900ce540a02cc0111d72004c75e8193014a026c00f8e6b009a1ec489d8729000a00c44228e471d923b3424e8ac2805700540088eb90026029404d801f1cd601341028ec31da23b141a38ebd032600ac3d88729285a016476480051c8e12741ac88588057004475c8ebd032601a403395050055016600980a50136007c735942d00ae3b241e4859f00963b3440b84e1158500560088eb90026029404d801f1cd60134763819f00b23afc158801480b3043402c4117813207f2086c10d1d7e044e0098099231a3b42086c2a900223ae4763819f0026029404d801f1cd6013400aced100561ec48b1871b0e52465400a942d03ea3b242d18d728057004c0088eb9014a007c7358069001e3b04087921320fe3b24397942c80230044090802a811f156c2a0402b8056016475f402b80263af400884bb1d9e065c21884b11d9a))) (q (ReplayFast.packedGroup 6 0x1af46d747998a6a126a0a9c4f502a51236069848d1cd11c9e18b94390e4e4aca2e3ca6b14f6132453745bf8076018a0ffc4e70acd07f6296847683e71404099cc17200904b677c81731f1d045e3cc8ba8811700f40e2808b00c6045c04c88330d82457414b82e5024e479444290df1b11022e161808a817f019c545408b811602fc0999195025a07148f393f503fe48dc08082a31bba02740f980a12336463a096c03d0116071407683ab005103ae4fe8ab101bb09c460240d7a602159a05fc1350117171c09682ef025a07141e79131007a037406b946303fa4984050826502720bcc1d88f4f1e4a16fc1d5808b0052397c2a980bf080203ac6038bf3030e14dc6998f931f3e353459a8d1b062e0f945b54bf39b424a0c4c08d3306223e4c6a6929b29cd03ae07589811dc23b74a628f131a6524c635386a919991dee3578bf28b4b10bc204845923de01da164c06900ca01ac77740dd807a037410c408b875e022a06ec5a50d8e04b41e782c3054244c40ee8053225e4a0c6af92f70c1a1bcc37d8039031a3cb424d8f2507620eac879929f263a11dc79c80dd19b60b943bd8ee10592530a3bdc77b1262114c8e24f398a9211dc06e8edd23713cb609c812c9e4b0f3c01e8f2d0df63c92796c3cf007a15bc37b8f25a25e0862746c52d0935035e096913101ae04248f245a5825a44c406b810923ca1692396d02b093116960ee805307624cc439642c98d5e0b244d485a513911cb616489b28b4b275437183090c3241c22a5ccff17be09e44ed43e9a6be501a096c03d0a95035e0e2803d07d2049c096918d054e035c14b81fd28ae02741d9812487d30b0c0e283e923ce48dc83e81ff259e027474681332486056c1a58f531e723c942d2872c9d1b0fa42e3d15d246d16967968f53067a3d022a5c2a707564fea1f4c1c5079e47d48f291d9235200f40fe83b11e9e028404e85c507a6475402985c70b7e0eac1f491590aa604fc2b682f31e76152c7aa8e8d1e7a0cf42d251f5838a00f489883ab28ad47963608f58a3ab0b0c0f9c1c5007a4cec33a907323b20eac0f94f59852e49ea2d2cf590b4a3cf28c6d237024e45727adc16524953d5e188929a9c7338e44424f558aae5314a6184c91a653d3e81594549e7f14c40c3454b8a963d5c79f918d1eb53cee79d8f4f231a3d528e3d0070cc63f528e2c971117623ac35882c89c730d9c71c408b87560fa41d5808b005124c6496893d125e24c465951b992fa24fc4b9896907ca3e7a8d8c4c909a6275a8d4c2ef0695466e2a9856ca32b41941659236a31f3f648069005231b198c66d51878866198c22f4f5d818e47d2329c57d0ca620aa793c77f0b2933f63718ba299b7330c6978cfd098a336a10bc1c10492085a78ecf1d032206647934f1d9eba3c7273dd3f91d02064c73d510ba21604428bcc5db26f10b0e1ea951d0b76009c161809903fd45ce0d38d9a9e573cac48151718a7a30ca08bc11700c5456601d948881d703ac0c2513ba54614a4293893c9af3027404b81ab1af2475a896cd9b054d449e87a8184a1f343e40c25123a19e0cba889c0690482458a213c7050a5e19ec21380bb153d44360d4843d02c600949454a9f884e47942104a6794ce32443108a9e94cf187c30e8a66887f10fc8c1510589ea055a823c557208d43fe35386170e81358e18b8d6328f93c063538f00a1db185c5a847b5862e1ed485950e5871a357a0e6c46d039a138407783590925436666a861318c9405e8dc9016a1af2434269890687f310fc1fc50cb8666096494c509fa5122b5a329c6531b49017e025805e9e57427c48c4e8d9d1a04b479550c188da37fa402c525100942e66a789ff04f2301a859c3170601427e18b88f0a1333f3c3318ff2a11f528c29485211219416e5ae84d316c14156631860f18c9093e9bb8d4a8497093c1258fa69bdb1a5434d86a120b517be06b953482c3036c0b045418532138427a853f076e0284990869f0d2a1a6c350854128ee17ba5f9c6b1162d15065f984f109ea138427b80ef0d421504155c2ab27f516ce35b8b348a83130c2a08ded0b6630cc2278c768a8315046968cf109861a8423c84f309320dac47d93fb073651725f9c4e109ea0edc29f809b07764c84278905517e5422e3578ce681df03bc07f8028a0ab13dc27084c30d42426c008905523a60dac68b8ce71a1e23ec68d5055892203fc07d807f084539860c88e60a073186c9a64cc58c3a3312279c53509e51c6e018871aa037064c08a50178a424b5a5d4c61517513e8635694da9f3701a49954f9989de436276bc4052a6535ee27a8d7a8fef1c0c3fb42cb85da0b2a769c5d129913b46299939e9b0f18b46c34ecf814e51aa766c02d28fd3b2e21f8f989bb7137c6ed4ebb8c5a3aea6afc6271abd3b2631294829d8f1ab49724cb38d5232ca762c29f28153b0e31293fe9d83184496e4ebf83264302652c625194936062978d809d7b15549ba429d853a4c1275dc6ff21713ae61ac933c9d6714fc2134e6b887637c429f84a921e641eca0f4e69808e431a730c0a9295938be0cc947880b314bc02c856e9c5b069c728434986921bf270ec6932469385e0d18ed68be71a4434f86970be5382e2978e098c5e0e342104df38e0a4b026f1c52306ee134c6f14dd7820207326e7c4f51bad371693986ce9b5f13dc8654dad83ca) (q (ReplayFast.packedGroup 6 0x1254249838501dd0e66299846f205603bc1cc849a958f52e409e45858b9211042c24ab79856132460e4a518a3614845c2496b8a3a31b2491c6df196521663108858923b03848ae48e18a52146c4b14839a60215b214fc29f2805205e36f8d388f5b0cac051479fa74e14a44b5456986223c2a239c4732749137693d927312410e860898c5682631374860411395d6044c2b4813116b6238424c892b18961ac43528c250a520e848e186c9077e21043f08c3d0e3b119c916458f8b1e20021d0cc251256312c38e84c3099230cc09c839d182a0ddc1d0919505de18e49d481a71ee51c7638e831523291c7649586b124b21eac1d0830082731c1409c456995d604c4a5f8b5b12562ed41d090b30f5a210c60c43a1829630f209cc52f0add04c609c849902622bac35891e716b6312c61291c318861484364884114aa0c2c96f41318272044c09887070ad104c609c811315d61ac45ad8c4b184a0a4c09885310e0e1a948f382fd18a215d436488411072119c61e41398e3a044c57583a116b62ed409c8817216a1e7a40bc3090a6a1b3442087ab216e0c021d0caeb0226479c5ad8c4b184a2ed418483a12386310c366852110824b7c52a43a18a621c1418491e705fa3144308814f0a3630f209cc7050ad1044e62b811309322bac1d08b5b102e1c7409c84c3124624744208c1892471c74197811312462b8c08085e71df904e638e8aeb0d620e845ad88170d9221043d58301027224763d5830118aa24ac5da90ff02da36f21d0c11309322bac089881716b6041c29a871d123a130c24a8799074248e434c841f2556249e3859048923b1ac429a86c910821eac940830090af518c672481782262d6c1848499176904c626188528227315c4938113026224745ad817510ae479c6258aeb18aa30f48e1892b0c2e052c38c918b102e465248ecaeb0d62215c48e8c4a924f044c470cb5b061a24aa089cc570f4204c447082ef022524768f38c55184a30f436486170a364782470c8e1184a215c8f38c5523ea30f2470d1e7183a30d428d8a5122c9044e26180f9028a04fc28790f50225214e17780f91e591e865ad830b14a904e69488c34826304c438e94bf027205d4a5f871d10ae479c60c88410f561cdc429861711c22d5c61c87a1124d05d60ba8baf123923865738ab711c2491487f485390ae3074623923116a904e642b91e7184631246298ae916b230ec49481750c2e214a098c131098603e495591c282631c7419785e7158e127480a8ff1026204e409b8f971ea63ac478c80ad24653cb6298818721ea04fa60cc6cb0d622baa563c71d065e179c60c8ac7123e315c7f884c3297e1c7419784290ef61b2c42587a906860a9477ecf1902e6059c77e8f7922de367c09e4ac78bce3064a5f885712562ebc5288ac698331c741978c19202a305c07c92aa983303e47964a5194a251a4623491f923e24725d7c5290a3e3062563d1e70e6e21045d78c568e3b4a6438e8ac6a55714c46d192a5830e45bc951d0f502793cb60b2832f0a0215542988da3030e45bc87a8aeb0e3a3ac478c8f531f2e02b401781931e591c7694c871d166d4a665ad831715d5369629f8da4a51b362483d472da8ca1cb2945d3872479204629290868ef30b9493047698ed214522fcc8110ef217e293dc51f0a563032939c51d1235498608090cea48b238428f8adea47314d40c64e799cf210242028ef29cf33fd42088ef48eb71d6c20284111cf10e8629a8495093611bc1d0804503192ebea3386c895c731245d78dbd15c548d635087488ad314d46ab80fb09e215a48f58186923f24a4264891ea3c71abc843511981760212528c61f0c2e2942838c27117513e5630990709bc7084c47a4cc59bd21a0497d480b8a4e0ddc6f1867f0d0244648f147c7998a49620c4c4fd1f2901ee29b807b0311078e30f8611149d05d628d81e282e314dca28416b8a7a05c47d4880b0fbe05ac9c7417182e205d43e35231a3ce30d45d78a4d15c6146c18b8e62822f045c8d6522d9002163c8e7521384261efa8fac51b2519053e3589086822f045c40d414d829a053c89051ef80464aaa8f3c6e1187905461068150a3cb189433b51d58c5e417a8e2c62d20bd1e9e1c287a68207040c9fe51b98e0a19c273bc1f9278d1d6e3ad8e76a33711946b7519585de463e384834ea31b18bc17051598e120d4a88fc465100143ce3168dc0a1e301c411e50b184f2526a7e5c6f90ced3e7e31990389eab1ab430786331a113d3e37094289e830a9409e448789a643c42434de38c3a378a392c4c90e4a2fce2948bf29e7b0c248594f3b862e0d0a79cc19703753cb6a1981ba9e4f041c88f94849e4b1ae436b4f138e0a19da75cd1d11f5137b63088fca97e713248cf469b8a5a52d2279c30b061a236224cd0b105361a845f9810105de13cc24c804b00524d0c6cb44f385de040466d84f509e6433c85884e10bde36bc37c835289e7040485886a105360bbc5f984f31836126437c834e8a83167c2f344f399b6040485886a10d2a1a7c34d85411d721bec6f684f29b5f143c09d4cdb820242c4350849505de2fcc66d8dae9dbb012c6cb4ded8b4e17d413094769b5f1be41a9850f028935ee12f8dec96d32da45a7845316ad2da6227845516d12376500831311b9336e6bd945707023d3a5f9c29921612a2e2b98f2694d7) (ReplayFast.packedGroup 6 0x129a474caf111c63d3c47453ab86220c3c45f4909946a24245ec93a98c2a527a5b3cb67144d461e0b3925e85571a8415541138d8e044a405c4d3101544ce05b91868e4f1ab439345b38d5e16ca140c67d0501023e218808e9cef1b9489945878b0e39da0c4c531031124c62a381fe870f15fc1c345ef8d4a24c2166c2cd0bdd3b462378ed09cd70d847354d558dc63552321c6a70c854e9e21794cc837314ac0dc43f18a420fc2140c6e705014e8e0599518803f065c00f408f832e023a47dc4cf11f5377614b8ddc928b251426984cd12814e7e9cf8313061623fa9d0c30d117d4e7e513830d11a94e669c68a3306162cea486c76712194c5651a831312112d1e91a8a3f06162d1a91ac30f0612289a483ca330626241a482d235120a0c4c5185235861e0c444634913a46a28fc1898912a46b0c3c18888d48d271a4c91a5307a61e491c880d3071a05330e97d814f16210e061c0910096eb2bec29588f08e23330c5ba447b8d4a15d47a3847b0e212c96592852116112dd6918852117a62c2466a8a7523622dd296cd2d918661324612531392ee147c68752fd998214944a548e191c2333a96cc4cf09aa32c265fc9030a3e2e3258dd2fd0a32147c4b94aff95fe14a428d88e895ff2bfc28f88e491db23b428f8b1a85570a6407782aa96df09d4a09834094a329b45b792d9042629425b7ccbf04262dbc28c8b70997f4c4c6604c8797923c2c48449658f564dd478589029273321c4b2851d1271321e28f852b18f90e4e98a8cbf0a56321a1c0c393070203bc81594b0a71f1dec8434b138d4a1c5484387bb0cfe1abc3588591162522c628b84938926126c23780ee915b22b4458831313094e361878a78a70f03ec29a818691fb4e1c47e831314454e1e185830d11a12c8629a8b20a6f723f42928b8ea6ef149c781537599b22de45eb91bb14f14d7e1c894b3220203d607a846f20953e8e28d8fa2a6b706bc70d4b7f950246ec5bf535782864cf4a9a535394ea46ec5ba498d931a09d44d6534d89f63d8292cd25918f714ac63d53478e123602778cef11296149c49c4ef18a5214ac63146858d0a3bc267ccc730c2633e299ec145019a050a778cc650a5625326add02b09ea125427a8d5b01dd00267f58fef1ee20024778511f8aee447a78ccf1909a64e8a966c6990df92d161429524944b2d14187830914492d0e9d78b42a55b2fac2908bcc928f4b344a349cfa55a273a64ac6151929495e34f8299053643068a78de0970b13ac8604b21820e4e624a3cb85128d28f66119257121d244666984d31a51234e51e88d3061e244251ec311062628f2582cb2109a62c1299dd1bb17292bde5518af6a673478459547318e6205660218158a6630c4c5165173a2e6069c995c15b054d4c6e1858b40a60b2bec2938b0ca5df53142938afb178e0c5c5b552e59926149c66752dda7d6291296bcb2909a62c32849d3eb2126291255acab5061e0c245004ab5956a0c2c501522da45a2544293893ea45b14a42958c68960348b4580852511c94b36294852712694b0e18892c2a58b075ca2b52c3861e236a70bc61115592fde21c8e16911322249628bf6a583011c01452bb8c2a34e2948c6870b2132fe98a896e94e34e34538861519912efe5df8aed0a5623925dfc5290a4e238a3cfd3a70f3e32fa5b2c1b524052a8e310861315452bde64a8af714c22efc8d88b6497fb2ff430a8a3ca4e7130c931c1010a5a48749a1933298ff14b46eb4c458a6a041c9a19333092929365268a470c26293a526c6150c4230424b3d1e7188624aca4f8a5483c7078c5268615188924ee63f893b0a3a259a63fc52b0a3e31fa479c8f317413bbe10980711ddd2bc6295851f15e149664b1851d1269495e1898a3a98f7147c63d523989ae498a919ca5f0a462a3a5b1cb8f0a462d8a5a4cb4906120c3c5144b4994820c2c5a452319a562fc45928a9523622e4a662c48119891a162948527127512063428480a45b14a495d48ad861a0c2c45651f5899e135465451e197f634e45508b992363084c76f518ba3fa172275ec3b327f504de09b834e950f1b8c36f8a2694db3af4536851b150d0e1e1c394a6a1b307e416c5055a0aa186486c50b38086011c0c64aa5a1662a92398c845071a15fc39850ff872e529a860d46126da5354211809b00fd42ce307861b1545404e01288849f47149c63f4f7b8df61bdc2b74aa59a82185455249cba362272a244c4891329311e1d58c469e07134c2648c6c84ab3c0c7bd81691f45077e83e81de8443088412a92569f2f0e449934f798c92460a7a9c6e316f10476174832b023a0b5a5b6cb6d099a2dc2327c6c10c9e07ec2e44f2d8d5e32c278cccc7099a32c2085c10b17b213245e5414181a605024aad33f09a64d124a2c95512891cc62118731080e4bba0acc07f23d2056277ed44d01ea412a758c4990a01339639892c30845317e29e8d28989303b48254c4783ae221261dc2dd21c20b6a0e7c4e1039d30e602583b3073d30d6025884e98470c3c18888d0968728ec1858b42968b28f41858b44983b1874a1e4c19861a0c4c50a4baf804e00840ed4b858a56317a5accaa706162e6a0eac1d50be12d5e04b901296ab189432386708663024419849cfa75632fa4e5c9cb099a273a574c30f14412b9e9bd82a695c718b4213439986b24c821c2c5330732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294630a88c11196250623285ec8e23286c4648beb14dd1b160b688c88bdb1ac435285ec846b2d7c20a86b102161b2c42087930d8e250436288010e221ba43768a6d14a209d411a48018a6e03c48468e088d8b2504085841516be1ac436588410f561b7c36386a5253a421ca5086150d8a3b8c514880116fd1b1631780f1065e538c941838d108a495c2ec86c503b21a5c5c29014942f4a0c50b4bf3a62e421a5afc41502161b7c5af8bf317fb31e40a74bf38d621b2c42086a50c2a184c9a28a591432200623285ed9dbe17b44004b5fa53a042a459cc8d0dbe1ac4a1588b327d51056085841502022d7c882852d09e2126c1cb86b106d63d1ca0e86990dbe0e2c69b8ac718464c4c8434ac78a5a04049e98ac696bf1ac4080852d09e2126c1b58f47283a11c423786df20962ade5119259191a308c8434a238a5a13c4080818d0f67061c01c93d6882b04044a0873102161ac44a084151c2a1b7c3d990870c2a184c99f88c717d628623d9c10b12824ba420ac1010d621b2c42087b30f561b7c3638f27266a311429a8f971b720dac1cb80f1028e063464c8f3d00da2d7c55b84151cce0f9450f48d191a218549788a8f14462fae0da925e91a31b7c0a7937b0dbe1a948d88317151e20144684be58d621b7ca1592eb254e421a4a0c6b127164ce2157c6cb1082204c36f932706d63d1c98382ae923f1b1c4a084cf123d2f8e36f922d029d2f3e62e84cd18b1258635886cb1086210436f86a50c2652947a7814f0a4625825d5cbab09ae133c6364bab981613346074b69995a133c6104b63a50651847054b618c2649e259fcfa318ca147465c4af193ce467a55bcb6916c128d68fa8ab6942b49648828113099e255c28f8ce0935b26b467484d7185526b62678c4a921732142668c6e91672d8c8d89232855f32349f5410b8d6228540858b3f055e22cc36f86cb10824ffc48c8bd718323c2a484c51b121522ce2789262855f1ac4459810b167e230c21486c91082285415792f706d62f5c5ef87e117e62462157c6b108521b2442086df12320abc51a861515e10abe35886c9107e1fa442387830dbe26b4294890925f60abc4694909855e2ff2461c62b0e0a1764927922510720a1a459cb3f0c56042c2788101243a1a64700410b8216409c50a86df0d621a943648841108e20fc3c187e9167e22cc84789091c2a421c30a93ff118628cc39282af06d64bdc5fe49ad979e36b44d648b382022f8445986df1c2a330a459d3f50e630e5c768933323a5042e59f8a151756042c398908f0d621b2c423878310821b7c9f687c5121a22cc2d488d32506114c4824731a11e1ac436f873117b7385484347318bb24fd4941873097572cfc5d2c10109ea0e4424b91932665285650a85310dbe1ac43638bab167e2e9407c81871c562ef407893ff210e146c5f44bd9870e412a5dec0f90a62061c0c684fb027a00e4705856d03524582569c62d15c23734197910d00dd2b1e29884f10f322b4c5634bab942a1ac436588410ff2208c59f83e7174a2ef421480f917be21043fc87e10dda467c1b58bab0c5e14c40c3814708420f846d88be897571bb442087e1233e14c40c381470ff22eac81a8bc6977b14c49e184fb01f206340c38e2b027a00e4705928307c230149de915117c92e965eb83e78a6203ec2788dcf030e1e64715839b15a60f9a59fc6b10d9621046f68bfa942b2fd450a8bbd0d622e9436f8bd9167e0fc436380f127fd2f6650a8bbd0d622e9408586c701e22f26918845526a12cfe3638ba701e211545e94a15977a1ac45d2810b0d9221043528a1517962f642328b3f17764a0c5f6857710022d0259fcb3d0dbe3e5259ed31b147128565de86b1174a042c36488410dbe1a9459e928325ba2f5c1f8861517fa28d488f8a14967b1ac45d286df167a2cfc9fa83f0967f1b7c5e493e3176d2cf65d29399167a05941ed853d167e0c2c51b4b3d967a0c2c51a4bbd974a042ca164ba58d622e94813927f264e0dac40987f9248e2ef25d2d15b188a1ac436488410ff203ec8ad879906d640f45de8ba517d52ef69b78f97177a2fac5ed910f17c5456e27a8bf5174b14d4363942d01e21c2c5d283970c5e4b348ad542da8562fea5d8c39726692e965d2844f08aa2f0a5d2cbb1174950ae358938aa8533c0459540f5a9020e5c07a8f1096e72dcc53954019322504c9b8ca4926e20d025b7ca2716de2e724c8c99113f2269413a940096e7292418b8b72a84b27c430b89f89dbb3c9c76e540b84e22a024cfc2731469261e4d789ad130e267c9d4c30b07e148c65e98b4924613c9e793838927694ab695693ea91671b7c35288b3135e4ea44c354098c2a15a2a03c38927f536b62bb8dac930b0c241878984820b176407840f3820a03cc2c05405840a3f3a76ec1071dba3c9a8c3d1871e79500e2929164a7ff18543078a40a7fb147c28e893ea7f3115452e53f58c2a4fc63098a30a6774cec54c52318dbe2904918861507e14fb684394a10c2a290259dcb3b042628ca487ca3d11123c2c48753eb9686421a9f0c309061e286259cca3106162ce2662c6210a4e0dbc6624c6398c63d3c65b42af88ca1ac415753dd8c262be29e3c6df177e1cdc9d7c6150c26281250ece6722ca0c2450e52878a46053a914c311061e2322643c0b524512bc698a8c86855f15dc94385ab055e) (ReplayFast.packedGroup 6 0x1b2c42087ab0dbe18548dd88f7029d0aee0a9847b0d8e2002065c7ab062e3cf492f81910f561ac41498f3d0bda0aec065846710691b168b78e9288f722240a9810b0dbe1ac448788b31c2a52bc23d90870c22185453894eb11a111ee35886cb10821eac41f86df0f3e23dc14983171e7a46ec23d86c51b79243e487810b02a622cc44486b10d9621043d586df128e43f45a183f1171e46ec5474947821642d44d0490f8c224eb2444c153021652bc444890f27fe385436f86b1210e24264848bd6921f1ac40858153295e2224459908f1c2a1b7c8438615148922264448153021614dc07c890f09ce061c95586391c1610044988e54921f1b1c0a9888910024ffc08594af0dbe1ac44c386cb10821e4c487894707e228e45a08de317e1251e0858153295e1b1c44488010dbe1ac49ff89870d96211c3c18b490aba121c2d48bc925062ffa487ca3317a64e6459d88f49113042c0a98889295e1b7c35886cb108243f44878bcc9113054c085853701f222244a0c187126224361ee81629113042c0a994af0dbe1ac487e8889255924262948908918b366c99548b389ce04e20a9c10b02a6233c46288b319321b7c3588bda919f139c29880f91b46232e0c38039254523160a9810b18fe231470a8dab0dbe4c5c0a748c58e0a139c9e848b398fe48b211ed1ad199d05b6a5b80f082a7042c36f823d02a605b445989551266053a459c8b309ae4cfc0a785171bad22ce0808dd70a2e053c6468ddb149905b6358816d06220c3c36588cf1082135c2698813118a48a40808ddb235a308a0b6c90d09ae134ca5f890708da0404a2a8ddb06d63d1c51e4153847a042c35890b50aba054c36588410f5605b44a088cb116629724a0ca6f23762dc20b6c6b10d9621043d584d302da295c459d1bb20b5054e11e810b216a157435881528abb4e642698487967a0c24574416d8dbe184c94341538dbe1b2c0a9884109a64fbc0b6423d82161b7c358855d047a38542438933262e4bea243c6df0d6213840808dd71bb21bec37c851712c22f9497d8615267e326446381b5243e167c954423d8aba042c36f90b5116608f45fe855d021642d4459823d128e1b3441f87a5093a185499f9345193228644c5829328fa250457b89e7090d251e36f86131196053c2918a6f23622dc211ec6c706120c3c9f089851442114c11e8b4892831b3442087ab0c2a4d1450c83171e7a497c2f68f0f08ce45da465c6df0c26149c0a7455d8dbe1ac49fa855d25da385497d455da7ea042c36f86b1216a1b24420855d25f605b45db85231795157635886df021642d49fa942d130e1b2442387830d8e2ce411e8b490b5228941d8845126a108f607884eb0762176451281e5246e3ef20b6c6a50e6e0fc42938bba82a71b7c5e58bb70c26148c843410b821605b42618153047a157407a8b6325b122c607c8da3030e38ac5de94928abb042c0b681530d621b2c42086df0aba22c415788cb099211f44ab940914f911f636f86111e8e11f484348cb821605b40a9855d199e1ac4085816d02a615745388f769163042c0b68153047a157426186b10d9621043c980f91b4604e40368d37095a1c4653c84c91509157611e84c30dbe1ac4080921d02ae3c4434c836b1e8e2b1c6118a15029e0e2c69b423d89861ac4365884b0f5221043d586df047a03d42e3830f0c2a46ec4e5814f240615745b884c916f908f6358823d24e2273a20ac611207d08f626186b10202055c78892f91359054e0b6823d02a649cc20a86150c264d142648a58882b042c0b684c302a61ecc11e927317c60abe188830f24521324465415382da1ac408586cb10821eac36f81530b8e255418791bb029e4ddc5b64153847a05b426186b10dbe04046228e1512c22eac0eb839102a622c464c9086847b05b426186b102161b2c42086df191a08f415787b3082a1c4487e8946882b204c36f856908291ece29880f90f66368a157c6df02022adc29693de847b323435886cb108208f47bb82ae882b132420a892e9217333c2648cf4882b3d8c4ab423d8d623ddc11e42af8d4a466418894a5121508f635889ad055e273a0bcc95114f2337437486ed1b8e09d40bc823c82db250437486ed02da1054358810b0d96210436f89a10a52236c8d8896493431ac436588410f564dd24a0c16d082a1ac408586cb10821f843d586df1c2a053c30a937514a228b411a8a848e234d149149086846b461c854416d82da1054358810b0d9621043f087ab0dbe14c407c8187028e3cf411a8ad30e2218bc50e894113420f84a6a836b16f528760b680f9046a14c40c38da315a601b4358810b0d9621043c986e9143a146c2568a8c943b1ba411a816d01f214c40c38ad31b4601b420a86b102161b2c4208793095a29e24d0c6b10d9621043fc86df128236c45448e67151925063588ee3271a421a388d42b23c108d608586b10d9621043d5816d01f214c40c381471e7a38ac20a884b0f521b7c3638235177a03c464c87110dda268459f827925de0d02388c6b10d9621043f08a1d210e4e649f0934926a108d60b680f90a62061c0a384150d621b2c42087f92716324c6879035199d05b620a86b102161b2c42087ab046a38544a088f723623cf492f871102da148446749418d621b2c42086df210e18543888a5114da185453d8941144129b60da925f1459)) (q (ReplayFast.packedGroup 6 0x5ec3ca88430d9e0fc4365417b82f614845668a0d24262afa0bdca071592484c55d411f8216032c08f80cb0d9e21043c98813235a2b3c4cc8a0f20e22b0208fd2d7295e04048828b1080ef042c06586df0d8e047c15c8ab500ee166c9418b050d5a421c30a823480ef032c085811f156a0ae420186df0d8e1b3c8b288411092212c30a8a110ed61e8c3d48a07140621a44358a0d100222fc4c181b528320d141a18431034602dc13687b10e6a01dc500814b1415047e23e81cf01961b7c0bd81c10c22047a0bdc1cf01961b7c2234077836a05ec03b817c88fb073c08580cb0dbe52bc08091051622111e8b2861116550fc62cd86ad25062c121c9ca11210d042e065839302160fc406592d687e3032c0e786df07e1042e0e7810b01961b7c2238101275e421c8b2868109864e3c6ed8dd906d611f456c84d715e511f636f86a508fa23ac5068b1907ca06e223ec6a509ae411c56f44478dbe3e5c85a8b1107e34ebc8b2410b8196042c1c9d32d263d08d67868a0c82171b7c065810b046a459496b80cb046a1b7c0859165098604049c78dd906d650a211ac23501960aae9d58ad6846b073c06580f902161b7c8b292d722ca130c85a879906d62c4a0e7c0cb156907069638b02823f4b5c8b2410b8c22184c57a40cb8216047c0e082b901964ee20e0c10b0382047c06586b10d4a1b2c421893901f2073c37486ed2792318a085c0cb0d62042c365884b0f5208d4155891328010aae11a82ab038214bc358810b0d96212c3d488410f56032c07c8187028e3cf4556830f16dd08d608f82ab05721ac408586cb10961ea40e080cb0d8e20044598b6319560e4c4be8643046a504c52442358d621b2c42087e10f56269411a89d887271ac436588410fc21eac46a8a73144e08d453f42aba62e032c155891307e10aae358810b0d9621043f081c1023e032c36380f9119e073c3d984c309f603c464c82ab061e399c37091e7196e331463e42ab94c629cc53f9349149d073e76d83e68383047c06581c1039e0e4c15c823da5fa1484294896e839f032c0e08913023e1ac40e7810b0d96210442587ab0f520ae4155814f088e2e445498317047a0bfa223c6b10d96212c3d4847d088e134c4be81b52406497c4d2447d944e1e7c46a4447929629cc5b289d0884b14047da42b982021cc20e7c0cb0382244c35881cf0d96210442587ab0f520aac0a78b67267e0c5c17f8343068206d411688d485571ac4365884b0f521b8c54388ff172206d490189a4839f07040658a3f24ea244c3588be7210d070606586c7023e1ac45a381c1039e1b2c42587a9261e20044c89371062e289c5c8855f2405073e5f785210a462f445d88bc08383032c5a3811f0d8e1ac40e786cb10961ea40e088012801070635886cb10961ea441f87a510821eac98e814f16ce4cfc14983171e7a0bfc9db82b906860d042128241038206dc1168829088e298a0e7c0cb168e047c36386b1147e2f9c84392750c362004600411f81961ac4352810b0d96210442587ab0f52121c489811f12ea2a6c0e78b97062e0bfc3a0823d845a0d020e7c51f1a19047e065848705561ac408586cb1082204c23e823d0a2e047c3738529039d08f606584870479047e08084f1023e126a243c2ab0d62042c36588410f56032c29880f9030e051c79e8b9702161ac436588410f5603e41558531030e051c79e8da300da1e4c06585ec85571ac408586cb10961ea406582ab090e25d454d8d1f036a480c4f8423d92261ac411e448792261ac4365884108fa4c34853447d8c3e2ab2155c6b102161b2c42587a910821eac06580f9246a0aac5cb881715360c5c79e82ff0682051c11690870a2e061a155c0cb021603e435886cb10821eac23e85370556121c373852117224a0479e46e78d621b2c42587a90c872dcc4e844878196042c91a86b1047a1b9c24342ab81f211f429b86b10d9621043d5879310263b4415591cd0502121c374859706d6063424d806d1b72051c79e85ed944e452c4d244878d621b2c420810d155911f66469235261e0fc698e814e85771b2c42088431026190a11ec281210d073e065897c82f31f8438e415389921f1a085cc0301971ac436f810b02a622243658841057608f40e780cb02f20fc430785692586053c23dc51b12d10fc60858889057608f40a981cf019605e435886cb10821b7c4bf914d0ad105e635886cb10961ea442087930dbe48a47718179029d032e0858153047a073c15d86b111121b2c423872310821fe43d585370196139c07c8187028e3cf49558b7925064ef45c38b8b1f3e287a065c153021608f40e782bb0d62222436588410f56127436f89a10196183c1f886b10d96211c3c18309061e121c4c285a908aa285c51240cb82ca1ac4365883f0f4a21042f68615264a28a426980ca847b222415d8d37106a1ac436592c3047a210423d847d271520d60a9810b0a6e03e44a0810b11121ac43658841057642d469b87ab0dbe268494e83f187e24cea2f6c6b10d9621043d586df16924d4c1f88b9323762a5223dc6df0ad225da03bc0e500ed08f60a9810b0d621b2c4208813295e08f215dc6b111121b2c42587a902a6042c24e847b039e0aec70a88b30bda20d4a708dbd15321ac4365883f0f4a210436f84d307e206d406588c0906b23245378a1b0f3f06d479d45ed8d62) (q (ReplayFast.packedGroup 6 0xb72414cc170f770bbc80243e3826e51bc1f182ef0f76050c0a2933d008e20a48ca844705a6076c01381c903fa3d82414c2ef0f7604dca3781338d8e04ca3ddc13728de0bbc363850122b2465412c859b008e076c10c80270f760eea400d4570b0220043798b2690031b043a047c7a89a0a5c360812705b91eee0ed828b004e072c04d8e33283d1e7e04c8097017a0cdc8d44795a89a0a5c71a81271c391dae2dc873e8e830a5c39fcd8900511cc60a18d791aa51c9660d835b03ae0e8a38ec70321ed1bb661e91711885166e1538367859a04ea0a6c703029a43349ab414d8bc2075c0ec82590516515c012809723d2166c2ce85990b3e1c0c368814d222a0494701813b05461a8c29c836708451b9e1e28ee6800f00bc01680068cb3486462a46439d223a5a2f6c0ad0379126e75583c51ff50be680f86631fc907860f08d30826f126c2cd865918ae166c09b86e719bd04de1779159232a166c2f6864304d638fc8c6913b19be2604680813701c20be2321ccdf0c861b9e2638d008cb3126c2cd8c57093617b4261859b0c862604261859b232a0bbc8ac826b026e038409a8155231a44ec66f82f908a231d217cc46509061f9417c860f19462acc18990f08c87337c4c0852925b63b0469f4635842629da2f6cd4f0b370bbc8ac903109fa143c223449b8936315c9ae8d328abf113c64f449b85de1c0c24d87f70caa43dc2af934b200e3ab462183c727963ff22afc2ef0e06126c3fb86550abe183c22a92191c8a0d4c135866512ce20c22afc2ef0e0643dc3fb906718aa0bbc2af90590b3e17822afc4d1099632b224dc70305de121ca269443052e1af4095835305ba41cc4cb821883c3078468c44878e060bbc1f3420f878a3e1a0bbcc0302ee083a17ac25b0cb105de0bb8d4d09860bd417790c908fb45648ca845784b215b40d7833685eb34b424c90af19b2131467d41779a9a0bbc38190af05ea13fc4ef90cd0bb605dc8ac9195088e0964030828a82ef0bbc38186d70d2a0a9c86690af09321e044be823d246e3ed422b80e10caa352c0bb848308ca33ea0bbd1c70fca1e243c88e3b1c7a09ac8f48f8b26ae3bdc02981770416509439f4457960e27440f28cd0841f300c1078d4d098612641778703215e432487b8447042308446168c1f098a30fa223c2ef26ae4652108c21124ce131c6754211a4aa3302107c0e51a9904de8b991e902dd039607284f719b50396857870305de039489f9067226e1a54153813706a6096422340e58e060bbc07287f70bc2167c87b905918a1039662880e509fa352c11e90af08aa33ac6608d1f0c2e0dcc9b5926a81cb1b4438185cd029a0394628414d85de513414b81d7025604dc96782dc81cb13f4072896f08aa25ea072c5cd09fa0bbc23e82a7053648dc825850b06aa121c69588a7114a2cbc6a089f919aa2aa45ce84570892079478a8fa702c20394108820f1a2605347b2448788aa27a46928b23172207940b08f650296341223ec703026e0bbc1a982590b9a42bc223c28b07e3026c1de43e786a61fc41a743bf98d6147c49740d781ae45aa1c9c3970a6618bc9a1842b008601fc04d8401213508e64a8851f197908d6464852b14ad073e0e7852b0a3a23320e7c8c70a3e296a0e0c8b90a3622da0bec6af12d609720bdc8bb0a3e2772085d1fd2835032e5dd8377179501de03b80cb166101de065817d02f62bfc085823502f6145c03b81c109ce03e495291dc8217042c11a862f00ee0e3482f806d250605ec0e793371c160f8437480cb0d9621043c9882315a212b4509423582f6032c03b81c102fa233c5df417b8196073c0be86df046a05ec1558a11077d05ee0bd810b046a032c0e786df25064cdc155839282f708e406581cf02f608d40be86df05560efa11cc0cb039e05ec11a81c10dbe0aac84383b1266d08d603b81c109ce03e495581c100ee042c46780f90a62061c06581cf1422139c0be86df2506382c99b83e1210e1b2c11a88410ff2208c9de823915a10efe8b28b0d09aa2baa0e7c6c700ee042c0e0816d02fa032c35288b305564f1c42086df0d4a1b2c99b824d14262bec47892f707ca06e61b581b88383073c0be80cb15fe07020e7c1c10196073c28d8b1c839f070428b810b00ee22c426186cf10961ea4423872310821e4c0b283bf02fa15540658ac91612073c50343bf838205f4085807701961b1c46180f115fd07061f386df01960aac0e08a11271d07060658077021605f41f388c307e20efc0e08615117e2824392836b0a7e361a0e0c2ab0dbe111c0e08adc888f0aac49143bf95fa281c4728abb15b61abc30a84cf077d0fc615586df275e0fc46598acb11ce2bbc56e84d524f10fc636f8ac915fa2bb44728adb099e2d821f3c10b00ee1b7c06586c70a6222c426184fb01e2284455a916484730c3c50542359e462b220e7c6ed047209d481c8dc7068218dc31a80b5032a21ec41e41c189aa45920bec10b00ee1b7c065811f05560ae463f93af16ea4e3a0bdc60f27b9047e85a83e68217032c03b811f02f6042c57f851701f22502085c0cb1656047c2ba86e9021505ee28b86e90dda1a942788c7f0202126c1b5817b11da491c3dd88e9220a491447d8b0f0a3e239a0bdcc7f14463e64563411f8196073c94d8b2a82171dec81f4077823e01dc08580cb0d8e0ae45808801164a) (ReplayFast.packedGroup 6 0x44c4df401981220bbc38e82ef0122084400c8eb101f20bbc048944d054e143c14d834b2a6a04fa048c01907ce1c0c04843e787ce0064758870901210f9e00c83e385de20321afcc531826114c620409181f2024200cc49900310b3e3238ec910ae103a0f9d1e906a505de24d83a082671c0c792411d8a9204ca05fc3c907863a5200cc0bf023a02fc00c817705de07ca164c35928ad006605f81770bce17940a6801881cb103c15e85e2817f039416480bf01da03f400c8625059e192432383bc859f08f4902834d17b22142164c01901ca0bbc383862501220d4c02380ed0cd6411411e4249a40a08f20fed1e7116a26dc4c489b50d52216200ac0150c05053629f85b51b9504ce37690028253098410f40e585de04cc0728129029a4564414414d8266050c6cf933d01ca04a400c91e9208a05342be862717b207f20a6d045028a011c99e87310432201c0ed80270b1605341248cbb002a08f2124cf7b182e19047be8fa48267039409480190a0239dc8ac9045026615f431381fd9bd62452099c0e5025214043848091008e00640fe8132847b0d3430141fd8e12024402385830432076c01383e7029b1b04991412985d6121a072c0190dca0bbc072835323521c0c2f385e507c6075c1948e39043e2452072c2ef00321b9482280e50252179c2f2891503ae38e4398412985de1e043fb814c81cb411417780190dca03942f385e50a0224540eb87091c720f9a072c2ef0e061e04368814d0b9a21a41f3401981ca006408ec2ef0e0e43da00cc0e5003202fe383809185de166c1a74019854603b4023801905de0394383947b069e02443fe81430e6202fc8028c17023a483c2228566823b1ff460b8707293a3d8205fc2d3059e0a0c142811d0b921a5c05f411d8c9a35b205fc5870e7d0246048905701ca1c1c05f801901220804714856a8123039400c80ed05de1c1ca3d834f017e04741518047025214fc99085c101223622094c2010ce215ac315844103b6009c1db411d850a0a8c02391d920e60864168832b0c564bdc39284271b0a481c92e40bf81ca0bbc02380190a0244fc82b92af0265006617780e50e0e43dc17780e50e0e0d4c17780e50e0e006486782a7053620d41a7401981ca1c1c00c82ef22e60d3a00cc0e5054603b41af82ef0e0e0064095834f0e620b4c29f80911b12140a028c04703921a8c734857f03b500660728019008e1eec141912523d219ac11e82ef0cc20ce40a185010a7e15548e280510eb630445238b4f12363034109814b1d0901460288f89016210bc05f4051815a014404980bf88be1f5c8be8ecf292a3bca028c0ad0bda1dcc3bb917d0eb23b3c6b8845e8033039402387bb01da0d7c335866f047a14fc0488dc1003202fc02882ef0e0e0d3c0a187950a0102fea9a812880a308f4072866b06be011c3dd853f23d20a0c89282ef0cc20ce416481430a02155405f8051023a39ec124875b03fa3ab473a84330cb507f67388e8f086602ac38f411d8dce083c1e28e791fea3d147fe8f73086e3afa05fc423017e190c7448e731d061d6c3a840bf878a3ec200cd1e90a7e024415180ed008e0394141912505de1c1c330811d118a0064095834f05a636243a081c903fa305c82c4019855214fc164833905ba1b041de8143085a14042aa8019017e083c37383c51cf23d1475f8f728dcf0f1477940bf80a239ec12486e70cb639f474080ab017d1b9e73d8e711cde39b405a80be803300647448e731cfe3a0c0548f5c80333c743738019078a3e0200cc0a7005a17b43b9877722721d643e3860902d23cbc79a80191e651f1e7b48f6720c51eee2cf88068f2b47dc0d38ed91b81196e0549116849309241288e9a8a0741ac734423d81ca175c2e882ef047a365c01083ba85f33fbc7a482b11f6d08f607285d70ba2011c099c1db004e0eea072c0e505de04cc108c50f22b104ce072817702660844280823d02ee143c17d87950132026c6a4865b05f108f607281770bca0bbc04582fb0f8e1e7a0bbc2ef0e390396072823d02ed111e98892fa847b0bbc8ac9195088e0964195828b0136154c2b34177826605dc07282110f7505de072817705de179c2f287310266084428182971c6a118c9cf931d289a038411e8d4b1002335c771886a9003120c6b787910c362abc42491b714fd05de09983390d8e05da072c80105de03942809159232a0964145809b15850396261813301c92006400813318a221ee177849a90030bbc261813310021b1ca37850122b247a48ea8ef1193221ae98e939f25264bea434c2ef289a0a5ca2f812b05b90ff621583fc906b54d46d7480182660ce40bb476ba0320f1475b41378b721d22099c13702661dac3cac2ef0d8e07ce287915903e51dae09b946f02660bbc363850f01160bec87b85e50132025c8d486f10f2a0cda1f1c2ef22b246a42809356826704dc40083e305de1dac177813287c7200417783e30ed745648ca82590ace4c041454731a6ae1cc41a543e387c6075c09b86c70bca0bbc400933d03b205141518c170a061daa400c2ef026e1b1c2809159232a09641458801012e0cda400c3e305de04dc3638501232a166c076915904b20a2c41a81d90136075c40083bc8cb31964806483585de04dc3638501232a456412c828b012e386c17781370d8e14048ca85e50b3604ac15186c10b76)))) (q (q (ReplayFast.packedGroup 6 0x120439b48dd84f23d5246cd22d16f231a44a88cdd0dc60c3483448d586162ac2410c5a91425021604291891041234649f862111b5233e26a91ce919b2334998890288f711ec84348cd86160c3446d447d85de11f400c48c98032145c9a689329187189432385d32371230624c8076917f174c5aa48bb917a147c4f148b9857a372c10f80a123051bce0c3818d00861bca45ac2dd02564572459c52b07cd1df631585d9249d085e3be82168be337c48c885f0914f13846ec480586222012452c0ed258108de13982368ffb186c3fe45f98bf246b2444c04301050d4e9b280f905de0a6c1a9834f21f221ee02182908f6b0c243da4751a2ca1d44843486b91ba0c2c9d0486984e234823baca771506131454b414d8b9e05322d4d2890eea16a242bccf3199921461068ede906b187430b8af89053075c2c047f78fee264c31089c68383070428f85291399208688c86768b031604860481587225152406c971129e13144ae4801a0565072124c3dd04911ff61398d088fef186c30c898a8e8306343a081868fe34e0438a47c78d4e203a281cebd0a0503be1c480ee8f7701fc05d87308f3f0b143014643a9da190a3cac61f118d1e0667d84c919b11dae5b484c909aa30ba157c6c70b820abc26493148ecb2f7c2648bd688f719fc1f34239847214a423d475b8a224c2c2338ca88ea31ab43588b048e830114379473f8e7e186c30f8bf88e7f290430b8a3a8e634624789464399261884550459b8b36190c52146679f961082321c59b0ccd169e6f888250b4d1626795851f17d232fc18b8b1c89e7190c2c443e388ee13ca0eacdf103aa009c1f147218736501a38ec6170c3e235a379c6f3031900266d48f431ee2031c00446f38106025c0b1464386160c3c5a5463581424a3a2c4ca2b0612290a29cccd70c6a2dda230c5390c8634ea12bc58908c2095a373cb9517ea0c5c59443e38b120f8a300d3e11671089630082248cdf33749378cd8855f0abc18786678622236232cc6e11639190e30b861d193d18e60a78b2a89ef18a46b281290b4d0d7e810835e892b13dc24a86f90dad170691489068b370c4c18789168ad71b8c5d045398c32185c6484381a0560e02279c34d0c8e4f92243c6e510290ff63218eae87434fec23083a087cf1a9c39041d5877246446f880a103a9083e1078e8a87c7189476185a687431a7c12b93fa85eb48446874285843e0052141c30b173d095e1fb8d6484231a9c3548cca83fb1b8c5cc4145828a186c30c861714bd05160a28a9d0c42323a0a2c61d0c3e2992028d3370d9500660288019028a05de04581ee828b014401e879f00c5014602882ef003203e429c83e280a3051402882ef0032139ca2d414580a20bbc8ac8145050a0a0c028870905de00641a784e7028618e46b6414580a20bbc8ac87f1232a0146177815500a1024637a86f30dca01bc41083fc80a30064857801900a24d9c02881450031014617780910e0e01441a940fd89e61d94480405181fa0bbc0288df103fa0a9c8f4817683fb014404880fd0c5a1c1c24c9303008e37c421187bb0dcd05de392842280a302441778019076a428c6bc8daf01220bbc00c83b5214635e435f8047054601440ed85c10285024624c80fd05de02446f88177054e1a7c392842300861794a538d9682ef0bbc0238df102ee0d64962880682ef0bbc211808d03e50246177801907660244153829b0e4a412c2f38210812300640bb849905de011c1518487100e0a8c02385e70432076c9f481cb012253941f3417781fa0bbc0bb82a723d20a6c392842306c2412c2f383a10ad60f9a0bbc0fd02ee37c48f4842306b24cbc1dc417785de006415180470d7e01441ee91fd274a539425b814280a30a8c82780ed00a103f607e801926ce006407e8145852e510ca26939303de03b40e2802881fb006485780fd04d6095c1778499028a179491d8177054e41146f887250b36245499782f503fa179424d459b85de0a9c39285e5003208461d0853907cd07f60fe9221189a4504572417781fa051412b85e509320bbc00c8047054637c4076932f02ee1604a7290530b36372c32c414585de08440a2856b85de006429cc4b10275084600c82110af6011c15181d708e5084624c82570bce0e841ce887a82ef4cbc39840fd8932095c17780fd0bca48dc9f482111266479c4db89bf1372134c2b540fd80320bbc07e82a704ae12640bb81d91d7905de2f3839d02ed03f612b84990a720bbc07e85e5246e4fa433382a301da00642c089c129ca166a333c211012114e624c825705de006407680fd054647f49d28473209e07142f393e9012212a42cd4257803242bc177801904ae1b0ca2d936703d621a212bc70705de0d3c12b809f1c361c7212bc71d050a0a0c17780a31af236bc38e84990e0e006429c91111b82199c1d0839d0cde0f9c25784a901fa03b412b918b0e632ebc1dc47258096503a38ec7071b7502fe38e80bf040a0f0c752471d8e3a0f241e18e9e8e3b3f84750425784ae4602373c359104a0ee4338932e8cd70c4c03894108c9b151c2a290a28c870f1480746418b5e53922e0c1cb29c9166e42783e68ad726fc4dd89b5137a22b476345038dca160c239448783ae15ec239c9a308e600a2213cdf12322372a1f3c76b07860f2475a42118422113c22a89c6842327ac22889c48123) (q (ReplayFast.packedGroup 6 0x19d248acfe9078a3a8a3f8c7f10a1626b40788915068e178a4d6c50b0c4a26b403e9204935b1fc407849a5896641ea4d0c7050c95245632586f90fe203c4859920490574644338464b838e087c822850b0c96189433947f18fe2006437f81c72a1e087c285864b23c91fc604c90328cb3185c3f84653871a03c225ec9150ca640ca25ac38d0afa2114941862f1056026c32c91750845055e2778156839312d425e81c8933f1aec36c41df8b6a415a00ad07d002a077a4ccc42f080a1f9a4c9c09d1325265e4cb827904e628ca4cbca7504e22f4a4c9c097051d263e4c7899f17b914160508504890f14bc24349918c5e40da4c7c279281526364c6844f08a22a524c6d3f914c90f8e1f181ee8247433c02381d7024609ea4c5c5cd0da926264c48271218926264c7827513e5261e29b90f2930b2ecc49d8c1293074bec3718b4c927724a4529827110b115fe49d90ce81e70e4407985a082471a7434b857f0d864fdc0918028839b0734836497da3ae101c2a9497b8dca189c6d945ff841a40ea112d0430bfe08949bf49718bb60b2a4b7c61b21ce4d822f9c5f327961682327c2b30ba6193a4b5c655111e3f9a4b3c01907624d9a06bd36f01ad25963538c1c92c31b042079041289d253e3718a2c861b14ec186493b8d7a1bfc95a86d702560a7249bd0c9122713fc00c429d852e30ea0e6c46d053a0732486c6ff0bba1b52479c62901360fd454f48d9a50a23923cfcca306ee337a2afc91326f90d7e1af8d2f0abe314a210c533084119a67818bce8c0f059c30346498a7e3b222f8c6250f3d11ae688846b12f11576372951e87c7022ca2d42cf813a027c32f40d789de4c9c07d90b501ad05e62c182ce80f7236445f80770c521b940a78dcd117e01dc12b88d90c52053c2c6807b00fa481420785f080f722fc0a7807711b2095c36386290a6e1b942c6936f11e6412407c83a107ba4814124840f0c961924334933700f6028c0c381a907c613ac486855d259605e2486c32f18521b9c80a43e38dca0f8a1d1c03f074501f629b807d24d123ce29b807d24c923660a788d911e6159c29b858d01f2061c0d4890c91e7236427d858d117e01dc27884e7029e18a44799383100d24160d4855291e714fca6a48d9917e01dc31486e5029e1b1c49348bf8b1a053c45f88cf81f20bbc1a98d970df242ca45fc14f0b1a21aa45dc3d10b9121ae07c82ef2706365a32cc62907ea53522d8c5e7075e177a2c4c62d0e0e428214cc8cf192d0a0630f83e6829f0a0470a814f0d4e4d6414c85b10d621b2c420884b0f561ea432c86170b121cda32ccba111e63cf22d8c2811c2a053c59988f1163a185c28f847a8533053c1408ad70d620a622c4c8bb0b12476a14ccc0512322fa430b851f210d053e14080770532053c323840f0ba6411433a414f85024cdc36588411026053c3758e1311a5053e0a793370d96211c3c188411636196446c8aa7132a07947d0447d97fe48f4522414f8502053c2d8807685330a0403b814f117e103c14c847d1c2a08344358b1b0d9621043d5865905fe28b446cc61f214d196632c92df142511f61408e1505022f845f48a4510d61b8423e4299881e3b242c186470dca14bc3828ca5043e375414c8e6a917f053c14080770c520752140c281117e21ae33f867d0d62284c59488f110d6187c29283e6917f12644668281234e05e636588410d8e1a9c9ac908725be29e4a6c8a13145a05e454645b18a5e127a23ec61f210d0a060a79347003105ee0bd852525fd053e23e814f0b620a0448294ed127516c62c68c8d25d216c423d42818932163446c847d050224dc00c81450e0e22fa46cc47d11b212644a748d98dd64ae446c494fa66e11f40a78c8b29da42fc634493ba5d211ea467cd291016334a23ec61d029e4ba4466847a881b0dcc467414f88fa1034482828129da2bec49f814f0a3e320a49bcafb127e48b453486b10626421a46cca61062624da2d8c5b1127d103646c894f0c3a385423d893b16ea1ac4206494f91b201dc31286e51c0223649168e15129d2576135891691b3126430e895d12c21ac436588411026165c1bb88d892c32574358861d23be1b2c2ba88411026165c1bb896112724e7c23d4961a5720064372862511863804669495d8c3a2dd4435847a92ab0ddca1341538d5e054a472c37709091ee635287b70f72239439b440d881a3d424a7c61d08f523ee295847a901f040445342bb8d4a0aec33f867d101d1e760f4879c918f0dcc47d4235846a149c29488c68ca7189c32947a788de1e9a0b5c6e102d51da628f8768928f094c5fb430d861a35524a0c0b51b3124ce1ab93a68ca70284329492f89a6405a491c27310b1246e30e86171941236646c86b11619245e177915888f70a0423d491386ee0dc4612490f848e4f3a47dc4d51b91035e06b8da286df149c26a836f11f523ae4758a688247048c13148399072132482a45a581561692483c98d13a5240e93a93f1147d24062be86270bea3de415e48ff8dbe33ea47dc6a509022104364867d268112063f08480907320e4307861918e123de05090da81e71a740799484907341542648cf8851720e414541f783ee133426b8c3283ef07dc62148ed8a62454a0fbc4cf19e100560fb801491d7188430c8ab087af0f5c2b248e983ca334a473c6e31351239633e90288903) (ReplayFast.packedGroup 6 0x12e420b836886bb1cf422f8ee504563ec402281371f6a1c7c7498f7f0ac202ec7d68001064602946fe819d1c96394c39986610cc61d647dd8fb908b220dc201835d0b590676002888b1f761cf424e822b1f62117c7728f7f01761c7c74980010646029425d819d1e624fa40c9910a91170014001873d093a117c7728f7f01763eb4000824723961fb625d8f308fab01340ca93a313d51cf69808000845704dc7da871f1d26117c7728f7f0ac202ec7d6800106460daca4a872f0e661d143ac913313323eec7d983610456024c2f68339067a3ebc9e692170a7e35d42da83de88bf117c7bf45f9885e3eca22fc71f1d2600b400083231c961cac8bd873d1f6217e422f473d8e3e3a4c01683231c961cac8bd8097082221748e089f08e3f025c05c8ee51efe1c7c0b2817302d2280478a471f81723b9438f8fb1082204dc7da8f7f0ac20c8c052885d0e761cf43a2875908b2024c42d471f8002026c6fe8359079e0edc4d28fb88bf3100c20484afa8e63eca22fc0a5012e47044f88074826f000404d8dfd1f7212ac1e881371c4d000604d8dfd1f6e00042ab8fb51f720f4422f81370779117e1e884af09524a321bdc3d106c20edc25487ec80033edc000837b1f66117c77280bb0bf1117e7db800106f63ecc22f8e93017a17e67d6824704823eec1928fa688bf0dec7d984310646029422f85a59c9e1cca22fc3231d9d0dee218832308be1f5c3ea917d0f822d4c8bd837b1f5a02ec05e89f91dc90dee1918dfd048a091c1208faf1f763e9c1bd8ee50812071c38f8fb1033a012c2d28e930bf227cc7bf471fa3f62174286816528ea3d922fcc09b06b20f3c01483b9210216f406945a5a7ce3b321bdc0b91d263ee47dd8323033a3ec4018840506ae3b5c2fc837a88bf0c8c0528459081210147728fb101763eb4123806080033edc21880011dca02e405d8fad04563a4c7bf8323014a0fb602687d70fa645f400f800300ad08ae19180a508be44cc3308fbb1f7216d4a8b40019f6e10c419180a500ca0004798804f0342222a000c0011efd01867dd800d833a3ee2000c0651f6e10c419180990e3e127444687af003e0134000800d1d2602f47d680611f6610242d283ed045617a48928fa680c3013474980610a7d223619180a50e521f4c22c841108123ec47d9853f079e51ac749471f9f6e065c03284310646029438f888b8f621f4c32084588e3f0c8c0268e9300c2222c44684b10acd0c8e04d8dfd07820c8c7da83c907863a4c7d88fb9017a02e41ac819d1f5a3b947bf83b71f76198c2b08247140e3edc4a3819720f61c7c25b804f1e61281e1918fb507923a4c05e8fad1f720f0c7d8819d1f76091c21983c101360d641db849d1efe158405c8ee500ca029404b8d951e62013c0c98a0f107a27c65018f14928f0c8c7da83c31f620f24749803f06b24fdc7bf8561017a159c19b834b0dce3eba191c3231f711c7e2188065014a1c7c320c403081241447d943238782026c320819d03be16d47d884b1095627c46f88f311f6e02f405c8fb31cf23ba40278fad1dca3dfc50387350f5e007c76b82410bd20c8c7d34641814a026c6fe8fbb14163edc5068fb11ae60d6456185a30c8212742588f310342251c7d680bb1dca3dfc2ad8a0f1e2a012475e4a0f82e63584a174337812e02649fb8336928f013c7db8fbb014a025c04c826b0cc6283c772804527ee3dfc19b834b1f5e4a5c4a34a0f9f76198c1238fb7009e10cc052809b00ca45fc4a387531f5e18fc2f48d7b0802450a506ca0b1f6e10cc05283c51d2602f405c8fad1dca3dfc3318411140e156c9df4a0b88660f04052923f29163ec47d983c500d6101474980bd017204bc7bf8fad1dca3cc45038247009e064c8b64a09825e3cc2503d1c1026a3c52501c16502d228060ad8f6493f33b3c74949f3a3823c524f8ce93078a35cc7d849eb8fa61dbc0578561037a09e490a49e98dca41d442649e78dfe44a24eed2d124792766139928a93a7451491e49d185e235f400c49cd8d7a0b9c36a914721991b4e35c86d293970f248cb40099e120022198c06f066244c40aa49c78a5a4b8a4e2c5d9109a24046af49bd9c4a5232079c5d901e5141e17181c70a0e42441a549bb88a229a24dcc56d00311a7681690010b4a3be206fc69d0d3e037a4dbc3591abd26d60b48ef893634aec55049ad80320cba4d0c01900ed267e276899e892b0404350849493171c0481749898c364d82225c12b0895251635c85e092630bcc88e480d85e649823f8c6b913151ace2bd85cd0d724c8c15990e2882b30cc3598c4f1896314462b857308291e662e891f2893f14c424f46a18d4242ea3a0c98917f226c41398a3a8df71b2c3568c4e800f001c02b4675928a20322aec0ad00b509fe37b827e88e30c3c973426184c2490c162438f8a6a4ec43cc84710e810b1645f807684c30b141a386471d9218941fb8961071e174c130438f9b7e1572162c07b068d09862368da484431c1411082fd0a15088637d89a10bb2174c03e850b175e1c1411092b1208a549433b82c5126254da112cea90a1a3a1a110c1c70c5a0884902838f0086108c21583250df2411433b407d838e1fc4112862d00fa4814110c8450bb215f411042258a1618941129205008e00740e3821f208a1bcc1308fca85eb0bd467a42258fe217640e39045044a))) (q (ReplayFast.packedGroup 6 0x1dcc07b4041811e37f4030805900823ec4024849106b208ac403942101a214bc3178eb3295215ec4d1404180b204d47498041086210bc7db948b1f650186000802d21d5016627d808e808300b4047855501b6525431d87e6805b00b477280010082020c0498fb1005a3b947bf81811eca0644047855502ca02d40dd877322fa525474987770eb21dbc6fe8403071601847da856700b20f0c22c84331f762af47658faf1f4e02542f4908c80c3024c7d8802d1dca3dfc0c08f650322023c2aa8165016a06ec3b9917d292a0182049c0010126541c7494093805a3b947bf81811eca0644047855502ca02d40dd87770eb21dcc8be8531000237f402980930aba200c6e68de7021621ec9f483cd0a81042e20184170bf21162049c3c91f723ed4248805e805b023c0b2855501263ec40858e931efe00b41e083c906b23ed49da8826805b029c767802d0e5e3edc3a28f38822b3a4c1e484b11f69042e04780931f62000409a8567079e36540e94093812602a47bf409381263ed409a81651ad63a4a049c1431e62024c08a8f65011e15541e38ecf0e5e1d1407bce611efd024e7bf81431e62033401a8165011e15546fe8093080601d439d87450376065c0ca8fb71f5e12ec22094f3059a0b4c07b936d1b1247ac08540939efe00d40b2808f0aaa000420880750e6a1cec3d787450376024c0cb81951f6e3ebc22090511c5a35647d991432a61050e0b281430e7621720a1c165011e15543a2866d1efd04de76780a71ad102e611f80a2805b02d40168ecf0e5645ec03a8e5b080612ba047c08f1f6202e4064c3cd1f71016e0cb80b50fae1f641f6917d0e8a3b3c02d85ed1dca09b40b0408f826e3ed405c83c102863edc2ab84311efe023c79881271d26525438d873302ca1d6406d87e6811f10c42ab84a1011e02d43a587610fb21ddc22c80c90cd9050e0a190831e6105868f48fac828702e40a18e9307aa3ee20a1c109026e014c0a141378172034e1e88fb88193059406d40b99efe02e406982410191034e0698fb101b7000420185b708223b92064c13702563cc406484ed1866034c7d8849d01b6040409b849d026a3a4c0698fb1006202b402b872b0e861ca405c84c3259603841bc846509061f7c3f4853f1f66060c7b281610dda12742618dfd1f6e50dc7148ced0d56364483c858483071ebc89e86090dba1adca1b40b9826e04d474980c901a63ec40b280b91ad63b9205cc0b902ca00046fe818103063d9411380670322315409a80b500023a4c0268031292a50d4394872f06721d140dd844d0f6208fc137828f1f59089e8aa8dee819304dc0698fb10202140409a8f7f1d2603243308241006202b402b87330eb212ac3ee8fb68193034c7d88137020204d474980311efe02b40958f310a02127426192cb01c2090402b87290e5644f43a1901b0f9a005c06482270b1a468c1be840309061e4442486cd06bd090609b80d301723ec2113c5e71f7104de080813723863ed209bc2270a921b1c7da80d31f6212741e181371d265254397874709b615847bf42278d8e00047db8227048216fc74942419f6a3edc24e80d31f6200c41e38f7f0ab2397472542279f6a034c7d882271d260f1c376422781a63ec40938f3109420f0c619421f8c56175c95794bb0dfe11143f8922e81a701240808dfd100e0d641cf8403043e3d94115802301a2033479882270af6268c06986b9182e1092113c3591be20eec1dc8d67104a109c7d9849d014210b47db8e2f0a1a1d545a983ef044e450a115c0491b6e201a10fc1010092201c0678db683a752e40a1419f893a12841db84411f6d04de00085be822b049c74940db86ae14fc7d940b9878a018609a8e92800710443ab400180c23b9405c8e9301763eb40018fb71efe0c8c05280db00023e9a06dc04d032e156c218806904823e6c88989410e8a45f40de82790ab90006000809901b501860018fb71efe065c2ad84310646029408a84590fb21d140dd80611e2a3dfc04b8a02822b104408a8fb080c3000c7db8f7f0ab610c419180a5006605cc0308fb1022a4e4403a41158136100c20491831f65036e0e9821e80c310449c8885c80074c04000849d00063ec40308e93292a1ca4397913d0e8a12ac25d8fb51e6204547178faf1eca067c06d8f7f0ac23d6c928406180063ec424e8001014a025c05c8ee51efe12ac25d8fb51e6215840c98a0f1e2a018439c873b22721d14717866d1eca05946cd406190ba05940b492011ec9000e001843300c1000e1158003026e000401f8359066d04de0018e930fda3dfc2b08315093a0c8c0528df91bf6064c08a875d227241fc3ac875f0ee61cbc90a845909b206f442d855d0c32149c5c441159efe064c24e8323014a406c3e682a9000a0cbc19c813680073dfc7d781151d2602f41a58003045712ac7da4003822a3a4c05e8fad067a09140ca80031dca0c8c2b080650cb654944414115832a000c7728065093a0c8c052804d005a12ac7da8561026e392c394872f227a1ec43a2831d1cc2494408a8f6502ca06766cf8f3080070c8c05280b901763a4c7d68f7f067a06542558fb506fe04dc00187d4826f15849158e4a80030c8c0528001026e3ed438f8e9308be3b9405d8fad1efe15841158fb10e7a0da40ce835d1c963ebc397833d032a51b21b4cdfd086610bc7dd8fb30966) (q (ReplayFast.packedGroup 6 0x3eb419e832680eb06540018fb300d61ec43b7885a80b7013402d4059802e3edc01f801f1f5e094c0ca80031f6601ac0168f1500b23a4c026802f015a016e8778e4a80b301647d880171f6e00b4019c3cf0065016600f8faf04a6065400b8fb500063ecc035802d1e2a11fc0208e9300b2013c0058f3100ea3b9402d8081880a000c7d98357005a3c5401b83790f860ab4074816502ce367c7b24075881623e202cc0031f6601ac00b8fb5003e3ebc0ca825300823a4c0168f1500b2016c77280a90816525c913405b878245ba02cc0171f6a007c7d780b500063ecc035819504a601047498357005a3c5423f803722c61f041bc8403081600e47724041809a0f1c05690ef00b1007e00b8fb51f6e000c7d9802d1e2a000402b80b50ac23b946ac8fbb003e3a4c01780490792392c7298fb10e66198c3ac8fad021621ea00fc0571dca005c7da8561016a3edc01f80011ab23eec0d780031f66110400f80a31ca208fc12c8fa71f5a44cc33187db12661d4c7d8863f06b20f3c6a8403f9f6a00b41e083c31f6200ce6ca813e802f005c7db401f8006000455e81af1ca2450a00bc0d3005a12ac91f8441076e0d8c00b953d0081005e2558441076e0084016800100c61f2c09d400f8ba2279a001c02d1e2a3dfc00780031dc9003e7bf803f1f6e065c8288f7f007e3edc2ad8431002e02d420d84190806003c6fe803302ca06f419c805b003e1f4c22e866109ce13b4190405ba0a23dfc01f8fb70ab610c405a8403001e08a429f845907a6016c749403f9efe02d400784ab235e00fa019cf7f016a3edc00b855b0375005e00b8fb1001e1dcc3b7917d003e525474983d30a7d007e007913d095603dc7db400f805a3c540078f65018a01d47728fb5003e105c7d880331d2602c43a681671efd00ce00087f51f71007e03a8ee50086005c7d880751dca000404081651efe00b478a8fb5001e3d9406281910e25005e03a80db1dc9003e016800f1f6e06a400b81652259005e7da80751dca003c7db843d230a3ec40168f1508fe00dc87a8f311efe1584643400f80ea3b947da83e1005a3c542ab8033012a3dfc0cb80b503761dcc89c82231e6206940078fb1082e00e2007c0b50aae065c0dd87730e9e1dbc1f0802d1e2a000441d800b001e005c05c801e812b01d477283e100663ed42ab8431005a3c540b28da10806105c7d883c3012a11643eb91390446067204ac0751dca059405b816080673a4c058803280eb00b478a80031efd015e0168f15000705cc001403f88820d8420085e920a2100c0168f150a7e0f042a9808f035206bc3b787771eca3dfc7d7875902ce02547d3832508b210cc7dd40339f6a3ecc0168f151d2600bc1e485570862169402b401788763eca001c02d1e2a000c0618f31018a3d9403691271b3d000e001802d1e2a00cc00b80cd007e3a4c9118ece807f01d40014017802e000c0168f1500663ed47d98409007e3a4c03ac0012a0d00fe1e48136802f02ac0168f150066005c749803f1f6643ec72d403f81a2000a00bc0031efe04bc7988193005a3c5491f803f1f6e04442ad8fb3081246fa001c02d1e2a00cc7d88d6b10ba3a4c39c874f00060f0c00b40039f62217439c874f1ad63a4c0168f150066000c00bcfb501ce00b478a80c31411000e42e87390e9e02ac23f883b002e000a01fc0ab005a3c5401983d3095612c47db8f3101ee030c3aa917b2206217403a80e91f62100c23c803f109d03460688111879614fa07bc02d1e2a127425894991e61036e000841722d503461e5835b093a00b478a80cd291612c47db8f3103420d443aa907f22f61cbc7678e93007e3dfc270870d238103361e0800101b6033406840db9f6e41441e0853f093a000420184171dca036c79894b90229036e0168f1503420d443aa917b23823dfa066c3c129160f247da40c1897614fa053c0b30bd5024e28783a680833ee402f8040811f00b478a81ad03523cc47bf8f6502ce19b2020c555005a3c547d88041011e063c0498e93292a02c43978745014e10c47db81a91efe3d940b381ba814f3a4ca4a87330eb2155402481d11f65024e0c78fb10aaa00b478a83d30a7e3ecc035842f080a3dfc09780b5237e3cc4772804f23560594336883d0ee21ddc5a987591dae11742f486370cc250547dd408f80823ec42aa8f7f0126023c749409387a614fc5048fb11f661014217806b016a15540168f150002013c0c991bf1dca46ac0b2866d107a1dc43bb823f16a61d640518ed708ba110c31b8fba811f01247d984fb0a7d0126a4a863b133101060168f151f623ed40208f3101863dfc2b3819308821c4c0b389051ec901062b38441035a154a016c001005a01247d880411e62033406d81271d26024c8758ee480c31a544c5404180823d940cc8f7f00923ec4016808f0aaa000406d80b521d63b9401a81691a0d010603080410ace023a030c02d240101660188e4a809301640248e9280b3018477280590c82024e0208fb507923b3c39987590e5e1d14053802d011e155422c84311f6e492c07b8f6480930124000833a80b30d640208fb50002030406680cf1e623d940cc80591dca03240cf81110eba1d6404980d1a9723a4a049c02d000216dc0208fb5011e155405883c9021501661ac80c9019a3cc40678f65033203040208fb5011e15540cf81112272) (ReplayFast.packedGroup 6 0x13b47f640f385e63c9a06ad24300f500ce31580d525ee1acc1c4803281d30b9c2bf40e782962e5206fc6c11d92191c2c186e51da615342e886ff1d761b5415f8e6a81b7172c0bc40d58ba20e1c35940d3a152331a068c6130bf503363658841108e1e4c39180c98f7e054481c40c5870644ba061c0f100fa271205fcf1b1fca3ef475b8f05202a3e940b983d8811b02344c840bba46e012205cc5d921c902d63818913263102c637f85d10c4a191c76994c70ce502b6179849481570dcc54540a98c5603ca04ac57d286102061c88080810f04a445c40858bb63a62040c5cf1abd01d62e686d280b7175c0824045808a016c04085670b960214273807507790206054808500b601140ff81de80eb028404d8019050d016e0558085010e0204278805b0c561a3c34a8dd31c6a01d438280b1231202546ae867a810302ac278805b09fa01d427380850c56021c34885a1012a01dc64085c31a2a0dac26180f10b362aac0404095810a0062043c087220e02ac278805b010a18ac05685a1212a021c5dc8deb00de07c2043c62b015a016c05584f1010a37ac6e984e7012a021c03786a3054604ec02d862b0b42425438282970cf635e409240878c5602b42d0805b015613c40429109073e37ac6e984e709fa0254078808706621a8c8308366815b021434b80190c5615ec03a87050cf61bf480e8200815701142b34095812a021431587050a1e19ea051cf75136a3e3a04ac08500ea18ac2e582fb0a1e1cc2042c0450ad902066f48cde808b01d404080450c561c144be80850b9602541678676812b035433b4085808a02044be80948103032402293011ab21c148e44045808a19340514045815a01d402d9363008a02ac80e85470a8a18ac382922f0102041404280b9017614249b1859f0b3202d472c90d319463bec80840bb8bb2143a055c05b0c561c1403a9363008a151491785d90e620bec2a2805b00ea4d8c02287050c5619dc040922f020a02142ec85470b32167c32f826526c6437490780b500ee434c05589ff23f212ac79083fd054202fa022c6bf25ee15ec2e5854700b618ac382906f0cf602ec02283b118723b6c9f9848c815b02b402d80d10a8a151c31880b9018a4abc06180f122320334382862b0ce2172c03a93631ace35cc0128f211cf20574151816f1279034631887050c5619c42e580c31c4d033631880ad0e0a18ac33885cb0186389c382862b0ce2030c28785cb1572139c7a040c981860062062c6310186016c03a93630c561c1403781af0032432a05cc0c300b601d49b180b910f6143c19840c38c5617648dc40b980ea0064203807723ae02c42cc80b584f6154a058c7050c5619c2056c7050c6218ac33b405b95c2016c96a82f3043d016e0b68ae10a5e01d4315870507e647a402d867a80eb1c142438074815726fc8f38c1314a624a45d9807104e2362c49d40a98c563c4a051c77d00310256315924e80eb15f431590d100ea17648dc843f1bc101d6315870500ea0752047d4051d4502062eb84e480eb32bc79b405b8c5a167c2e5939700861eea02ccc071a6606d44c0405795f6114c599404f836e02dc1a2404d87260e5c317853309e203fc3d3842b00fe4a54210404983ca0002022c5cb25ee0cc41e78092807f1af49a7403d9d5a08147ed4037a46e0002019cc35237900be9928a930c3634aa001c3b100060554091402da8364602001c003003f0ea4825400d85de002a001c3cf000600f4005c0250046515a001c4eb05ca046c23a800d09820eb46af802500460ec401e800b0c5637849178705054a000c0d8401793aa23a4586400b8762357c74c800a801b357c1d88e990d224694005c2ef00ee0a2485c896a800706a406f802880033dfc02b8ee5003e3ec40008003080645aa001c0571dca005c001804d0d89000e005855b016a000c7d98435032e01ac0168f15001a458c41e913902ca059c7b2801f1f6202d40018fb3001610d40cb806b005a3c546cf8f310186391c111849d1f6a2b0c04f815e801b015c772801f1f62011400b800b0ab602d40018fb3086a065c000823f001a3cc40178fbb048e3eb401b92490cc2059422e939b037500be1ac882508864c8435f85bd1ada12dc245400d847e002c2ad80b5032e00040068fad0066198401b8fbb005e44e43b98875037900be0168f15003e3ec400b802e806f08fc02b8ee5003e3ec402280011bfa094c7d78291083e10741a4828c806700b478a80c3003e3ec4005855b016a000c7d98435032e11743eb87d922721d14a17810f044606f424e82a91f6a0ce418e8ac30c6a3eba006c00b0ab602d40018fb3086a065c035890f001a3eea017d42f093a0e62006c01f001a3ec200fc01700ae3b94005855b00063ecc02486c4802f002c2ad80b500063ecc21a802d1e2a0f040648fb1006e0d5c202804908b23a4c3eb83d30f8251147da400b80063ecc21780171f6e00fc02c8fbb003e3ebc0ca80171f6a3edc0018fb300d600b478a800100163a4c01780ad1c96016c397824b0e8a49042b0808e801701647dd801f1f5e005c7db802d000202d4005807504960254920400b802e3ed47db80031f6600b478a804f00163cc40198fb108fe020204ac1ad027d01d67db80591f76111400f8faf032a005c7da80031f6601ac0168f1500021ec43b7807502ce3d940d480a304b6))))) (q (q (q (ReplayFast.packedGroup 6 0x6560ca817b0b1a044a0cac61d09ae0dc436794271081032e0bd807b117e032c0ca8bb7089e2e9a0cac07b117e202c5e340cb82f622fc3638bad259601ec5dd80cb198e18746e2417b832a07c40bd807b117e2f1c45f815317ad07c645f819501be28e40a7853502f6065445f80df146e42dc6da419581be2a640bd814f032a037c9c381471b6a2a320bdc17b01be2a120cac17b032a4b2c03d86a50ef61b2c42087e103e219a40ff86e322ca2bec6348c77233e11942c741ff80f62daa0f8c61d0576421c1bb8f52832b01ec184877b0d9621049f0819516f105ee0bd81ff076207c20ffc61d257107c60f8807b053107c6590814e82f722fc03d8bc7029e2c840bd82c50bd201ec06f92cb07624cdc57d8c972566210441f884b0f4a1ea45b587ab0dc60c2418b93b728fa0bfc0cf804f0f3a0d020bdc07b1915037e06f80d502f5037e06f861f0932385458d847a82f7037c0bd858d01be041c29a83dd0de505ee3bc814e81bf07fc0f880df02f60c3c5ef8bd717ea0f6c29e8be883ff22fc0bd9243119907c62c681f103fe080614b82e328be30c20ffc0df03e205ec18781ff2486435a0ffc17b03fe1b3c4208813061e48f41d88bfe83ff1b1c8e186cf02f60c3c5da88412596187c8ab8bd683e322fc03d817b061e2fd445f8bc710162f5a0bdd2cb0c3e11ea06fc1650626187c23d92cb09320c4c30f847b0a4a147c06f825d0d95037e420884b0f5205ec5f080df240507560ea861d03e207fc18988fa83ff07544b9861d0a46385423d41f183aa236c0a7861d0a5611ec3b3880b0ef217020eacaa113ea348c5fd8977036a09c490193950cd5074e19487ac83a318b433b41c1927a2f140da8c88837b055486f806282fb180c1fc85f482eb15cc14041718b663402099c2c10d0e05ba024c2f10e061b6c02485dd003101260be87030db600642ed81bd02e205d4874804913ea409440c879109320742024c133219248dc0b881c100922ca20e0c7030db600642ed8133219248dc0b881c10e0604cc86481bd02e205d48749025103202ec3c88b171c22126458641d193b627bc70889d483832cac02489f4837b06f438186db0032176c69e41bd893205c42b987030dae06f40ba86ab219207040be8d3083831a9c5998ba119ba1b8c14982c6837b05c4381813321d2432458a9237009227f20bed0c90ace463c9ad915882e31c0c36b8695054e05c4099810119a505c6381813321d233dc38181330db605d400c85dd0bb605c400c84651a8a34d4694861702fa20643c8816f1b02325a0bec597235a0ddc6a18e77192d05c626285211c221f943ef87e10efe42ac4048d451a6a185c2cb91ad0b260ddc6a18683192e466c0b8846a82eb1c0c36b869523a102ae05587e481cb179c2f1864701c901360de8781038205d467d81c102fa01dc921804d0eca3d5c4af41c18252242a0bec1291216070400c9347009a0b14a2680e119f632c463b88d908ce339a094c1d303aa1354619812903a207040228839009a1a9447f81eb055e05f44af8c770a9621620f5c917232a096414541d59962074e0e0804503a220e4094804d09924f148f184c912a20c4c38841d18f02074c0e08b6303a2183c36f86af099204a40ea891e83a7074c65841d5803201342148311210d074e0e084d516c630ca0e8c1c1008a1dac5b181c1008a4dcc094804d10720744264894d14ea0c4c8f141d1808a256c63980450d4a27f4540885904d6245c4c741298252070678c81bd820212648ae807682fb421c3578a8482af490c03b4129898604a207dcd5701f603d60c391eb0acd013602680f5118101360be804d02ae309c92180770e124d1c1a9415782ae01340be84c3037a04a497241bd82ae01340be84c3037a04a451a41bd82fa130c09c851b037a3cb436541bd837a146c0be86e91082208c4858e0b25060f84669866f0bed06f628d804d02fa130c0948cc882af0b1407ad243009b08e4026817d098603d435784cf037a055c7a3836b02023a320abc93902ae24920dec4cf0a3e05d449c8c3702af04040ab41758d5e49c207ac04d02fa1ba40de857512be147c126903e809b130c02681bb02ea254c4ab851d01ea0efa0bac1bb0a56147c63580f519c10136026817d0986132426781d30a56147c0e8817511c2316c9a39283008a24240e08cb511ba32e20e8c1d124f64d7c63d41d383a624844b1935f1285074e28e81d302ea238449693472506011448481c1129223744a641d383a213749af925883a303d4989404d82fa24e40de84c9099e074428f8975009a252a0e8cc3716c634320dec9590a3e338a0ddc95f0a5232c20becb1b03ee4b2c0dd92cb26de3e5c993930f02fa0dac7a38d028377148c28c84d7099a30cc9b78c6a836f270462a8273145d06c64e88288835f052c3da41a5a69634920d0ce19128a262a06fc30f0c3e1e4ca5e90a68163037c058419f8d4e207a0cec5170add06663038de4832b18744aa419184e2274a0c1c9dd1491060626a8dc480674bdc1e58032824707ac0914129a48604a2053c195014d05ce29788f282df149c472416d855201ea0b5c51b1b05004e328801282d31b941f441618a3605aa0aec4d51989050e3548480826f13243c741298a6222c208ad2430f65044634c8692821f0764414410b8c5a199a082c62503a903fe27c801881ef) (q (ReplayFast.packedGroup 6 0x2c468781d900ea30f40eb8381197a278c0558d19151a09cc126944d0d960b8c07088470f12082c044918d024636ac09b8ce6816302ac68c824d0c2e22fca2686cb207e0384420857510261f8468b8e77190612640998cbc8157011468786c700ea30f40558be9025a1a6c65e40ab808a343c12686cb1082204c8d680ab1a2e187473b8c82815701d461e8e13235a34444618d1680eb02c468780ab078200645f4812d197a01d43bc8b1c80eb02c468780ab1a3601d43678841102605b464193b3151902c60558d1b01621ac415489e300ea1b3c4238789078200645f48077151a4da40668d1101b63462058cb1d13c602ac68d80750d9e212c3d4883f0fd2211c3c488410f260f0400c8be9151a09c4a438207062a07740f782e52486339c16b8969021219ac2538c83057232f2055c0ab0d721e6408f84fd0161047e05586b9023e0bcc4c5411f81561534058cd1908aa342a055c11f01560f042f080b102a62c72058cd0f05d62fa4058880d197902ae08f8d0f1a221bfc0a98b1d20621f4453592cb19ce32f4055926a82a7278c68881e50552062208fc3c1023e346437f862b0bae09a42f9411f93c6344422a8d0b2062064a03ac0751a36135426b84cf197a342c63f8ce680eb278c261804917d2054c58e80751a1e047c68c854d1a2207940c88a8c823f130c03a8d0f023e339c2658d0b0782198417981a0823f01245f480b1045632f203ac075197a13442638d0b1262339a03ac9e3098601245f48153163a08ac67384cb1a161c04022811f00ea34644b48d1104f20c446b18b8c82a7130c81886bd05da00fc68586d709a2132c37886f9197a0734673412d825a054a058c12d0162054e68d817f190618741bb815303024ae46738c3d019f0ec468840b1819e02c461e40cf819e065e2ee92bc8163033c4f1812d06e6065c0cd87e50efe496c2cb85951a2e18742b98c83016234420cdd26b09da339a0cbc6ff0a9a43346888193963a07940c4c2f3006d05fe201812d019e198444c80d512d2278c0bf825d0d964d64420810d151905fe030831109a606d436791691092212c3d187a92832013c1a28431034609b415a89e1118e066a096c12d1a3611e411c8189259504b606784792596145c12686cb1082204c38282fd235a345a067c479014a346c067823901aa36aa067cd19014a346c30b80cf190604b44b4831108f5033e68c80a51a36185c1bb80cf057504b605280d51a35033e1848b8c814b0ce45468be913c609c41448d19014a342c1798e211c3e01a44b480f92486448c5c68b1d062e3f3a034c61b036a527c03440a593c60bcc818898b163a1ae4051c0bb1a2101ce4f182a90146346c4e8807303ca3442051c2a9014a028c060c2ef006d029e139920b2511028e15488bf1a1e1ac40518018814b0aa445f8d0f0d6200644f181e51a22028e94183b119ce2e345468c830c42075c0ec86e306164f6468583811b56421a039c2f113a200da01acfd506f63f4a002d16f05f6026404b809b014a02f402e8073026a049c0029135038e449490289b7114900167c78f4b200a158477c800502ca056c0514005832636743368005006a1dcc7fd913929f249f2039c2fb1f1e02f47ec809922de3be478b80cf025a369c39d8745014e3fc40608f4b027e064c15b952900e5030677c8f171b4e1cec3a2812f200a158442d8197201236540608ffb07861a72067d033226901ce8b781351df240b40398f1680d734744f281e5163d01a63db8dc680cf0c2c4b74065862605d2030c06100ca210403386cb0d5a228c35786cf11261de444884d304362272033c06100ca2104944887c80cb01a444087ab00ca019c79e822880d322443fc806700d636c444d406580c2019436580610d5e1ab4451888700320ec44494065910e05fc06788a910821fe43d5881300c2088c119806700ca01a4171944d0a0e087a111c88100c2088c119c8bf1141088e3cb85170e0e019c035806905c60d3c18a8303060e1bac344868b0b26145444a40cf9082088c119887f0032510ca2681d7019d08ce42082230ff21eac3c9806700d601940348019288651340eb80cf10da0c2c182823b0d161ba428a8896819f1c1c2c085d9019e192c7b642238f561e4c440801910e2019c032806906160c1411d823305261884135887910ee1c1c2ec924c843f3bb48da8f6a82ff21043c9887100ca01a430d817f04760c2c431417f80ca01a411b40619156088c10f806700d6019411f889b10c2221c44e851f062209044488db10ffe1db40bf80e105e6018485d4241915608fc44e8701223508fe1118861043e08fc1888886847f22ac10f806700d6019444d8887036a1da423384691122224c115c6bb015908a63bc887c844f1a9c3774223843e490c4408871110e424c033887d062e0c043d587b71492219a07fc0ff0091087e45581ff922601220f8c29d025704ac86741958cfe4bd446989790c3a22ca0bdc62f0dca213449340cb83e2187406f814f019605ec03d819514960dc48b38a9104c226320cac19503e3037c03d8a68819701ec0658c8b00f6032c663817b27124b2c2c6861d0302044a065c0cb101605ec03d8c150196134c49783730d9e1a1c42088130b29032e065817b00f606546048aed03e22d7439389c283e3135c03d8aed058a31840f8845518c907c6207885116b9) (ReplayFast.packedGroup 6 0x4da490492b2815318ac9f9882a806700cc2eb80b4806703a42eb86ff04d200cc0cb80a8806700cc2a6405180c2014208ec2170cf1046601082c50c4a1b940108dcd029d044647586210221035e62380208103018442086a526b21cda030c0e50d961abc54286cf01024b6478c86ad19ee018433e867f019e490c17282af037600b41408cf481031b3c072804d0d961ab43578cf700c233fc0108081006a33d424c861725422a1406f830f08f6147c06b895e8223186c65040eb89ae331a072d36707620082030c061022203943674061822203ac03086ce822303ac36786cb0d5a1abc088804d19ee230c010411181d61b2c36781110232008435680451a6a130c33e94b70272065208cc0eb0d9e130c764813920a1044601083b101d6011436586ad1a6a350c5cd86110d961ab407580451a6a008436784c30d0219f43528035296e06544bc830d1be503ae36780eb009a130c36586ad0d5e07dc78c8cf70ba6191c1a38587070903ae3bc80ea8217348c084c0df153103ae36786cb0d5a1b1c8e183b11221024642a809081cb130c17483e280c3013431280452886465448b82490656110c851404180c20102015c0610055006e030801a81b30184890407f80c246ca037c0611c8d00fe03082b4805b00b42e7807e805b000c2e7857b0d8217242c381fb005a4a0c01f402d8b9e0eac2bd85c925064a7c03783cb079e00b2037c5cf20024a0c2bd85a11ff6427437b840524421fc464d402d8af6173c2e48e4307be0e54016914f01b20502001c5cf000601bc03fc57b1c861b041d585c5023d01be2bd85cf25060f042c686c1201a172404583af07563aac219806f200a0f2c6af8ffb213a0fec018922129a64002037c04d007f41446e5402781d649b43fd8a4480430b9442f80270042077403789c1003200fc62b86fb108e1e241038a5504e22ed201fc0270042001401f8c3303ba01bc4e080190432172c0db820718ae1e2c35790a4807f433c013829704fa011c0e290e1037a054a013c1ef24860a5c002806f00fe009c95b86c105b206ac00c878d11ee21546e1833305f6099c0aa81111c6a179c84480e503a200fa03fd0cf004201bc0808501182e0472037c07f0d7a001414b806f05ba16ec870406f80de2ebc00c807f10aa0bec0aa88f70d7a001414b882d0e9101fe03786bd052e2b9c16c406f804200646fb81b70512388c09180191bee0a2401081b7004240c42a486ed1fad00fe0108c4b0d4e078c00c94bf1382479c01f847b130900fe01084dc800b0014172802100320a240db8fd8800b00149b38108800b01fc1729005000a390c14b82a701da011c3bc803f0d8200844e08297003201bc4b0821918ae04a4979904a80ff01fc08582e5052e22d2085c2e50116055408581c5052e0a9c02380ed114a0d8c305410b80fe0b940f8407f80fe0b9414b82a705ca00844e08019026a4fa414486c10d86042600c80a880ff008436186c10d7a1a4492182e5052e0064045907320fa0b5416888330132027403f8501054e056c08485f1008a1052084c9c118aa3f640f68279166d01fe080813a80df4fa43c682d8804f178c02285e4804300841ac806f004e01fc17288a5027501fe013802100de0d6490d829705ca04640aa8e40804f0084013835924360a5c00c82e5024249f49e588f721b101be1ac8142804f0d6401383592436006447b8f58804f0ee41db81f903dd0086096836500420a5c013836102d201bc1f4802506c617f41de809b05f6415c6c486bd0d5600641729243093604242f18dcb008a101c03f83eb0216245473c8e15041e0cf4974877903822eb4481898282d304b41b2836300420094013829700320b940de83e90bfa23dc1de412d85ca04b20a9c4730af6076a096c12d02870bec04d8177076d04b614b801902aa126c096814320f216bc2dd8bd51c3a06ac25b864f0665050e0a981430bc5054e90d82970dfe4ad486683bb096212a4131412d8936055409685e10287048c1dd412d8936055414b801920f216ec5ea92b7035612dc1598332823f3b1482541098d7a16e42f240cf83d60062058c0971c924732056c6351b2502ae9ce88a681530ef482b80a101364b82052c3f70969028e35386a91605007605681011be9003600e800c812b1bfc95f4075836a1f2201ac0351a36025449b8be9006a346c04a86bd00ea30f4173890d014902564f18b1d006a346c03a8c3d05e6277c051407389fe012201ac075187a00d435680cf211500d603980351a1e037c546403580e6342c3528075187a2a3401a8d19012a4c7468b86150d962104a4f8969015232f49d48b8c812b01d461e85d9151a01cc68580950afa357c65e92cb108a0dac48084d3190601f4364862112d221041898142806b2a340eb81d900e6342c4f18075187a1b2c13987fd108e18c43c484530416081c641808925060e3468881e51eaa2c7468b8297019a15f415e8dcb23e205a46af8be907c20fd477e8f1905c60b7c01a407393c609340558d1900e62fa413c86cb10821e4c08480b1151a345c5d48b8c821301cc4f180ab1a322fa413c824d0d96211c3c4820b00a61c8c42088130d8e01d461e8d0f0c2e04b47a8903f235a42c465e836b0ae2345c31884ef0a5a37fc24983df0b6211bc0e38e5e816301cc5f480ab1a3209340668a8c80e702c40398b1c8163))) (q (ReplayFast.packedGroup 6 0x3e427d81151b4600e409e804303b607242b34153a732265c1a08bd6829b242c9e08d3c8247134c2b1411b829e05fa08cc4c700d102ee15480bb1a8d008e011872c820b041c1c740ef8d4e43b2075c24704a2081a06dcff91fea14347b940d99f2e03260108004817f0f7410c91fd1175023614b944305c6086495b40879086018203ac2e903a60d2a029c6270afa021a015c11b097e431a002c0f50246001406d810480373854094400581ea048c00286c7011a1792002c01b01ea075c0ec81230dca00643638d5f000a1c8406c86cb108e212c3c487a9005601d4602857d03b2075c3728d5f0c4e006414480ef21fe01a455882711492082c103831500a60774400870b0dfa14d424783c9256202fa03ac06901ea0064091801b000a15f487f8d5f0e4200ac37281d903ae036436580ef00ea0334400898c80eb211c39188410f2601a4522857d21fe04a42288600805707640eb89b30dca0364071401b8056006c07a81230d8e01d406485e480eb076403a40c981ea048c046c1d903ae140c0a64075909e357a015c08d00ea03d409180db00a221043f080450d8e03c43308069006a329c015408d80ea03d409180db008a1b1c0788192803701d400d80f503ae076409186e50d8e0e8406c86cb10821f8404680f101b6011408c8192811b03d409186e503b2075c1d080d90d9621043f0801b00320a24064808d1fb2265c483408d8d8e03d4091801b03b20e8400c86e503ae01a42cf85e502a6515c1fb808d01d6057203ac01b003201a40c88bd709aa1b2442087e1023201d20aec2890a02009c7ea411981ea032609181d9074201a426a8eb9006901d600c819100d203d45eb84d50d92211c39188410fc21e4c03a8045031101d6091801900d201d44d58a31178618040944075994e00d2027ca0511c62d94579401b81ea048c37281d903ae0a8406c80190232006c013804f0d962104423883f10961e4c3c487230fd21ea403a8e150682038c103815d019233745999369056235140a984a719fd057653c8a1303ca0ac45538153094e2a12071c9fd019a265203ac6e503b2075c15080d90d9621043d582a50a6e061c0a3807516663cf45d040d9a66e054c3bd4075828e03345098f3d1459013e84f89b3148a301442088470f261c8c84981288037100c07a812300321b1c034866101e2036c022933701d61b2c4208847107e212401a87e10ff21e0c3d287a3005626cc56b8bd712322ffc5fa91cf1f52038c0f2819906ea0db42d586890af2006a015d2cb00d203ac00c80f51c2a1b848b293370d96212c3d488410fc2048c2f4858d0326473c7d4837506da00ac03a88bd13de27dc432899d01c648e402781b5063a0c7c224921f01b208b414a857903d2070a015d3370d96212c3d488490f46211c3c48a1310de2a9c4ca88db1532188c8119239009e5064136802a823303d400c806902320574088805b0b960114468805110961ea40c481950c42113c54c415d823203d400c806902ba016c2e580451c2a4ba43dc818903260dbc49f8195991627245b28a688327006470a89d500ea29e20c4cbc7089e2fd20aec11901ea075c0ec81230dca006436380690bca054c3bd815d178e1144602415d8d9621043f0818902ba33720c4c0cd137505765588ca1061e057208cc0f503b2048c313857d0dca00640348d5f000a37ac6c282890222009c6e586ab1c6218c46848cdd180a2ac45998b3f09aa399a07ac6c70302053c06581890232179c03d891b01ea0e740c980f91b463e742cb887b0efe3f8c423833f0d960aec35893048327157c03441918d622b5a0c4c0690302006401a80f517ae1354206879110921b3456b40f58302053c08381810196053c29884f101ea355a0c0c01917f6006459594e70d621b2c42587a9154229244fa417f82762caa043c17d010e0874819417988a201a20bbc37300d105be1bb929102dd05b6080910482b31764315884525060e341c3857d02b209fc672403f886200fa0b4c2e713be00820a8d0450695050e3ca893482770aa40a78bfb0552053c09d89f50e4e2e6209dc6b10552053c365884b0f5204ec51e94e7068104ee35882a9029e1b2c42087ab00ee27d469a82791a7a103c10682ff173103060f280c082734e14010412d939e215a089cd390c6634f2079c6430e6d01a609d811300d21c0417984fd0dae1ae46274069804200645da814302261ae43cc812d00d2312c35389c115d6315413c8617291e2d6a034c0690226479c01980f318aa4b2c6128a550d524a64731406998860ce40a1811323ce24ac09c8c4b006606c462a8a55036e01a41798e1e827306d409c85251382044c35c91e702a205568ce87a9044d04b609692ca82a31e6462a41438276313a0a0c6a70c3e11c209cc311027104ee2d1802113822bac0f280210312044a09cc019176904b600e81138f42044a091c019004201da089c02118ae26840918c570042044a05bc245016e00fa094c98902a223d2091c019176a315c4e080210246315402280f1000a172c03a8a54800b008400c81790009048e0108a5515d61ac406640eb89aa03aa08fc16b261632b202ac6e10a7a01548cd81671cad00be01784d31dc502d6370851f0e6d001600280771abe15f431585a680eb4cdc138811f256602d442588f100ea2ca208fcc4f1a5225e426b8d20816b) (q (ReplayFast.packedGroup 6 0xbdc35a8a1281eb2a9c98e92cb01ea04765ac875081eb2a8c64a4057a63a4b2c35280511082326439b8057172a0c2c54c4057a66e2d6402b808905062ab202bcd4b11aa2e842d4805681232a9c64e8978811303d4410402fa48601dc98e944d01c200fc044806110821f8496586a5119a1cdc0178ee31f5200d2044c07700e20324006810e80ef01c4064807700c2210401f86a502ae02240b6815925964c7470a914d0e6d02260ab8071007e022406481d700ee404c087408980ee3264040ce1525d20202036c09b012100fe0388045007e18bc8a680c925060e3482f806d268e01dc0138061011221043c984ad0246301206bc2e51c4102265568ab11eaa2a9a01fc03500e2011401f8061011221045568a691562208c1f2915101ae2a9a01fc03f00ee214c06484e322be4c04220890511d902260388045023a0c2c5d0811d061e0c2c0018071007e018442387230f1209cc4c4820b0c620224091915f1b66142c5cf93630b3a0b8c910412380e2300c7aa80d717fd0476038803f262e020406c8daa807f4c5c01a811d27fa020401a93fd023a01c498b931d008a000c01f86a5210e1ac49ea88f112462bea01fc03f039e421a08ec0711c2a03240ec81d701bd03d631987fc810f05b40024071807204744bb8039154234e4043813708da047440b86a5006a03d49588c93175e01c41f280c907fe3bd426f82a50372125a07ac1430246021c0b6813d01e9050e28f8034826f04dc064413d80c2210c01c88170d4a26c438a4137809a048c043811d175e00e440b816d191a500c958803507fe34e45508d23192613bc77f4123810e047401c84991479021e08e803911fa048c08e8039102e1a9409e8977154204dc64e80870c7104de01c811d024604f44bb80c9154234e409b88171a7a00d40a1852f19264ac45d7822107ca0ffc7778b98828700e40a69164827b047401c88e0826f00e44bb92cb0072205c352813700c2210447e8736826f4b2c01c88170c720c4c5504123807226c208ec15701a721ac467400381a6000c5d280c8821b40ac40a4003807227d44d4810d117a000c18589948007239c0018555259627544ca84d322ca185430d862113f627f44f489c8821b0594456803913ea000c473810d13fa275426981650aaa4b2c8b280c902b21222086c9d5007227d400184d3021a19842aa92cb22ca1fdc94180c8821b27dc00186ad1022186c4ca410982b20012075c0770d8e030a071cf970009000e01c89f5000603ac03b89ef008a26cc4ce86b101c503ae06480d303b2075c4f780df801a160417780df019d034e01c89f4800700e44fa80eb289a038424c806110821f8417280c903ae000c6ee80ef13ae4b2c06940ef808a033a075c9b3007227d44f7804513fa03ac06b89f681d71ab403088470e4626540718f9f13f5037e1d4945681ab145c6ad92ca816f0c4442587a910921e8c26981b528320d0c1a28431034602da03dc6490775010e29783f7042900e6021807b0072035455686250dca22fc030884110261634064944d2886370412480e10a2e191c55389671c262a14321813702da29e206ac07b008600e445f80611082204c2c6861f01be0324a269443175e076c9028e130b2e072c1b580bf1a8602342e98127277502fe3128e7702f901ee01c88bf00c237b44204043807222fc0308841102646b403d8043007222fc030884110260aa42c686c70192510c171945f03b648148128001039604747e385df0d82126406a8631017e4f6c7e180cf0b8d03567e385b51f9101ee0218039117e5134070924311ae126453a852912ce04dc540404380f6010c01c88bf00c2210440982a90b1a510c171945f03b640948d68001037e09440fa87850ec610cc322407b808600e445f80611082211c3c4881305521634a2189fd05c6517c0ed91ad247a03ac00081bf03ea1e143b1863c808700e445f80611082037c30f87e11026010ca2680e1235a352c73b8ca1093205bc66e40438072037c45f8061108e1c8c4ae949a807300e406f807b2486010a03dc03901be155403d8108819709bc18c403f8d62284a01cc10d0072163436386a50192253c51680d50aaa032c03088411092212c4b287a30f522914534816d2596067c39b803f0c1a1c7469b86e5124d03560778a9901aa0422086c10d01de155406f8a2d021a03bc2aa80df11b6043407785550b1a0754064814f00c2212c3d488490f46037c3308039148a00fe29283c10aaa06d44378195132a0d141a1816d04da09dc18d8a79007e048a086d243058a127c065410981de042492180ee8213163407a853109f603e4465818c81df0424021c14f00720324021816d01de53b403088410d4a02d605a803481df0324021816d0b1a03bc30e814281df1a9401c814f00c2210c02180c902da04f449f4043829e01844208813006a4d640778043021a46b4601410d8a3e018442080390d4a043470b80b481df4d640a78061108200e411c92df11b5010e01a80c9029e01844208813007216340778043118611f2077c0350a3e4d64064814f00c221043fc88430072163408680ef010228b43218ab114f2052c297870508ce36c428983e10a76361c1eb8ae280871cfc0218bd682bb0514040413d9e9e00d207dc53509e203ea021c51b010100e601c92431c2900e60a780cb058a1b942c6807b0192) (ReplayFast.packedGroup 6 0xe017803f0072005c0fe801b000e004400286e5000634d469e8b2b17321894393830b17f64acc38389871082363c013402f805e00fe00b8039154100be0018273002e006c0088003007234d401f8b2a802f006c0038011000a000c36380c3097a0f840178537010e095c028803510821fe40eb8103030e051c6d8801714f233740538b0c805f001c06c8043000e0014017897b009a0c2c5ca805708a62daa02bc007000a0c2c36380c3174101363638007000a030c5588007000a00bc4bd80888087001c002802f12f64b2c36380c300220144423872310821e4c00d8003008604a44a781110ea1010e3638007000a030c008801b266e04442b59086805f001400d8007005e038c0758011097a0f840018051006a210442587f90f52010c0b5853b0ada0322021d4c502a500be00280070d8e05ec00d800701d6004499b80d925964d640889093210d009e01c86a525ca03ca00dd243000f001402681d9005e075c06480710702006c11a80570086004400386270afa1b9413d807505124b4c958806110821f8470a802714d22a143888a79210e467c2088d8c803701dc00880070086001402686270afa075c038807500c2211c39188410f26006c001407780ae010c02680050022001c313857d005e075c038807505120764064838100c2210c35287c50d0a1c5401380d680eb0b8c384828506520d3a038c011000a001c021804d0c4e15f40eb8071050a02640508cbb00e901c601780070102015e021802f02210136026802f00724962029c1270895010e021802f00a6020c003804f0191014e0028625000e03243728dc10a2e0134027c1d7004a2212026c02f000e018442080390d4a23f40fe80f2804b00940878bae80870014312802f000e03240228baf044205f42c58884805f0014372802f071600bc33080c902da100c003806110821fe41e08011000a00e40ac8ccf113e25dc08580b717f64d9ca21800d00ae48143cd402f819205b40028629000e018442180110dca00e4363804d05c20a24013802f11c2177c7188042805f0014372804d019200bc003404d800a03240b6800700c221043fc88430dca1a9496580350dc2010c2be84b504f60f84026804f193a078408f404f9532116c542404d8a8625ca021c0390d4a34f45508c9d12ed00be2be827b16c500a61388ad4800f00bc0089337019200140018029000e2cb44788ad714264acc13880cd1082212c59987930f5201140ac866b009d001e014802f00224cdc0028003000e0114013803f17fe2a9c0668d44807f079490592b2800f00bc0148e150022001491b81d703b215f499b80c9078217a4001803901aa043401f81e52566000442382a50f12081c1048027015e19846f081590bb245247038eeb000e421c395823108261c3a01fce150022000c5ff8979154e34a44888868805300bc0eb81d90192037c01781d703b20014064801100061a9406a800d05de00a40878037014a044401a80510dc22104421803f03ca23c4594949f142500fe0488d44805f00440018039165634d4060813a8027465422b8916802300bc01c803f03020ec40178039007e06040098011008613ec08a4043805e00fc00280390302004c461811b0762033a009c011005e00141a3804d021500460178039007e060400280030d8e05b40218013025a537442088470ff21c8c02b80110c623b240294057a5960f8401a82f50eb5004e017803f002600e42b681808027001402180130aa606a4002802f007e39dc08d80f91e7d010e0178039007e0ec40c0403f852e00bc0728043007e051402b8071051200e43a08076809b00e402640838072075464940778072490c17281d5147a4bac7108c6f24a63212038c057005e010c01f814501ca00e40fe92430932232447e89cf22c9015e01f80e5019e00bc01f8043248600e451e925902b900fe02180e5005e001401f88c3019100fe36085830dca1a8c76483e108c6018442087f9007200d4880803e808703240b680050c5203942c186c10dca1a8c017805700860f7423b4057819205b4965800501ca160c36086e50d46118c03088410ff200bc01c803523de0bd428883e109ed014e55089891a79013664984531a7900fe17a8510805f001431380c925060314029912e800b01dc24c802f00e201dc02b80050192075c941939f007e44bc37b8352807f00348a7402f80e200bc02b803f000a03241d8804d25064b2c98e9317088d001636f8057000a183c064808307620132041c07100ae00fc064928301064b2c8b2830b011329a42298a9881072e5422a845300d24a0c5b540058dbe020c017803f259600149ea80f4800b01c402b857b005e00fc0028845262e0ec4965804d22c9020e02b803f259601c406483b1009a1b3c42087e101060c2c5588a7915e22a12041cba116f22bc45c14057805e00fc965807700e24c7402b808901062a9408e408980ae00bc01f807700e2000c99b808301a22ab40448ab081a34c7499b92cb01a22e7c18580f5a29a421a068d33725961854044875106162e82041c005021216244224057a63a00bc01f92cb00ee01c4001923700ae00142ec84a50a1603d406881230c2a1d441858ac503b207940418fab045e3baa091d2cb263a4cdc5cf830b17e5034698e8aad259628b453486130ea215dc028883f0f4a2104411803501a2)))) (q (q (ReplayFast.packedGroup 6 0xac0b68021004e001c00680fd01be001430f8043005a00be08e803e805b000c01580f3000e00d409486e1004e042407e86a70e6e010c3f594c0800f009c00680df0212000c07e8101138e0dac0168f01000d00b600181011da205b4013802b02e60eda013c02701f6000a013c00302da009c01a8011000600ac0948549001a0084285832f016e3f32013c0030056009c0b6807a804f18a4372800d124d009627a81048047000c76e81070a6a04146dc818d1112025c03c802302c5007e009800d01be035c0848003003e1de4060401f801a033407e86a701924132009c00d00c10046085800d8932000e00980030022006400f800d07624a0c02880ef02790036006803900ea024c008401f801a00e403a8005000603f400f89d901c9007e07e802f0d5201d4001800504e601f402d80cd009a0c2c08b80070b0617fc07e863100fa016c72680e320ed003603a802f0d52000c00282730022016ca26944301c2004c318801f01fa48140ed81cb019a01341858117000e39340068050803f18c400882e30032000c330802d03ae030c313857d057a0a1412f81508027000c01786a900ea001403e80cd00ce0132006c5270e2e1c543bf87e30265000e02b802700220064012800303ae0764a2b400380ea015c0138013000635dc0084003803e00340018038801b0034008870700320ebc6c985d3004a034c8b9864b081e100405b8f6b1f8a3f04027c50d0069007e00692cb00220064383944d004a007c07a9243189207cc33a80fd1aee2d1418981d3019a0ebc06c401f801a0044a2680e12596006402c8cc700e201dc048801f08ca03f4a2f8d77009e120a02cc02f001a0044a2680e10032001403a8043003e384407e945f1aee013e3f2832b0efe48f4072808d075e428c029401f8022013c00c400d80220064006801f0022034c06780fd00320334965805b076203942b983e6802f0eb42a740138022006402b8045002e0804009401780220064009801100324d1c0088057008a2ebca219205289a42b40e580bf000e009c02c80fd074a020400b80a5010e084c1bb8fbe8103001c02b804501fa004409b8465021e014202cc0110032011402c8081289a510c0129205215a26e40e580bf01aa383c1c58089074a425c7df84051f81016600880190552004a013c2ef0023016402b802f014e006c030801106221aa4053810900b603342b48b510f0e1edc41887e30156009c03a919d0366013418a827d233a09e4053810900b6032c02184652336121433284330082082a013c311004d02ae0608027a3b601d2008c0a70212016c3548311019a15a43db891d0182476c1a180270022059c08640a7a4860134030832f0182016402d807d01920a244de407d81d600ba02cc06100fa034402c852f008a1c142f7800500ea09c401780cd00b60bf407580aa80b3001405a80a700c20344965805b005e01d4354873708e21edc901814500b102d6965806101a2016c002802f00ea1aa413880b5081e00d410686e1207502d600292cb00c201f406880e5016a03f40668174816b00bc354800500b6213405c801b016a1eda05cc84d017201d4081920281d7146c01a40d982ea039203ec07d00ea001400d8051005e1aa40308271019a216203ec07500b601440308005005e149c13886a900fa03f403080cd028a050203ec005019a034403e80ab816e40ea02dc14300b6014203ec57d01e201f48688de1087e0af202dc05b01fa187c002405b8276011402d81590032008401a80610036016401c81af0099016e055813b0ca6016c2c491a4815702ac06c860d02f603ac329908d29a90366022805680f7095c03d40ab8cc204ea054cc5f19ed024e1778002805700ac09894af020202aa015c101003a04c476d8ddf01b200ac2cf880e8057040445384e10736040476d81311ba21be404980a90d7e0ed401593290a9d00ae080862b27e6374437a846d00561302054c1011ba21be40548131974a0ec400e84df218604c424c80de8263007426f90c3021203f4072857302da03140a38131006a0dac37087c6828f137c861801d01fa03942b9816d018a11b424c814706d651520a3c59110361ea403a800500c201649014145a48603020a1c621000904f6229803e8277001430d8056826f0064070944d09f6245c8ca82ef1c3606ac09f412d9e3e14347a44129807e14f402140838a3214740414069878a01a2091c3c700d1047e1e48068823b132c034411b89a201a2065c309019504563538658822303a44e6410f8a4e2362086c6e31afd015628c816100a9042e01080c08213050c00d41038032016205dcfdd1ede14347ef4003800602ea07ec0031a7d03d6001877481e7000c0b840eb80062aba02cc00300b103960018d4681c7000c3cf40df8006166a06cc00306bd035e001846081ab000c29c40d1800613ca067c00301f903360018cfc8193000c85c40c58006299a061c003111d030600190d2816f000c8ff40af80063992053c0031a2902960018b808123000c67740898006319a043c00318e9020e0018c888103000c5854077800627b203ac00313fd01c60018a9680c3000c60340578006353a028c003194501360018ba28087000c680403f800634ca01cc003166900be0018cde804f000c4d3401b8006260200bc00315050046001899a800f000c6a640059566) (q (ReplayFast.packedGroup 6 0x3d0c7c28fcf1fe6031c0598243086601ba011c003001242bc19780030b46002401184e926f2021489590af005600141018001001600447f98fed1fde0eb41ea8d7308723a8c7f480310aae331c03583771396023c0f291ed04fe2bca011c0030c0a00141d6865c8013000c2d1800500524b2400484430cb900260018029009200142d182030002002c0089461001202b422085511fe63fb47f5882f031e3e1412884371fd201047f883d51d45002600185a30052518402480050016002471586571ee23fac0278fee801300b401485a3001600bc0048fed1e8612847f7400980060014101800104a2518402480110c6a0cd4417818f034e00d406d8009200640247ff8f8d07aa10dc020822480130024011402f9e9a402c2509006805b000c2d1802d09fe000c002800b00220124964865d19e218d4222802e805b000c002800b002200b401480490066195c0178cf0805b000c01684ff0067000c0058011009202b43468cf0805b00440148cf1005a156c2b09002805b3e4400192c9000a168c101800100163e3c1ea8433005a00be7f785571fd900b60018049000a4f3419a828f031e49dc794807f1d1500a627f8002800b001401a4025800e01a475140058006028404e8099001600442a78029003a009c71b8fef004a002435d899f0f9e13b437c8fed000a03e470286a10d3e0a6c0b18725005d0016012809d004e002c05080110a9e3fbc00e802902be3e140028f70804b007401b40058006002c008800909da3fb42ac8004803b000c012801d0016277c003832f1d4601a47f4805f1fe1002600481e5015100a60018029215e027405080110a9e002c197802d1fdd00be3fa818b1fd23a8ca0b83a9024500b600184ed00163fb40088f850ab22ca2014c09d014200442a7800b00463fbc013c32f004b07fc001400b800607fc0054023a6122ca200dc9370005002e001800b0042277c001800b052e0c5435e82db00260b6409081110de220cc050936c8027000c4b880208017000c00d800b0fe217342bd86f703ae076416485a08017000c00d80330512503400d8013004a002c0119237000208142cf80691fa1009600180330bb6277c1448023a46e4fa2009c003003a531400d80110dce001c8bc85db09fe004ca61400b8006006c019940d0512538c0058e9c8037000c00e94e7003653140bb802329860044373811d2596467c3f2877f2342538a011c0030036539c00886e70056531408d817709da3fdc02588068037000ca73940d00221b9c00d85d50bba53a401294c300564b2c01b81e500462b1456b8b330dc60c242b081548047000c2ee828900061754a74940d006e079427485dd00450096001801b0baa53a42ee940d00221b9c00e84ff298a131491b800103ca0a24011cfd515ae09e4599401b80064de4a6180110dce007427f94c50027131480240118006008c82e801121aa48dc2ed84f92592004c00d940d29d2539c00081e50512538c55a80251c422ccc0018701033a0452012c2730051008e00180130022006c88e94c3000e007427e898b298a1ae408c8ea7279601a47fb40138006006c008911d09fa262c35c8023000e0cbc0094023800638641ea80031c32176c04a898b0d2a381435c801d004600b401a8027004900b67068002804f146c28f88b6804b1b844fe89f5022a27da011c0030046006c04a801113161ae491b84fd223a000404789931aa5008e008801b065d007e19689f6803703fc00140139d463fb409193cb1fd100468188002801709cc06e400993b614f44f74007800e45bc00480f905f602c40c2400985f6000c008801d22de008400c832f0132025c04d806d00ba002c35d911d09da1f3c37b88c5003e006c3738013024e514c2608d89209e47e41d1824904fe0fec00440138006447435d80210d420a9c8c093fb0766004a00fc003012e447484240138042006419786e71dc225b4000400b8136025c2a980030026025c00e916f0042006419785670016049c0ad801b0dce14fc004401b804200641978f93298a3cac08d82550ab63e2a005c01300ba025c010813f00160492009c0030022007409a84fd00062d5c010812f0da2130c05e916f003201b404d8097065e0b0c29f8749077a2b0c1db8d9b0b9a17442118355006a004c051801b0dce5314a7394c31e5620d402a40138042006419782f9029210c42868ed5000239e40968f0703ce3d7a008c003003a45bc0108019065e38644cf92cb0022004c34a869f23e61b6436a812f0dee1be404582fb0a1e025c5ab8d9b006a1c94759853f0b425244370802100320cbc155801b298a539c0bb883520ed006e77080bb115e237c13c88ee802742ec00140118006267c01d813500c641941f8400d803a000a003c2f300050016073896c800700140018ba5000e011405780050572000a003c003000a0ae40018005174a01440bc8056800b001402880fd0c3a004400d8007007e042400680df0d4e033402680030056010c38c90ab287600d2003c00700061a6c0088005003d00460028003004a001e001802b000e00d4094800501061b8400680fd0d4e0314010802301e6037c38a80430f7a11a401784a2800f00440038705000614b427885648023000c015801108de21ca008d4230005001e00880cd000a035c006801301fa1a9c01180d10192042482640058006) (ReplayFast.packedGroup 4 0x168c004801726aa011c4b882cb248603a432a8011001a4b2c00d82970d7a002c144821905ba000402981270fde00f413981131c4205040328918802f000c002800d0042002c4b8800301d24dcc00d8211248630144bf824f1009003e001800500424de42ea93668013000c00282971c0a000c00c8005003603a4144801713fa00340108011059613fc9b380091f163e0c00782750fdd006600181690009005e00889ee801f2f5c5ef84c5135d00264d981b5117900160138004800f00440d2866f098a3f545ff82791a8900160018005012a000c002800709fe003a003c003003a0024003800500e60044693800b17da09e41448fce801f002c3464007803a00244fb4005800a438c0018017003e003c4d6800b000e006400080251fd2008c047850524f900964d6800b0049008e001800f13fa002c0038ea30032047c7f68ff103be2b0c2829098802f000c4d6800b000e005c751401f8006002c4d680071d46007c00bc11f01ed002600585a30012001c4d68ea3002e007e9e580691fd1005e00489ad000e006400285a30406000400580171fe637c47f880230bc2372c00f8289011d008e3f98002802f000c2d184430fe61972004c003000a168c10180010022002424e90af0c0a008c85e80170b46002c04f818f035206b44c9865d1ee2))) (q (ReplayFast.packedGroup 2 0x4ac09c40018006001414b86bd05b20b740d580130002003c004800d003600840748cf70222207490684ff053e1bdc9aa8047024e007c003803c802b000c002801b01d20a5c35e85a3003a044437b801726aa011c076834d002a0b7416c81ab103a007e002801b1b8608f200ec0130009005e00180050042) (q (ReplayFast.packedGroup 1 0x2400d800b043200046918bf503062a62003c003002a003c00680050042002c000801919ee438427f8fed098a334a000c003000a0a5c35e82dd0002) (ReplayFast.packedGroup 0 0x60bcc0018005003a4d5402380070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39004 : (runProg 6 (evenMask 217) (s39004,get4 s39004 0) p39004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h80 h82 h84 h86 h90 h93 h94 h99 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s39004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R (R Z7757 u28 28) u52 52),(R u1 Z3 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5208 u86 86) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1923 u69 69) u109 109),Z5647,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2761,Z6428,Z2761,Z2761⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1207,(R Z5282 u86 86),Z1207,Z1207⟩,⟨Z2157,(R Z5730 u109 109),Z2157,Z2157⟩,⟨(R u57 Z2940 57),(R Z6764 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4977 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1470,Z5466,Z1470,Z1470⟩,⟨Z2289,(R (R Z5816 u63 63) u127 127),Z2289,Z2289⟩,⟨(R u126 Z3302 126),Z7026,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z683,(R (R Z5056 u63 63) u127 127),Z683,Z683⟩,⟨Z1740,(R Z5557 u93 93),Z1740,Z1740⟩,⟨(R u121 Z2542 121),Z6036,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,(R Z7415 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1072 u69 69) u86 86),(R (R Z5228 u86 86) u93 93),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R Z1971 u104 104),Z5669,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2792 62),(R Z6495 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4691 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5302 u63 63) u86 86) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2196,(R (R Z5751 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z6835,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4994 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1574,Z5489,Z1574,Z1574⟩,⟨(R u62 Z2360 62),Z5841,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,Z7179,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5104 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1761,Z1761⟩,⟨(R Z2607 u122 122),(R Z6112 u80 80),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3548,(R Z7476 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z5244 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5691,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z2849 u63 63),(R Z6560 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z387,(R (R Z4923 u86 86) u93 93),Z387,Z387⟩,⟨Z1370,(R Z5425 u93 93),Z1370,Z1370⟩,⟨Z2238,Z5770,Z2238,Z2238⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z596 76),Z5012,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5514 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2426 u63 63),Z5863,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3384,(R Z7246 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5604,Z1818,Z1818⟩,⟨(R u99 Z2656 99),Z6212,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3635,(R Z7646 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4119 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1171 71),(R Z5263 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2056 40),Z5712,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2878,Z6692,Z2878,Z2878⟩⟩,⟨⟨Z440,Z4954,Z440,Z440⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨(R u76 Z2272 76),(R Z5790 u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6937 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5029 u109 109),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5535 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u40 Z2472 40),Z5968,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3443,(R Z7298 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z922,(R (R Z5169 u84 84) u109 109),Z922,Z922⟩,⟨Z1871,(R Z5625 u109 109),Z1871,Z1871⟩,⟨(R Z2715 u84 84),(R Z6300 u80 80),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3708,Z7708,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R (R Z7766 u28 28) u52 52),(R u1 Z7 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5213 u86 86),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u40 Z1928 40),Z5653,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2770,(R Z6444 u52 52),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z304 7),Z4469,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z5288 u86 86) u109 109),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2164,Z5736,Z2164,Z2164⟩,⟨(R u57 Z2946 57),(R Z6780 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4982,Z493,Z493⟩,⟨(R u62 Z1504 62),Z5470,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2306,(R Z5821 u109 109),Z2306,Z2306⟩,⟨(R u126 Z3306 126),Z7059,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5061 u84 84) u86 86),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1746,(R (R Z5562 u93 93) u109 109),Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z6056,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3512,(R (R Z7447 u28 28) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3822,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1078,(R (R Z5232 u86 86) u93 93),Z1078,Z1078⟩,⟨Z1975,Z5673,Z1975,Z1975⟩,⟨(R u126 Z2806 126),Z6504,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4727 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R Z5307 u86 86),Z1341,Z1341⟩,⟨(R u99 Z2217 99),Z5755,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),Z5000,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1584,(R (R Z5493 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u62 Z2367 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3351,(R (R Z7192 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1793 99),Z5589,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2635 u52 52),Z6136,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3589,Z7572,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5248 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2035 40),Z5696,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2854,Z6572,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z402 1),(R Z4927 u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1376,Z5433,Z1376,Z1376⟩,⟨Z2245,Z5775,Z2245,Z2245⟩,⟨(R (R Z3092 u52 52) u64 64),Z6893,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z606,Z5016,Z606,Z606⟩,⟨Z1641,(R Z5518 u93 93),Z1641,Z1641⟩,⟨(R (R Z2448 u109 109) u127 127),Z5869,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3390,(R Z7254 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u40 Z1836 40),Z5608,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2661,Z6232,Z2661,Z2661⟩,⟨Z3663,(R Z7651 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4193 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,(R (R (R Z5267 u63 63) u86 86) u127 127),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R (R Z5716 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2909,(R Z6712 u52 52),Z2909,Z2909⟩⟩,⟨⟨(R Z462 u12 12),(R Z4958 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1426 76),Z5452,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2276,Z5796,Z2276,Z2276⟩,⟨(R u62 Z3191 62),Z6965,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z654,(R (R (R Z5035 u63 63) u109 109) u127 127),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5539 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u80 80),Z5988,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3451,Z7326,Z3451,Z3451⟩⟩,⟨⟨Z932,(R Z5174 u84 84),Z932,Z932⟩,⟨Z1888,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1888,Z1888⟩,⟨Z2719,(R Z6316 u80 80),Z2719,Z2719⟩,⟨Z3716,(R Z7733 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7775,(R u1 Z13 1)⟩,⟨Z1028,(R Z5219 u86 86),Z1028,Z1028⟩,⟨(R u40 Z1937 40),Z5659,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 Z2777 62),Z6460,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4587 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z5293 u86 86),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2177,Z5741,Z2177,Z2177⟩,⟨(R u121 Z2955 121),Z6806,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4986,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1516 62),Z5474,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2316,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2316,Z2316⟩,⟨Z3319,(R Z7078 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5069 u84 84) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,(R Z5568 u93 93),Z1752,Z1752⟩,⟨(R Z2581 u52 52),(R Z6064 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3522,(R (R Z7452 u28 28) u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1092,(R Z5236 u86 86),Z1092,Z1092⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5678,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2825,(R Z6527 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4907 u84 84) u93 93),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1358,(R (R (R Z5311 u63 63) u86 86) u127 127),Z1358,Z1358⟩,⟨(R u99 Z2224 99),(R (R Z5760 u63 63) u127 127),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u57 Z3022 57),(R Z6854 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5004 u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5505 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),(R (R Z5851 u63 63) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z754 u80 80),(R Z5121 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 Z1799 99),Z5595,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2643,Z6168,Z2643,Z2643⟩,⟨Z3610,(R Z7589 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5255 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2042 40),(R (R Z5704 u63 63) u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2863,(R Z6596 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z421 65),(R Z4931 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,Z5438,Z1385,Z1385⟩,⟨Z2253,Z5779,Z2253,Z2253⟩,⟨Z3105,(R Z6899 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z620,(R (R Z5020 u63 63) u127 127),Z620,Z620⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5522 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2452 u127 127),Z5890,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3417,Z7262,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z853 65),(R Z5153 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1852 99),Z5613,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2697,Z6252,Z2697,Z2697⟩,⟨Z3677,(R Z7689 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4251 u63 63) u86 86) u127 127),Z267,Z267⟩,⟨Z1193,(R Z5271 u86 86),Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z5721,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2925 u104 104),(R Z6716 u80 80),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4965 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1433 90),(R Z5456 u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2281 76),(R (R Z5801 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3195 126),(R Z6992 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z658,Z5040,Z658,Z658⟩,⟨Z1724,(R Z5544 u93 93),Z1724,Z1724⟩,⟨Z2507,Z6008,Z2507,Z2507⟩,⟨Z3470,(R Z7353 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z941,(R Z5179 u84 84),Z941,Z941⟩,⟨Z1897,Z5635,Z1897,Z1897⟩,⟨Z2732,(R (R Z6344 u52 52) u80 80),Z2732,Z2732⟩,⟨Z3725,(R (R Z7739 u28 28) u52 52),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R Z7813 u52 52),(R u1 Z17 1)⟩,⟨Z1047,(R (R Z5224 u86 86) u93 93),Z1047,Z1047⟩,⟨Z1959,(R Z5664 u109 109),Z1959,Z1959⟩,⟨(R u62 Z2786 62),Z6484,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5297 u63 63) u86 86) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2187 u122 122),Z5747,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2959 121),Z6817,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4990 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1555,(R Z5481 u109 109),Z1555,Z1555⟩,⟨(R u62 Z2351 62),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,(R Z7143 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),(R Z5096 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1756,Z1756⟩,⟨(R u82 Z2590 82),(R Z6096 u52 52),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3534,(R Z7464 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1100,(R Z5240 u86 86),Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R Z5684 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2831,(R Z6548 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4913 u84 84) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5420 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u99 Z2232 99),(R Z5765 u109 109),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u121 Z3046 121),Z6884,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z592 76),Z5008,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1606,(R Z5510 u93 93),Z1606,Z1606⟩,⟨(R Z2396 u109 109),(R (R Z5859 u63 63) u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3375,(R Z7236 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R Z779 u12 12),(R Z5131 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5600 u109 109),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2647 99),Z6188,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3616,(R (R Z7595 u28 28) u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3877,Z164,Z164⟩,⟨(R u71 Z1163 71),(R Z5259 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2052 40),Z5708,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2874,Z6660,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z428 65),(R Z4935 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z5443,Z1389,Z1389⟩,⟨(R Z2264 u12 12),(R (R Z5785 u63 63) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3121 u122 122),(R Z6922 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z626,Z5025,Z626,Z626⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5530 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2461,Z5950,Z2461,Z2461⟩,⟨Z3427,Z7289,Z3427,Z3427⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5161 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1859,Z5618,Z1859,Z1859⟩,⟨Z2704,Z6272,Z2704,Z2704⟩,⟨Z3692,(R (R Z7695 u28 28) u52 52),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z284,Z4359,Z284,Z284⟩,⟨Z1200,(R (R (R Z5276 u63 63) u86 86) u127 127),Z1200,Z1200⟩,⟨Z2136,(R Z5725 u109 109),Z2136,Z2136⟩,⟨(R Z2929 u104 104),Z6725,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4971 u93 93) u109 109),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1450,Z5461,Z1450,Z1450⟩,⟨Z2285,Z5811,Z2285,Z2285⟩,⟨(R u126 Z3202 126),(R (R Z6999 u28 28) u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z667,(R (R Z5050 u63 63) u127 127),Z667,Z667⟩,⟨Z1734,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1734,Z1734⟩,⟨(R u57 Z2522 57),Z6028,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3479,(R Z7368 u52 52),Z3479,Z3479⟩⟩,⟨⟨Z958,(R Z5187 u84 84),Z958,Z958⟩,⟨(R (R Z1919 u69 69) u109 109),Z5640,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2741,(R Z6409 u28 28),Z2741,Z2741⟩,⟨Z3735,(R Z7745 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R Z7763 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5209 u86 86),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1924,(R (R Z5649 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2766,Z6436,Z2766,Z2766⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4421,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1217,(R Z5283 u86 86),Z1217,Z1217⟩,⟨Z2159,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2159,Z2159⟩,⟨(R u57 Z2942 57),Z6766,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1471,Z5467,Z1471,Z1471⟩,⟨Z2297,(R Z5817 u109 109),Z2297,Z2297⟩,⟨(R u126 Z3303 126),Z7031,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z696,(R (R Z5058 u84 84) u86 86),Z696,Z696⟩,⟨Z1741,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2544 121),Z6040,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3505,(R (R Z7434 u28 28) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R Z5229 u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨(R Z1972 u104 104),Z5670,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2795,(R Z6496 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5303 u86 86),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2210 u35 35),(R (R Z5752 u63 63) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6839 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z535,Z4996,Z535,Z535⟩,⟨(R Z1577 u63 63),Z5490,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2362 62),(R (R Z5842 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3335,Z7185,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5105 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1762,Z1762⟩,⟨Z2613,Z6120,Z2613,Z2613⟩,⟨Z3550,(R Z7483 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3860,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1135 7),(R Z5245 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5692 u63 63) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R Z2850 u63 63),(R (R Z6564 u28 28) u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4924 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5427 u93 93),Z1372,Z1372⟩,⟨Z2242,Z5771,Z2242,Z2242⟩,⟨(R u121 Z3060 121),Z6890,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5013 u109 109),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5515 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2427 u63 63),(R (R Z5865 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3385,(R Z7248 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z833 u18 18),(R Z5138 u84 84),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u40 Z1829 40),Z5605,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2657,Z6220,Z2657,Z2657⟩,⟨Z3637,(R Z7648 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4135 u84 84) u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5264 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5713,Z2083,Z2083⟩,⟨(R u40 Z2888 40),Z6700,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z447,Z4955,Z447,Z447⟩,⟨(R u90 Z1421 90),Z5448,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2273,(R Z5792 u109 109),Z2273,Z2273⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6942 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z5030 u109 109),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5536 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2477 u64 64),(R Z5972 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3445,(R Z7303 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z924,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z924,Z924⟩,⟨Z1877,(R Z5626 u109 109),Z1877,Z1877⟩,⟨(R Z2716 u84 84),(R Z6304 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3710,(R Z7710 u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R Z7767 u28 28),(R u1 Z9 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5214 u86 86) u109 109),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1931,Z5654,Z1931,Z1931⟩,⟨Z2771,Z6448,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z306 7),Z4477,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5289 u86 86) u109 109),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2167,(R (R Z5737 u63 63) u127 127),Z2167,Z2167⟩,⟨(R u57 Z2947 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z505,(R Z4983 u109 109),Z505,Z505⟩,⟨(R u62 Z1509 62),Z5471,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2308,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2308,Z2308⟩,⟨(R Z3315 u127 127),Z7064,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5062 u84 84) u86 86),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1749,(R (R Z5563 u93 93) u109 109),Z1749,Z1749⟩,⟨(R u121 Z2551 121),Z6057,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3515,(R (R Z7449 u28 28) u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z1079,(R (R Z5233 u86 86) u93 93),Z1079,Z1079⟩,⟨(R Z1976 u104 104),Z5674,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2809 126),Z6512,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4731 u63 63) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1352,(R Z5308 u86 86),Z1352,Z1352⟩,⟨(R u99 Z2220 99),Z5757,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3018,(R (R Z6846 u28 28) u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5001 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1585,(R (R Z5498 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u62 Z2368 62),Z5847,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3352,(R Z7198 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R Z5116 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1794 99),(R Z5590 u109 109),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6148,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3591,(R Z7576 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3864,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1143 7),(R Z5251 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2036 40),(R (R Z5697 u63 63) u127 127),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2855,Z6580,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z405 1),(R Z4928 u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1377,Z5434,Z1377,Z1377⟩,⟨Z2247,Z5776,Z2247,Z2247⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6895,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z609,Z5017,Z609,Z609⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5519 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2449 u109 109),(R (R Z5870 u63 63) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3412,(R (R Z7255 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5148 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u99 Z1846 99),Z5610,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2693,(R Z6236 u80 80),Z2693,Z2693⟩,⟨Z3665,Z7654,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4195 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5268 u86 86),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R Z5717 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2911,Z6713,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z467 76),Z4959,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1427,(R (R Z5453 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u76 Z2277 76),Z5798,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3192 62),(R Z6969 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z655,Z5036,Z655,Z655⟩,⟨Z1712,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1712,Z1712⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5992 u28 28),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3452,(R Z7333 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z935,(R Z5175 u84 84),Z935,Z935⟩,⟨Z1893,Z5632,Z1893,Z1893⟩,⟨Z2723,(R Z6328 u80 80),Z2723,Z2723⟩,⟨Z3718,(R Z7735 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7791,(R u1 Z14 1)⟩,⟨Z1032,(R (R (R Z5221 u63 63) u86 86) u127 127),Z1032,Z1032⟩,⟨(R u40 Z1940 40),Z5661,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u62 Z2780 62),Z6464,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4619 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5294 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u122 122),(R (R Z5742 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2956 121),(R Z6808 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4987,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1520 62),Z5475,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2318,(R Z5832 u109 109),Z2318,Z2318⟩,⟨Z3320,(R Z7079 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5070 u84 84) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,(R Z5569 u93 93),Z1753,Z1753⟩,⟨(R (R Z2582 u18 18) u52 52),Z6068,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3528,(R Z7457 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1097 u18 18),(R Z5237 u86 86),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5679 u63 63) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2826,(R Z6528 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z342 7),(R Z4908 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1359,(R (R (R Z5312 u63 63) u86 86) u127 127),Z1359,Z1359⟩,⟨(R u99 Z2226 99),(R Z5761 u109 109),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u57 Z3032 57),Z6857,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z586 76),Z5005,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5507 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),(R (R Z5852 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3359,Z7221,Z3359,Z3359⟩⟩,⟨⟨Z761,(R (R (R Z5126 u63 63) u84 84) u127 127),Z761,Z761⟩,⟨(R u99 Z1805 99),Z5596,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2644,Z6172,Z2644,Z2644⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u7 Z1149 7),(R Z5256 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2044 40),Z5705,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2864,Z6600,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z422 65),(R Z4932 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,Z5439,Z1386,Z1386⟩,⟨Z2254,(R (R Z5782 u63 63) u127 127),Z2254,Z2254⟩,⟨(R Z3118 u122 122),Z6900,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z621,(R Z5021 u109 109),Z621,Z621⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5524 u93 93) u109 109),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5918,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3422,(R Z7263 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),(R Z5154 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1853 99),Z5614,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2698,(R Z6256 u28 28),Z2698,Z2698⟩,⟨Z3689,(R Z7691 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z268,(R Z4313 u93 93),Z268,Z268⟩,⟨Z1195,(R Z5273 u86 86),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z5722,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2926,Z6718,Z2926,Z2926⟩⟩,⟨⟨Z473,(R Z4966 u93 93),Z473,Z473⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5457,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2282,Z5805,Z2282,Z2282⟩,⟨(R u126 Z3197 126),(R Z6993 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z663,(R (R Z5041 u63 63) u127 127),Z663,Z663⟩,⟨Z1726,(R Z5547 u93 93),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6016,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3471,(R Z7354 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z942,(R Z5180 u84 84),Z942,Z942⟩,⟨Z1898,Z5636,Z1898,Z1898⟩,⟨Z2735,(R Z6348 u80 80),Z2735,Z2735⟩,⟨Z3729,(R Z7740 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,Z7837,(R u1 Z18 1)⟩,⟨Z1049,(R (R Z5225 u86 86) u93 93),Z1049,Z1049⟩,⟨Z1960,Z5665,Z1960,Z1960⟩,⟨(R u62 Z2787 62),(R Z6488 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5299 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2188 u122 122),Z5748,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2960 121),Z6828,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4991,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1556,(R Z5482 u109 109),Z1556,Z1556⟩,⟨(R u62 Z2354 62),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3324,(R Z7168 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z719 7),(R Z5100 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1758,Z1758⟩,⟨(R u82 Z2596 82),Z6100,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3545,(R Z7465 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1101 u18 18),(R Z5241 u86 86),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5685 u109 109),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2837,(R Z6553 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z363 71),(R Z4914 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5421 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u99 Z2233 99),(R Z5766 u109 109),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u121 Z3047 121),Z6885,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5009,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1609,(R Z5511 u93 93),Z1609,Z1609⟩,⟨Z2401,Z5860,Z2401,Z2401⟩,⟨Z3376,Z7239,Z3376,Z3376⟩⟩,⟨⟨(R Z780 u12 12),(R Z5133 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5601,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2649 99),Z6192,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3619,(R Z7596 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3878,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1165 71),(R (R Z5260 u86 86) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2053 40),(R Z5709 u109 109),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z2875 u127 127),Z6664,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4936 u63 63) u86 86) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5444,Z1390,Z1390⟩,⟨(R Z2267 u12 12),Z5786,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3123 u122 122),Z6923,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5026,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u65 Z1692 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u40 Z2463 40),Z5956,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3428,Z7291,Z3428,Z3428⟩⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R Z5164 u63 63) u84 84) u127 127),(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R u82 Z913 82) u84 84) u86 86)⟩,⟨Z1860,Z5619,Z1860,Z1860⟩,⟨Z2706,Z6284,Z2706,Z2706⟩,⟨Z3694,(R Z7696 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4365 u63 63) u127 127),Z288,Z288⟩,⟨Z1203,(R Z5278 u86 86),Z1203,Z1203⟩,⟨Z2141,(R Z5726 u109 109),Z2141,Z2141⟩,⟨(R Z2930 u104 104),Z6748,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4972 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1459,(R (R Z5463 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u76 Z2286 76),(R (R Z5813 u63 63) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3207 126),Z7003,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z675,Z5051,Z675,Z675⟩,⟨Z1735,(R (R Z5551 u93 93) u109 109),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6029,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3498,Z7392,Z3498,Z3498⟩⟩,⟨⟨Z961,(R (R (R Z5189 u63 63) u84 84) u127 127),Z961,Z961⟩,⟨(R Z1920 u69 69),(R (R Z5642 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2744,(R Z6411 u28 28),Z2744,Z2744⟩,⟨Z3737,(R (R Z7746 u28 28) u52 52),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R (R Z7764 u28 28) u52 52),(R u1 Z5 1)⟩,⟨Z976,(R Z5211 u86 86),Z976,Z976⟩,⟨(R u40 Z1925 40),(R (R Z5651 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2767,Z6440,Z2767,Z2767⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4453,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1228,(R (R (R Z5284 u63 63) u86 86) u127 127),Z1228,Z1228⟩,⟨Z2161,Z5732,Z2161,Z2161⟩,⟨(R u57 Z2943 57),Z6767,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z484,Z4980,Z484,Z484⟩,⟨Z1472,Z5468,Z1472,Z1472⟩,⟨Z2299,(R Z5819 u109 109),Z2299,Z2299⟩,⟨(R u126 Z3304 126),(R Z7032 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5059 u84 84) u86 86) u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1743,(R (R Z5559 u93 93) u109 109),Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z6044 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3506,(R (R Z7444 u28 28) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R Z5230 u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,⟨(R Z1973 u104 104),(R (R Z5671 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2800 126),Z6497,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z334,Z4709,Z334,Z334⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5304 u86 86),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2212,(R Z5753 u109 109),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z545 u67 67),Z4998,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1578 u63 63),Z5491,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2364 62),Z5843,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3337,(R Z7186 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5111 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5587,Z1763,Z1763⟩,⟨Z2626,Z6124,Z2626,Z2626⟩,⟨Z3572,(R (R Z7484 u52 52) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5246 u63 63) u86 86) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z5694,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2851 u63 63),(R Z6565 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4925 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1373,Z1373⟩,⟨Z2243,Z5772,Z2243,Z2243⟩,⟨(R Z3069 u127 127),(R Z6891 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5014,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5516 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2432,(R (R Z5867 u63 63) u127 127),Z2432,Z2432⟩,⟨Z3386,(R Z7249 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5141 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u40 Z1831 40),Z5606,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u99 Z2658 99),Z6224,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3641,(R Z7649 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5265 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z5714,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6704 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z458,Z4956,Z458,Z458⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5450,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2274,(R Z5794 u109 109),Z2274,Z2274⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z652,(R Z5032 u109 109),Z652,Z652⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5537 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2501 u104 104),Z5980,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z926,(R Z5172 u84 84),Z926,Z926⟩,⟨Z1879,(R Z5627 u109 109),Z1879,Z1879⟩,⟨(R Z2717 u84 84),(R Z6308 u80 80),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3712,(R Z7728 u52 52),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R (R Z7768 u28 28) u52 52),(R u1 Z11 1)⟩,⟨Z1023,(R Z5215 u86 86),Z1023,Z1023⟩,⟨(R u40 Z1935 40),(R Z5655 u109 109),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2772,Z6452,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z308 7),Z4485,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1232 u86 86),(R (R (R (R Z5291 u63 63) u86 86) u109 109) u127 127),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2171,Z5739,Z2171,Z2171⟩,⟨(R u57 Z2948 57),(R Z6789 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z512,Z4984,Z512,Z512⟩,⟨(R u62 Z1510 62),(R (R Z5472 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2310,(R Z5824 u109 109),Z2310,Z2310⟩,⟨Z3317,(R (R Z7072 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5063 u84 84) u86 86),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1750,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1750,Z1750⟩,⟨Z2560,Z6059,Z2560,Z2560⟩,⟨Z3517,(R (R Z7450 u28 28) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1080,(R (R (R (R Z5234 u63 63) u86 86) u93 93) u127 127),Z1080,Z1080⟩,⟨Z1977,Z5676,Z1977,Z1977⟩,⟨(R u126 Z2812 126),Z6520,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4904 u84 84) u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1353,(R (R (R Z5309 u63 63) u86 86) u127 127),Z1353,Z1353⟩,⟨Z2222,Z5758,Z2222,Z2222⟩,⟨(R u57 Z3020 57),(R Z6847 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z580 76),Z5002,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1600 u93 93),(R (R Z5502 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2386 126),(R (R Z5849 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R (R Z7200 u52 52) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R Z5117 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1796 99),Z5591,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2640,Z6156,Z2640,Z2640⟩,⟨Z3593,(R Z7578 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5252 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2038 40),Z5698,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2857,Z6588,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4929 u86 86) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5436,Z1379,Z1379⟩,⟨Z2248,Z5777,Z2248,Z2248⟩,⟨(R (R Z3094 u28 28) u64 64),Z6897,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z615,Z5018,Z615,Z615⟩,⟨(R Z1654 u94 94),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5871 u63 63) u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3413,(R Z7256 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5149 u84 84) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1847 99),Z5611,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2694,Z6244,Z2694,Z2694⟩,⟨Z3670,Z7657,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,(R Z4243 u86 86),Z247,Z247⟩,⟨Z1187,(R (R Z5269 u86 86) u109 109),Z1187,Z1187⟩,⟨(R u121 Z2112 121),Z5718,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2913,Z6714,Z2913,Z2913⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4960,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u76 Z1430 76),Z5454,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),Z5799,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3193 62),(R Z6972 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z656,Z5037,Z656,Z656⟩,⟨Z1714,(R Z5542 u93 93),Z1714,Z1714⟩,⟨(R (R Z2505 u80 80) u104 104),Z5996,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3458,(R Z7341 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z938,(R Z5176 u84 84),Z938,Z938⟩,⟨Z1894,Z5633,Z1894,Z1894⟩,⟨Z2726,(R Z6336 u80 80),Z2726,Z2726⟩,⟨Z3719,(R Z7737 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7792 u52 52),(R u1 Z15 1)⟩,⟨Z1044,(R (R Z5222 u86 86) u93 93),Z1044,Z1044⟩,⟨Z1949,(R (R Z5662 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u62 Z2781 62),Z6472,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4627 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),(R Z5295 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2185 u122 122),Z5743,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2957 121),Z6810,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4988,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1553,Z5478,Z1553,Z1553⟩,⟨Z2320,(R Z5833 u109 109),Z2320,Z2320⟩,⟨Z3321,(R Z7097 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1754,Z1754⟩,⟨(R (R Z2584 u18 18) u52 52),Z6080,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3530,(R Z7458 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u18 18),(R Z5238 u86 86),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1992 7),(R Z5681 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2828,Z6532,Z2828,Z2828⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4909 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1360,(R Z5418 u93 93),Z1360,Z1360⟩,⟨Z2228,(R Z5763 u109 109),Z2228,Z2228⟩,⟨(R u57 Z3033 57),(R Z6861 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z587 76),Z5006,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1604 u127 127),(R (R Z5508 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),(R (R Z5856 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,Z7226,Z3372,Z3372⟩⟩,⟨⟨Z774,(R Z5127 u84 84),Z774,Z774⟩,⟨(R u99 Z1808 99),(R (R Z5597 u63 63) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2645 99),(R Z6176 u80 80),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3614,(R Z7593 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1158 71),(R (R (R Z5257 u63 63) u86 86) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2047 40),(R (R Z5706 u63 63) u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2872 u127 127),Z6608,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4933 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,Z5440,Z1387,Z1387⟩,⟨Z2256,Z5783,Z2256,Z2256⟩,⟨(R Z3119 u122 122),Z6901,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z623,Z5022,Z623,Z623⟩,⟨Z1659,(R Z5526 u93 93),Z1659,Z1659⟩,⟨Z2454,Z5930,Z2454,Z2454⟩,⟨Z3424,Z7264,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1854 99),Z5615,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2700,Z6260,Z2700,Z2700⟩,⟨Z3690,(R Z7693 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z269,Z4319,Z269,Z269⟩,⟨Z1197,(R Z5274 u86 86),Z1197,Z1197⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2927 u104 104),(R Z6721 u28 28),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4968 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u76 Z1439 76),Z5458,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2283 76),(R (R Z5806 u63 63) u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3198 126),(R Z6995 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z664,Z5043,Z664,Z664⟩,⟨Z1727,(R Z5548 u93 93),Z1727,Z1727⟩,⟨(R u57 Z2512 57),Z6020,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3472,(R (R Z7360 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨Z943,(R (R (R Z5182 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨Z1900,(R (R Z5637 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2738,Z6404,Z2738,Z2738⟩,⟨Z3732,(R Z7742 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7849 u52 52),(R u65 Z21 65)⟩,⟨Z1062,(R (R Z5226 u86 86) u93 93),Z1062,Z1062⟩,⟨Z1968,Z5666,Z1968,Z1968⟩,⟨(R u62 Z2789 62),Z6492,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4671 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5300 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R (R Z5749 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u121 Z2961 121),(R Z6829 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4992,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1558,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1558,Z1558⟩,⟨(R u62 Z2356 62),Z5838,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,Z7175,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,(R Z5581 u93 93),Z1759,Z1759⟩,⟨(R u82 Z2599 82),Z6104,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3546,(R (R Z7466 u52 52) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3854,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1102 u18 18),(R Z5242 u86 86),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2018 71),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2847 u63 63),(R Z6555 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R (R Z5423 u93 93) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2234,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2234,Z2234⟩,⟨(R u121 Z3048 121),(R Z6886 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5010,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1614,(R Z5512 u93 93),Z1614,Z1614⟩,⟨Z2402,(R (R Z5861 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3380,Z7244,Z3380,Z3380⟩⟩,⟨⟨(R Z783 u12 12),(R Z5135 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5602,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2651 99),(R Z6196 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3620,(R Z7628 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3879,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1167 71),(R Z5261 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2054 40),Z5710,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z2876 u127 127),(R Z6668 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4952 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5445,Z1391,Z1391⟩,⟨Z2269,(R (R Z5787 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3124,Z6928,Z3124,Z3124⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5027,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5532 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2467,Z5960,Z2467,Z2467⟩,⟨Z3430,(R Z7294 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z917,(R (R Z5165 u84 84) u109 109),Z917,Z917⟩,⟨Z1864,Z5622,Z1864,Z1864⟩,⟨Z2709,(R Z6288 u52 52),Z2709,Z2709⟩,⟨Z3696,Z7699,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4367 u63 63) u127 127),Z291,Z291⟩,⟨Z1205,(R Z5279 u86 86),Z1205,Z1205⟩,⟨Z2147,(R Z5728 u109 109),Z2147,Z2147⟩,⟨(R u57 Z2938 57),(R Z6749 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4973 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1461,Z5464,Z1461,Z1461⟩,⟨(R u76 Z2287 76),Z5814,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7007 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z676,(R (R Z5053 u63 63) u127 127),Z676,Z676⟩,⟨Z1736,(R Z5552 u93 93),Z1736,Z1736⟩,⟨(R u121 Z2538 121),Z6031,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3500,(R Z7393 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5191 u63 63) u84 84) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1921 u69 69) u109 109),Z5643,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2757,(R Z6412 u28 28),Z2757,Z2757⟩,⟨Z3739,(R Z7747 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R Z7765 u28 28),(R u1 Z6 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5212 u86 86),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u40 Z1926 40),(R (R Z5652 u63 63) u127 127),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2769,(R Z6443 u52 52),Z2769,Z2769⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R Z4467 u63 63) u127 127),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5285 u86 86) u109 109),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2162,Z5734,Z2162,Z2162⟩,⟨(R u57 Z2945 57),(R Z6769 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4981,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1473,Z5469,Z1473,Z1473⟩,⟨Z2304,(R Z5820 u109 109),Z2304,Z2304⟩,⟨(R u126 Z3305 126),(R Z7058 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5060 u84 84) u86 86),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1744,(R (R Z5561 u93 93) u109 109),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6052,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3509,(R (R Z7445 u28 28) u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R Z5231 u86 86) u93 93),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R Z1974 u104 104),(R Z5672 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2803 126),Z6500,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4711,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5306 u63 63) u86 86) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2213 u35 35),Z5754,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6844 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4999,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1579 u63 63),Z5492,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2365 62),Z5844,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3339,(R Z7189 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5113 u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,Z5588,Z1764,Z1764⟩,⟨Z2631,Z6128,Z2631,Z2631⟩,⟨Z3579,(R Z7568 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3862,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1139 7),(R Z5247 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2032 40),Z5695,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2852,(R Z6568 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z398 1),(R Z4926 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5431,Z1375,Z1375⟩,⟨Z2244,(R (R Z5773 u63 63) u127 127),Z2244,Z2244⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨Z1637,(R Z5517 u93 93),Z1637,Z1637⟩,⟨Z2434,(R (R Z5868 u63 63) u127 127),Z2434,Z2434⟩,⟨Z3388,(R Z7251 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5145 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1833,(R (R Z5607 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u99 Z2659 99),(R Z6228 u52 52),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3661,(R (R Z7650 u28 28) u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5266 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z5715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,Z6708,Z2908,Z2908⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4957,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 Z1424 90),Z5451,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2275 76),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3181 62),Z6963,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z653,(R Z5033 u109 109),Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5538 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2502 u80 80) u104 104),Z5984,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3449,Z7324,Z3449,Z3449⟩⟩,⟨⟨Z928,(R Z5173 u84 84),Z928,Z928⟩,⟨Z1885,(R Z5628 u109 109),Z1885,Z1885⟩,⟨(R Z2718 u84 84),(R (R Z6312 u28 28) u80 80),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3713,(R Z7732 u52 52),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7772,(R u1 Z12 1)⟩,⟨Z1025,(R Z5216 u86 86),Z1025,Z1025⟩,⟨(R u40 Z1936 40),Z5656,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u62 Z2774 62),(R Z6456 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4487,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1233 u84 84),(R Z5292 u86 86),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2173,Z5740,Z2173,Z2173⟩,⟨(R u121 Z2954 121),(R Z6792 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4985,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1515 62),(R Z5473 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2313,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2313,Z2313⟩,⟨Z3318,(R Z7073 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z705,(R (R Z5067 u84 84) u86 86),Z705,Z705⟩,⟨Z1751,(R Z5566 u93 93),Z1751,Z1751⟩,⟨Z2566,Z6060,Z2566,Z2566⟩,⟨Z3519,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,(R Z5235 u86 86),Z1084,Z1084⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5677,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 Z2815 126),Z6524,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4906 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,(R Z5310 u86 86),Z1355,Z1355⟩,⟨(R u99 Z2223 99),Z5759,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u57 Z3021 57),Z6852,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z581 76),Z5003,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5503,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2388 126),Z5850,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,Z7215,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),(R Z5120 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1797 99),Z5592,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2642 99),Z6160,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3609,(R Z7588 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5254 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2041 40),(R (R Z5701 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2858,Z6592,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z418 65),(R Z4930 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5437,Z1384,Z1384⟩,⟨Z2250,(R (R Z5778 u63 63) u127 127),Z2250,Z2250⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6898,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z618,Z5019,Z618,Z618⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5521 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5872 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3415,Z7261,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z851 65),(R Z5150 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1848 99),Z5612,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2695,Z6248,Z2695,Z2695⟩,⟨Z3672,(R Z7688 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z259,(R (R (R Z4249 u63 63) u86 86) u127 127),Z259,Z259⟩,⟨Z1191,(R Z5270 u86 86),Z1191,Z1191⟩,⟨(R u121 Z2117 121),Z5719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2917,Z6715,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z470 76),Z4963,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5455,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2279,Z5800,Z2279,Z2279⟩,⟨(R (R u62 Z3194 62) u64 64),Z6976,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z657,Z5038,Z657,Z657⟩,⟨Z1723,(R (R Z5543 u93 93) u109 109),Z1723,Z1723⟩,⟨(R (R Z2506 u80 80) u104 104),Z6000,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3469,Z7344,Z3469,Z3469⟩⟩,⟨⟨Z940,(R (R (R Z5177 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨Z1895,Z5634,Z1895,Z1895⟩,⟨Z2729,(R Z6340 u80 80),Z2729,Z2729⟩,⟨Z3722,(R Z7738 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7812,(R u1 Z16 1)⟩,⟨Z1046,(R (R Z5223 u86 86) u93 93),Z1046,Z1046⟩,⟨Z1957,Z5663,Z1957,Z1957⟩,⟨(R u62 Z2783 62),Z6480,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4639 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5296 u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2186 u122 122),(R (R Z5746 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2958 121),Z6812,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z519,Z4989,Z519,Z519⟩,⟨Z1554,(R (R Z5480 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2348,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2348,Z2348⟩,⟨Z3322,(R (R Z7135 u28 28) u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z714 7),(R Z5095 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R Z5573 u93 93),Z1755,Z1755⟩,⟨(R (R Z2586 u18 18) u52 52),Z6092,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3531,(R (R Z7459 u52 52) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1099 u18 18),(R (R Z5239 u86 86) u109 109),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u7 Z1993 7),(R Z5683 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2829,(R Z6536 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4911 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1361,(R Z5419 u93 93),Z1361,Z1361⟩,⟨(R u99 Z2230 99),(R Z5764 u109 109),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u57 Z3034 57),(R Z6879 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z588 76),Z5007,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5509 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),Z5857,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,Z7232,Z3373,Z3373⟩⟩,⟨⟨Z778,(R Z5128 u84 84),Z778,Z778⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5598,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2646,Z6184,Z2646,Z2646⟩,⟨Z3615,(R Z7594 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3876,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1161 71),(R Z5258 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2048 40),(R (R Z5707 u63 63) u127 127),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2873 u127 127),Z6628,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4934 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R (R Z5442 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2259,Z5784,Z2259,Z2259⟩,⟨(R Z3120 u122 122),Z6919,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z625,Z5023,Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z5529 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u40 Z2459 40),Z5942,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3425,Z7287,Z3425,Z3425⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5158 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1858,(R (R Z5616 u63 63) u127 127),Z1858,Z1858⟩,⟨Z2703,Z6264,Z2703,Z2703⟩,⟨Z3691,(R Z7694 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z270,Z4327,Z270,Z270⟩,⟨Z1199,(R Z5275 u86 86),Z1199,Z1199⟩,⟨(R Z2131 u109 109),(R (R Z5724 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2928 u104 104),Z6723,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4969 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1449,Z5459,Z1449,Z1449⟩,⟨(R u76 Z2284 76),(R (R Z5810 u63 63) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3201 126),(R Z6997 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z666,(R (R Z5046 u63 63) u127 127),Z666,Z666⟩,⟨Z1729,(R Z5549 u93 93),Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z6024 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3475,Z7367,Z3475,Z3475⟩⟩,⟨⟨Z954,(R (R (R Z5186 u63 63) u84 84) u127 127),Z954,Z954⟩,⟨Z1903,Z5639,Z1903,Z1903⟩,⟨Z2740,Z6408,Z2740,Z2740⟩,⟨Z3733,(R Z7744 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7851 u52 52),(R u65 Z22 65)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z5227 u86 86) u93 93) u109 109),(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,⟨Z1969,Z5668,Z1969,Z1969⟩,⟨(R u62 Z2790 62),(R Z6493 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4689 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5301 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2193,Z5750,Z2193,Z2193⟩,⟨(R u121 Z2962 121),Z6831,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4993,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1559,Z5488,Z1559,Z1559⟩,⟨(R u62 Z2358 62),Z5839,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,(R Z7178 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5102 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1760,Z1760⟩,⟨(R u82 Z2602 82),Z6108,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3547,(R Z7475 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5243 u86 86),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5689,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,(R Z6556 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4922 u86 86),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1369,(R Z5424 u93 93),Z1369,Z1369⟩,⟨(R u99 Z2235 99),Z5768,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u121 Z3058 121),Z6888,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5011 u63 63) u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1620,(R (R Z5513 u93 93) u109 109),Z1620,Z1620⟩,⟨(R Z2425 u63 63),(R (R Z5862 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3382,Z7245,Z3382,Z3382⟩⟩,⟨⟨Z811,(R Z5136 u84 84),Z811,Z811⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5603,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2655 99),Z6200,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3633,(R Z7644 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3881,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1169 71),(R Z5262 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2055 40),Z5711,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2877 u127 127),Z6672,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z436,Z4953,Z436,Z436⟩,⟨Z1392,(R Z5446 u109 109),Z1392,Z1392⟩,⟨Z2270,(R (R Z5788 u63 63) u127 127),Z2270,Z2270⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6936 u28 28) u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R Z5028 u63 63) u127 127),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u40 Z2469 40),Z5964,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3441,(R (R Z7297 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨Z919,(R (R Z5168 u84 84) u109 109),Z919,Z919⟩,⟨(R Z1870 u104 104),(R (R Z5624 u63 63) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2714 u84 84),Z6292,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3707,Z7702,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R Z4411 u93 93),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1206,(R Z5281 u86 86),Z1206,Z1206⟩,⟨Z2151,(R Z5729 u109 109),Z2151,Z2151⟩,⟨(R u57 Z2939 57),Z6751,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4975 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1469,(R Z5465 u109 109),Z1469,Z1469⟩,⟨(R u76 Z2288 76),(R (R Z5815 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3301 126),Z7023,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z677,(R (R Z5055 u63 63) u127 127),Z677,Z677⟩,⟨Z1739,(R Z5556 u93 93),Z1739,Z1739⟩,⟨(R u121 Z2541 121),Z6032,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,(R (R Z7413 u28 28) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z5646 u63 63) u127 127),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2758,Z6416,Z2758,Z2758⟩,⟨Z3741,(R Z7756 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39004 ok39004)
