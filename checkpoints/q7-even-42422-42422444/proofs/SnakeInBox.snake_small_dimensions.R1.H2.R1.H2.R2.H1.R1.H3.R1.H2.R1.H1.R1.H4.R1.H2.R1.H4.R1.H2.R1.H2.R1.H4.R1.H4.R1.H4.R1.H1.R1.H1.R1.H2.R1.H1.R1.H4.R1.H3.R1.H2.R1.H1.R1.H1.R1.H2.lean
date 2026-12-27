import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32384 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 118759604551750) (lf 90117)) (node (lf 125905692565667) (lf 981879282807078956) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832771213) (lf 1130500272888872972) (lf 14832771213) (lf 14832771213)) (node (lf 7047274597) (lf 765688905285664780) (lf 7047274597) (lf 7047274597))) (node (node (lf 1663115) (lf 819740903416971292) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 9150539923744552026166) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960776315076) (lf 1130525563401519142) (lf 120960776315076) (lf 120960776315076)) (node (lf 7315529777) (lf 936839987327189012) (lf 7315529777) (lf 7315529777))) (node (node (lf 945853788618670227) (lf 126452897726528) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622839) (lf 981901273039798336) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625001034) (lf 8559919828922833928200) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 893021) (lf 855777398023864346) (lf 893021) (lf 893021))) (node (node (lf 51129505521685) (lf 8412535038512355262492) (lf 51129505521685) (lf 51129505521685)) (node (lf 125908377182341) (lf 8412724220483030745172) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345490649) (lf 7453232278088559411208) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277089) (lf 909831589474156582) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3359079) (lf 127556100358214) (lf 1597575)) (node (lf 1035927981061849222) (lf 8043744281021662281772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 138001058545686) (lf 6375989323) (lf 6375989323)) (node (lf 860233) (lf 855768600991186956) (lf 860233) (lf 860233))) (node (node (lf 647185) (lf 1116978478823964700) (lf 647185) (lf 647185)) (node (lf 401453) (lf 1026920777712959542) (lf 401453) (lf 401453)) (node (lf 122610110881943) (lf 138000521019440) (lf 122610110881943) (lf 122610110881943)) (node (lf 13651122103079349665842) (lf 118753161953300) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14429905047) (lf 116557293109332) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 1117012562409111616) (lf 4362575931) (lf 4362575931)) (node (lf 6241820701) (lf 1071931485487005704) (lf 6241820701) (lf 6241820701)) (node (lf 17249009888) (lf 8560036935707285307424) (lf 17249009888) (lf 17249009888))) (node (node (lf 10805829787) (lf 1026906483658850332) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 9150593984532266614870) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445746396616225063072) (lf 7453277314084833198088) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3359035) (lf 8781623047872106397734) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 1071984262045827142) (lf 2483200005)) (node (lf 1400875) (lf 1116987273641803820) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 1130514567479771162) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13355938164705535475754) (lf 8560036924712169029644) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1187857) (lf 900819985864507403) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 8486403096093294919738) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 138002669486160) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147495) (lf 6494001593950499291158) (lf 8121147495) (lf 8121147495))) (node (node (lf 118759605141640) (lf 1117012563684425818) (lf 118759605141640) (lf 118759605141640)) (node (lf 175926222913568) (lf 9150539933640156676168) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338135) (lf 6125012661583527231496) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 7674593222366639472676) (lf 3178761) (lf 3178761))) (node (node (lf 10625756950164884652048) (lf 8265105201110486532124) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99135754527527676485861384) (lf 1117012562409242714) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 59930430971973) (lf 999903580008464392) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227973) (lf 1044936280431722544) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 100062672191542) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1130496975964553252) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 999881586956746772) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456905) (lf 954865384644313146) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 1008908578226700346) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885015) (lf 1044957167193227358) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164312) (lf 7674728322658879438870) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102815008776339) (lf 136348502524010) (lf 102815008776339) (lf 102815008776339)) (node (lf 11953868501719538221060) (lf 1026930673317609544) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1008928926440472734) (lf 7674566185375712411656) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195157) (lf 828759099599880230) (lf 3195157) (lf 3195157))) (node (node (lf 3422871587) (lf 1116978477548781596) (lf 3422871587) (lf 3422871587)) (node (lf 12175256455500754599946) (lf 138001058430984) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731273252903) (lf 8191264170624869285896) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 8560226095687728234544) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 936859785516154954) (lf 286731)) (node (lf 125905692565637) (lf 1116987273641459756) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472298791108) (lf 1130514566540247052) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7047274569) (lf 882782497342128140) (lf 7047274569) (lf 7047274569))) (node (node (lf 9887652990688889487364) (lf 963856091493089308) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693858444) (lf 8486466144289054965814) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 138001461362730) (lf 52232775720983) (lf 52232775720983)) (node (lf 1657385143260282928) (lf 96761721258004) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1243039678052057092) (lf 9329000512) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1414163272303001642) (lf 116555346772032) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610245001371) (lf 738665108095533064) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105595) (lf 909831588668850202) (lf 2105595) (lf 2105595))) (node (node (lf 87971467575436) (lf 7379535384781250838556) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630687899719) (lf 1026937270387376212) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490593) (lf 8560036922513145774088) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457321) (lf 882796791127900198) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3391851) (lf 1044957172092174430) (lf 1335443)) (node (lf 2617548809) (lf 9150548925446248644652) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 1130514567211335702) (lf 7449862223) (lf 7449862223)) (node (lf 136904835915977) (lf 828750301761896460) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647215) (lf 954857688062918700) (lf 647215) (lf 647215)) (node (lf 11879678096) (lf 900822184887844922) (lf 11879678096) (lf 11879678096)) (node (lf 999917878962176150) (lf 1044931878425788464) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2023603) (lf 972891874627551252) (lf 2023603) (lf 2023603))) (node (node (lf 14563942551) (lf 1008923973335646294) (lf 14563942551) (lf 14563942551)) (node (lf 4362575901) (lf 1117015860944044096) (lf 4362575901) (lf 4362575901)) (node (lf 1810651) (lf 6124994647185017716744) (lf 1810651) (lf 1810651)) (node (lf 3219847) (lf 7674638256163890004000) (lf 3219847) (lf 3219847))) (node (node (lf 10671579287) (lf 7896107269240841109532) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 1035945569153761366) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778806339) (lf 104465953783816) (lf 6778806339) (lf 6778806339)) (node (lf 3506491) (lf 104465954062378) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 8781695132953935151192) (lf 11074084997)) (node (lf 58827831861283) (lf 8043618185729653817398) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101206673) (lf 1130494776672829472) (lf 15101206673) (lf 15101206673)) (node (lf 7315742765) (lf 7674638245168773726220) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957261) (lf 981884783385329718) (lf 5435957261) (lf 5435957261)) (node (lf 12416606373) (lf 954865382698156090) (lf 12416606373) (lf 12416606373)) (node (lf 12691792317210438565960) (lf 138004682752110) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 974935) (lf 7674593214670058078230) (lf 974935) (lf 974935))) (node (node (lf 32437539397651) (lf 1035951068926492768) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033730115) (lf 8486466154184659615816) (lf 5033730115) (lf 5033730115)) (node (lf 6376087639) (lf 7453178234893030866952) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 7231916400593078714404) (lf 3326217) (lf 3326217))) (node (node (lf 10805829789) (lf 8265123215508996046876) (lf 10805829789) (lf 10805829789)) (node (lf 128107668906181) (lf 9150621011627589025888) (lf 128107668906181) (lf 128107668906181)) (node (lf 107598678076771388835266596) (lf 7453367386077380771848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 999903582692818992) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4899086345) (lf 3383707) (lf 4899086345) (lf 4899086345)) (node (lf 33538393350181) (lf 8043681236124437119030) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 1130514568150859812) (lf 1744981) (lf 1744981)) (node (lf 61030076833839) (lf 101165807435796) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027202705) (lf 102263910383674) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 1035930175990972474) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762026697) (lf 5903588682303826657288) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775456473) (lf 1071939182068809750) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043492070650799079562) (lf 8043555121041219354652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13490495683) (lf 1117002666804592712) (lf 13490495683) (lf 13490495683)) (node (lf 53332690051105) (lf 6125057697579801018376) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211543) (lf 7969786164642314584102) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 8043600165833586163756) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 1130514566271811592) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798886) (lf 8781587002582412951560) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 107764891713604) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 999917876880851032) (lf 1106053)) (node (lf 3691307043) (lf 8486403088396713525292) (lf 3691307043) (lf 3691307043)) (node (lf 1062970471896088716) (lf 137999446966292) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121032805) (lf 972854491231715340) (lf 8121032805) (lf 8121032805))) (node (node (lf 11611021453) (lf 1026906486007955484) (lf 11611021453) (lf 11611021453)) (node (lf 3154468903) (lf 8412697182392592056374) (lf 3154468903) (lf 3154468903)) (node (lf 65427317907479) (lf 1130517867088445482) (lf 65427317907479) (lf 65427317907479)) (node (lf 958547) (lf 12348604436) (lf 958547) (lf 958547))) (node (node (lf 47832447049751) (lf 1026930675263766600) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276715) (lf 1026938369496236096) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224362949183415074970) (lf 104462731608072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105565) (lf 1071961175254482970) (lf 2105565) (lf 2105565))) (node (node (lf 120957017759884) (lf 8412553052910864777244) (lf 120957017759884) (lf 120957017759884)) (node (lf 98531217821735768226848774) (lf 1117009263874359380) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709622460577) (lf 765686708141637640) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326251) (lf 8560172046994641551398) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3285391) (lf 972885277557702724) (lf 1089541)) (node (lf 7046750217) (lf 981879283881033772) (lf 7046750217) (lf 7046750217)) (node (lf 14966972619) (lf 1130491477735243802) (lf 14966972619) (lf 14966972619)) (node (lf 128108541542600) (lf 6493992581253686394892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302673) (lf 1008900883859898412) (lf 1302673) (lf 1302673)) (node (lf 1450128) (lf 1008908577555349562) (lf 1450128) (lf 1450128)) (node (lf 1108007568553951382) (lf 16845832262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 1044953867785797652) (lf 1859795) (lf 1859795))) (node (node (lf 12416458889) (lf 1035945571099918422) (lf 12416458889) (lf 12416458889)) (node (lf 12819316918) (lf 1117019159478976576) (lf 12819316918) (lf 12819316918)) (node (lf 15101304989) (lf 7231799291609604079624) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 101165807747104) (lf 3285391) (lf 3285391))) (node (node (lf 14966579351) (lf 8486403079600620503068) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 8486511200076538052698) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789635) (lf 936849886690279432) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 1071961176328224810) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 9150422830154240180278) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 138001461280800) (lf 6107603027) (lf 6107603027)) (node (lf 1941733) (lf 1044936278015803404) (lf 1941733) (lf 1941733))) (node (node (lf 3288604689) (lf 1026920779927552054) (lf 3288604689) (lf 3288604689)) (node (lf 1507492) (lf 963872581952913466) (lf 1507492) (lf 1507492)) (node (lf 119311441764553) (lf 138003608223814) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986667575) (lf 7969786155846221561878) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707987) (lf 1035953267949748324) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 8412697192288196706376) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 6051252706886319079432) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260685) (lf 8560081973902582349860) (lf 3260685) (lf 3260685))) (node (node (lf 123705863938193) (lf 9150566931048665137180) (lf 123705863938193) (lf 123705863938193)) (node (lf 119311039013001) (lf 1117019159479009382) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108474179749) (lf 909801896486158344) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 8191237171017337569328) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 900819988146356278) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400632900) (lf 101166210785318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040902862) (lf 792723697592205332) (lf 16040902862) (lf 16040902862))) (node (node (lf 1812111379) (lf 116557292929088) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 963880277192015936) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 828739306377019400) (lf 15101272265) (lf 15101272265)) (node (lf 136904835801273) (lf 8781623039076013375510) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1286173) (lf 9150359765465805717532) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 8486466160781729382484) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332555800609) (lf 7674584199774221926408) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162395) (lf 101166210400294) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 9150404810258172526636) (lf 12013854883) (lf 12013854883)) (node (lf 14832771275) (lf 1130525561388253192) (lf 14832771275) (lf 14832771275)) (node (lf 135805324288167) (lf 8560289124092278980616) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408215) (lf 118760007991384) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1071978769453793374) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 8265096202707324796972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1130493676490096662) (lf 5436465223) (lf 5436465223)) (node (lf 8121032805) (lf 828744804203675660) (lf 8121032805) (lf 8121032805))) (node (node (lf 11611119757) (lf 85770967531548) (lf 11611119757) (lf 11611119757)) (node (lf 4362477615) (lf 8412724203990356328502) (lf 4362477615) (lf 4362477615)) (node (lf 103367511405016791359471638) (lf 138001058758704) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974899) (lf 107756837699604) (lf 974899) (lf 974899))) (node (node (lf 10256777044239291965446) (lf 963886877550231636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1126004372998078634) (lf 1008926169741606976) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241869909) (lf 936823494652624904) (lf 6241869909) (lf 6241869909)) (node (lf 25636552814) (lf 828753601639006240) (lf 25636552814) (lf 25636552814))) (node (node (lf 6375612447) (lf 954848888547180572) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 9150566962934502342742) (lf 48933166964805) (lf 48933166964805)) (node (lf 8302034753247350751392) (lf 828759097586614280) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522861) (lf 1044926379994955814) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 999917870841004102) (lf 4630585349)) (node (lf 7046832137) (lf 9150593961442522431532) (lf 7046832137) (lf 7046832137)) (node (lf 53331750412361) (lf 1130500273828397082) (lf 53331750412361) (lf 53331750412361)) (node (lf 59930564976683) (lf 747674508655378444) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302663) (lf 1116987274916986924) (lf 1302663) (lf 1302663)) (node (lf 3959840787) (lf 7822320309438543102010) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 138004682702958) (lf 66526426882133) (lf 66526426882133)) (node (lf 991349) (lf 7231844335302459260950) (lf 991349) (lf 991349))) (node (node (lf 101165808402568) (lf 1008926172358901850) (lf 101165808402568) (lf 101165808402568)) (node (lf 35738221944865) (lf 8265096218100487585864) (lf 35738221944865) (lf 35738221944865)) (node (lf 1826911) (lf 7969669054559328321544) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 1071961175657136160) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293663) (lf 8412670146501176623132) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874249) (lf 1026940568922259546) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 104462732017672) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 882806693846089776) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 102266058326154) (lf 981884780365217846) (lf 102266058326154) (lf 102266058326154)) (node (lf 14698586323) (lf 1130517866417356832) (lf 14698586323) (lf 14698586323)) (node (lf 7449960551) (lf 972854491232124940) (lf 7449960551) (lf 7449960551))) (node (node (lf 10805715085) (lf 1116992772206690358) (lf 10805715085) (lf 10805715085)) (node (lf 1396180759362289702) (lf 981886980462428218) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136904298930391) (lf 1130525565817438282) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 101165136658454) (lf 16577781975) (lf 16577781975))) (node (node (lf 102815008792731) (lf 126453166194790) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734143692867) (lf 8412724213885960978504) (lf 46734143692867) (lf 46734143692867)) (node (lf 1008928926708973774) (lf 855771899257683976) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244303) (lf 936838887815823396) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 1026906484061798428) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249731208) (lf 675614718748180488) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1062977070777794724) (lf 1044909887320539144) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244363) (lf 1071953475719970864) (lf 3244363) (lf 3244363)))) (node (node (node (lf 614411) (lf 117656804573195) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 8265096208204882935862) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573217476) (lf 137999849930790) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7449976881) (lf 792724797103849492) (lf 7449976881) (lf 7449976881))) (node (node (lf 10403111059) (lf 119856096297024) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1035937872303685696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 1121531562716496056) (lf 720660607472500762) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 51129505521691) (lf 7822239228152575868956) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907571875973) (lf 8412697198885266473044) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944727638820388896) (lf 828753600028393480) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326235) (lf 999900283486847014) (lf 3326235) (lf 3326235))) (node (node (lf 8338730055520019054755) (lf 9150422824656682041388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713357) (lf 1130493675819008012) (lf 13624713357) (lf 13624713357)) (node (lf 1108013067185963174) (lf 693631310173995020) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359067) (lf 936856486981271620) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 122058139484230) (lf 155653)) (node (lf 15369281699) (lf 1008900880973955116) (lf 15369281699) (lf 15369281699)) (node (lf 15906513037) (lf 138001461116940) (lf 15906513037) (lf 15906513037)) (node (lf 66527500755045) (lf 792710503452540940) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 837755301926486044) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 8043744286519220420662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 1130534359494672422) (lf 1761367) (lf 1761367)) (node (lf 7047094321) (lf 972868784883023892) (lf 7047094321) (lf 7047094321))) (node (node (lf 46731190509587) (lf 7114063879) (lf 46731190509587) (lf 46731190509587)) (node (lf 2039993) (lf 1008922871206674496) (lf 2039993) (lf 2039993)) (node (lf 12765570287955625000986) (lf 675614712372822024) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 892989) (lf 792718201510559770) (lf 892989) (lf 892989))) (node (node (lf 33537050976269) (lf 8486322014807327686684) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670170696942895236) (lf 8486511196778003169364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025179297) (lf 7674593206973476683784) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 999903582021730342) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3424615) (lf 130854635290694) (lf 1204363)) (node (lf 126456052375686) (lf 8412679162496524402732) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731147) (lf 138001461198870) (lf 7449731147) (lf 7449731147)) (node (lf 8121032777) (lf 693631313126834188) (lf 8121032777) (lf 8121032777))) (node (node (lf 385035) (lf 837764098019508268) (lf 385035) (lf 385035)) (node (lf 4362477613) (lf 9150611981338590085174) (lf 4362477613) (lf 4362477613)) (node (lf 122609976631447) (lf 1130514568956166192) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056439) (lf 122052099489812) (lf 2056439) (lf 2056439))) (node (node (lf 7896026205551422750854) (lf 116557561544788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124077) (lf 1026943867054456896) (lf 4094124077) (lf 4094124077)) (node (lf 12839366271999406669852) (lf 5682272789415183171592) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3162371) (lf 828759099197227040) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 85769021030428) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 8486529212276024311894) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859683) (lf 7674638242969750470664) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 8560289140584953397286) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 8560262142076933308496) (lf 4630683653)) (node (lf 58826892337187) (lf 837769590544482358) (lf 58826892337187) (lf 58826892337187)) (node (lf 15101206735) (lf 1130517866014703642) (lf 15101206735) (lf 15101206735)) (node (lf 13355929156955920744490) (lf 828759097855049740) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1140957193) (lf 954863185621057590) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 900822187169611834) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 138003206357080) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 828753600967917590) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 1441187618913386528) (lf 8043744296414825070664) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690001951) (lf 6272586614173472079880) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516225564) (lf 8486466129995403804700) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 119311039013061) (lf 1026943867457142880) (lf 119311039013061) (lf 119311039013061)) (node (lf 107598678076773038304280644) (lf 1044939576282251272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 1071957878195994672) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 59926672416811) (lf 1116992771199598646) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134419) (lf 792723702222815268) (lf 14430134419) (lf 14430134419)) (node (lf 909391) (lf 101165404733460) (lf 909391) (lf 909391))) (node (node (lf 14026940553) (lf 963872583899070522) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 9150593969139103825978) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493385) (lf 630578715964833800) (lf 123709622493385) (lf 123709622493385)) (node (lf 1693419988264583272) (lf 7969876227838769135638) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120409073901723) (lf 136348770959466) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953940559313576148996) (lf 9150611991234194735176) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1004422578034032798) (lf 8191075019440519381000) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227925) (lf 7231916401692590342182) (lf 3227925) (lf 3227925))) (node (node (lf 6644097059) (lf 6863008545114027376684) (lf 6644097059) (lf 6644097059)) (node (lf 12175328513094792527882) (lf 138001461084168) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61029808365639) (lf 7969930263337716285448) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244369) (lf 8560262124484747264048) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 1044946176573243466) (lf 548875)) (node (lf 15369281669) (lf 7896107278036934131756) (lf 15369281669) (lf 15369281669)) (node (lf 990906280788394124) (lf 1130517865075179532) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 860263) (lf 76970511728652) (lf 860263) (lf 860263))) (node (node (lf 9887652997286160605194) (lf 981870490002604060) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288719403) (lf 963870382929657910) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 1130511270018580522) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657384043480219696) (lf 936845484885409812) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1237015) (lf 136348502523968) (lf 1237015) (lf 1237015)) (node (lf 1414163272303001626) (lf 1117009263874179136) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 9224371956933029675210) (lf 747672307484491784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056429) (lf 972881983452151834) (lf 2056429) (lf 2056429))) (node (node (lf 120957017759898) (lf 7896044218846057807900) (lf 120957017759898) (lf 120957017759898)) (node (lf 98530627489893313900199942) (lf 9150611997831264501844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961617) (lf 8781397851398063046664) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522857) (lf 7674728331454972461094) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3441003) (lf 1071978769856446558) (lf 1597587)) (node (lf 7046750245) (lf 8265123224305089069100) (lf 7046750245) (lf 7046750245)) (node (lf 14027448523) (lf 1130517865746268182) (lf 14027448523) (lf 14027448523)) (node (lf 136904835899593) (lf 855771899526119436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370723245044590002182) (lf 963864887317676076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450156) (lf 954865381221597242) (lf 1450156) (lf 1450156)) (node (lf 9076798002144061571222) (lf 1071953476190060592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056419) (lf 999913472794427412) (lf 2056419) (lf 2056419))) (node (node (lf 12416376969) (lf 1008923970718318603) (lf 12416376969) (lf 12416376969)) (node (lf 4094009373) (lf 125351439925312) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 6493929528659879837704) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 8191147090228696973344) (lf 3227907) (lf 3227907))) (node (node (lf 12819095707) (lf 8043681221830785957916) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 9150621006130030886998) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778806307) (lf 882806691161735176) (lf 6778806307) (lf 6778806307)) (node (lf 3522875) (lf 101166478835754) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 8264979114614571089974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322158224) (lf 1130496975696117792) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 893029) (lf 8560081960708442816524) (lf 893029) (lf 893029))) (node (node (lf 2214731785) (lf 981884783653765174) (lf 2214731785) (lf 2214731785)) (node (lf 12349489316) (lf 9150539925943575281722) (lf 12349489316) (lf 12349489316)) (node (lf 12691900403601495457864) (lf 1130522266879852612) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 974903) (lf 7231916392896497319958) (lf 974903) (lf 974903))) (node (node (lf 50029725442067) (lf 123154362876000) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 963880278534307912) (lf 5033746499) (lf 5033746499)) (node (lf 6376087631) (lf 7674539163777948139528) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 792723699068698660) (lf 3178765) (lf 3178765))) (node (node (lf 15100813471) (lf 8412697168098940895260) (lf 15100813471) (lf 15100813471)) (node (lf 119310502109321) (lf 1117015860944126048) (lf 119310502109321) (lf 119310502109321)) (node (lf 107598678076773038304034852) (lf 7674728314962298044424) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 882802288686039088) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 3408255) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 8265042165009354391606) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 1130525563267301412) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449960527) (lf 104464342319124) (lf 7449960527) (lf 7449960527))) (node (node (lf 7674638256168252833928) (lf 1116994971229945914) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617327796375) (lf 9150620990736868098106) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 6051162634893771505672) (lf 14564368585) (lf 14564368585)) (node (lf 136905775325369) (lf 7969930271034297679894) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618172539944263818) (lf 8264916049926136627228) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907571876035) (lf 8043744303011894837332) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018385) (lf 6493992579054663139336) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227927) (lf 8560081975002093977638) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 8264961094718503436332) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 1130517864806744072) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777123) (lf 8191327221019652587528) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 12752191558) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1044953873154637912) (lf 1138821)) (node (lf 3691372583) (lf 900814490588217388) (lf 3691372583) (lf 3691372583)) (node (lf 1062970472298741900) (lf 16845881364) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7047258185) (lf 999876089398591500) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293049477) (lf 1035913685262712860) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 8486484158687564480566) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 1130525563669954602) (lf 65426780905495) (lf 65426780905495)) (node (lf 958515) (lf 114361557975060) (lf 958515) (lf 958515))) (node (node (lf 10256632915856606773254) (lf 1035937874786959432) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 1035945568885194816) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 882780298318872584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1941725) (lf 6125057710773940551712) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 837755299711893532) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 8412697199984778100822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345441441) (lf 7453250292487068925960) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391789) (lf 909818389160575014) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3375473) (lf 972891874627551302) (lf 872488965)) (node (lf 3288637449) (lf 9150566939844758159404) (lf 3288637449) (lf 3288637449)) (node (lf 16040714443) (lf 1130493676758532122) (lf 16040714443) (lf 16040714443)) (node (lf 136355080093896) (lf 828753600296828940) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 1026915282100977708) (lf 1695889) (lf 1695889)) (node (lf 11879678096) (lf 1026922976333267002) (lf 11879678096) (lf 11879678096)) (node (lf 1777753) (lf 138002266783818) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 1044957166320730132) (lf 1859763) (lf 1859763))) (node (node (lf 14563942537) (lf 1035945571368353878) (lf 14563942537) (lf 14563942537)) (node (lf 12819316894) (lf 136347495776320) (lf 12819316894) (lf 12819316894)) (node (lf 1810645) (lf 675614715594063880) (lf 1810645) (lf 1810645)) (node (lf 3318163) (lf 1044936279357980704) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 900805694495195164) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 1008926170412744794) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369789603) (lf 972878683709308936) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 909820588183830570) (lf 3440961) (lf 3440961)))) (node (node (node (lf 882795696314450053) (lf 3539321) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 94569476931722) (lf 900819985864589366) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 1130511269347491872) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 1044939576550686732) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 9150548933142830039098) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 138004682096710) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130791) (lf 8560081966206000955414) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 125353654567012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 8486484168583169130568) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195727) (lf 6125039683181291503624) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 104465954013220) (lf 3326221) (lf 3326221))) (node (node (lf 1008894837821505680) (lf 8486511165991677591580) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107132035209) (lf 16845881461) (lf 128107132035209) (lf 128107132035209)) (node (lf 1062977070778040516) (lf 936823494653034504) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490121) (lf 936845484885590064) (lf 3490121) (lf 3490121)))) (node (node (node (lf 106507) (lf 85771235328007) (lf 106507) (lf 106507)) (node (lf 90673421238059478307602444) (lf 9150485880549023481910) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 138001058676774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958094) (lf 90164651393044) (lf 1958094) (lf 1958094))) (node (node (lf 3422724115) (lf 117656804573248) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 981894675969933376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 855760904141242376) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410315186392) (lf 8781695096670051434518) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 18143888236565) (lf 6863008536317934354460) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295834821) (lf 963886875604074580) (lf 14295834821) (lf 14295834821)) (node (lf 53332287299617) (lf 8560027915313891016712) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 7379535393577343860780) (lf 15235080355) (lf 15235080355)) (node (lf 15906513099) (lf 137998104690700) (lf 15906513099) (lf 15906513099)) (node (lf 1108016365787996386) (lf 8781650052977196253192) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490135) (lf 122058542874718) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 1071984267011932264) (lf 1138823)) (node (lf 127005875298467) (lf 8412670155297269645356) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1130494776001740822) (lf 6376005711) (lf 6376005711)) (node (lf 7047258185) (lf 7231799293808627335180) (lf 7047258185) (lf 7047258185))) (node (node (lf 6346382602072256233604) (lf 85769020735499) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 401455) (lf 8486511180285328752694) (lf 401455) (lf 401455)) (node (lf 122610110882003) (lf 104465416757296) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 936856480001851412) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 1008922873824018516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998078618) (lf 1026940568519524416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869853) (lf 972852292208459784) (lf 6241869853) (lf 6241869853)) (node (lf 25636552798) (lf 7231871362397781671968) (lf 25636552798) (lf 25636552798))) (node (node (lf 2080595991) (lf 963856087936139292) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 8412724221582542372950) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005191840) (lf 855780695350837256) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3359031) (lf 7969930279830390702118) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1044953867785797702) (lf 1409392645)) (node (lf 1333122667527847972) (lf 1026915280154820652) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5436465225) (lf 138001461231642) (lf 5436465225) (lf 5436465225)) (node (lf 61030076604459) (lf 7453232280287582666764) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 100064886784054) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 7896107285733515526202) (lf 1499315) (lf 1499315)) (node (lf 53332287348809) (lf 138001864179780) (lf 53332287348809) (lf 53332287348809)) (node (lf 958565) (lf 7674566193072293806102) (lf 958565) (lf 958565))) (node (node (lf 118757994446984) (lf 1008926172627337306) (lf 118757994446984) (lf 118757994446984)) (node (lf 175926223011888) (lf 8412670170690432434248) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690034775) (lf 8191029983444245594120) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 6494001601647080685604) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293661) (lf 954848890023739420) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745161) (lf 9150612001129799385178) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930430972003) (lf 909831587460890632) (lf 59930430972003) (lf 59930430972003)) (node (lf 3547567) (lf 101166881488944) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1008906378532094006) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1130525562998865952) (lf 14295916739) (lf 14295916739)) (node (lf 909419) (lf 1044912086343794700) (lf 909419) (lf 909419))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759362289686) (lf 9150566947541339553850) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15101272279) (lf 1130534361910591562) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 936849887629803542) (lf 16577781943) (lf 16577781943))) (node (node (lf 102814874558611) (lf 1117019160485757030) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021443) (lf 1008916274808094792) (lf 55531042021443) (lf 55531042021443)) (node (lf 8265145767599913156766) (lf 7231844327605877866504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687))) (node (node (lf 3422855203) (lf 9150611967044938924060) (lf 3422855203) (lf 3422855203)) (node (lf 1044953874296242312) (lf 1130485978969063432) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1892455) (lf 1071931485487415304) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 7674755358550294872112) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155211) (lf 123154362793995) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 8412670160794827784246) (lf 130303739125925) (lf 130303739125925)) (node (lf 120960776315090) (lf 1130514568285077542) (lf 120960776315090) (lf 120960776315090)) (node (lf 7449944145) (lf 101166210138132) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013723795) (lf 123154362794048) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 109958276907072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189211) (lf 7674476113383164837896) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153058409375531192) (lf 828753601236353050) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 15944730714125) (lf 7896026204447548293148) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369674949) (lf 8486484175180238897236) (lf 15369674949) (lf 15369674949)) (node (lf 123710025212121) (lf 855775197792616456) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178785) (lf 1044936279760633894) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 900814488306450476) (lf 1351717) (lf 1351717)) (node (lf 14832771269) (lf 747674511809495052) (lf 14832771269) (lf 14832771269)) (node (lf 1108016365787996326) (lf 720652908340871180) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3391835) (lf 972885284000301124) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 127555697705030) (lf 548869)) (node (lf 11611185285) (lf 1026915279751872556) (lf 11611185285) (lf 11611185285)) (node (lf 14832672909) (lf 1130511268005314572) (lf 14832672909) (lf 14832672909)) (node (lf 7047274597) (lf 101164465160204) (lf 7047274597) (lf 7047274597))) (node (node (lf 80999653353768227677749252) (lf 954848891969896476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 8265105215404137693238) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775721043) (lf 1130500274902138922) (lf 52232775721043) (lf 52232775721043)) (node (lf 1657385143260479568) (lf 999890383049900052) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1243008891726479364) (lf 9060565056) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1531963) (lf 1026937269984591936) (lf 1531963) (lf 1531963)) (node (lf 12765561280206010400794) (lf 693629111150739464) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 761917) (lf 104465953931290) (lf 761917) (lf 761917))) (node (node (lf 88521223397517) (lf 819740901202378780) (lf 88521223397517) (lf 88521223397517)) (node (lf 47833655337027) (lf 1008922871877861460) (lf 47833655337027) (lf 47833655337027)) (node (lf 141302345490641) (lf 7969741112153366380552) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 1044939578295517222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3457383) (lf 1044949475510779984) (lf 1335435)) (node (lf 1035927981061849222) (lf 8486466138791496826924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1130511268676403222) (lf 6375989319) (lf 6375989319)) (node (lf 136904835916005) (lf 6125039685380314759180) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385031) (lf 94567328645164) (lf 385031) (lf 385031)) (node (lf 532529) (lf 9150620988537844842550) (lf 532529) (lf 532529)) (node (lf 135804653068439) (lf 1130517867491098672) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023651) (lf 127550328717332) (lf 2023651) (lf 2023651))) (node (node (lf 10805764233) (lf 1117009264881107028) (lf 10805764233) (lf 10805764233)) (node (lf 4094124061) (lf 1035951066443415616) (lf 4094124061) (lf 4094124061)) (node (lf 15101305051) (lf 5903633718300100444168) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 7231916398394055458848) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 1116978477548437532) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745223) (lf 1026938369899003990) (lf 57730333745223) (lf 57730333745223)) (node (lf 6913040483) (lf 7969786148149640167432) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 855780697632538666) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8560289163674697580624) (lf 4630814725)) (node (lf 58827831877675) (lf 7379535399074901999670) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573321) (lf 1130534358689366042) (lf 123709085573321) (lf 123709085573321)) (node (lf 893035) (lf 7231916387398939181068) (lf 893035) (lf 893035))) (node (node (lf 2214731789) (lf 954863185889493046) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 9150485882748046737466) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 138003609010270) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 855775198732140566) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437673631771) (lf 1026943869671735392) (lf 32437673631771) (lf 32437673631771)) (node (lf 1597507) (lf 8265105225299742343240) (lf 1597507) (lf 1597507)) (node (lf 6510338127) (lf 855768600722751496) (lf 6510338127) (lf 6510338127)) (node (lf 3227913) (lf 828759099465662500) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225552) (lf 963856089278496796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128107132035269) (lf 9150612004428334268512) (lf 128107132035269) (lf 128107132035269)) (node (lf 107598678076773038304280612) (lf 1071961174046523400) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 104465416372272) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 7822320307239519846454) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698569923) (lf 1130500274499485732) (lf 14698569923) (lf 14698569923)) (node (lf 909359) (lf 104463939616788) (lf 909359) (lf 909359))) (node (node (lf 11879587985) (lf 981886982677020730) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 1026922976736215098) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930389) (lf 5534653800828964536328) (lf 136904298930389) (lf 136904298930389)) (node (lf 1693419988264583256) (lf 8191237156723686408214) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120409073868947) (lf 6715389547731715719196) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115941660810297348) (lf 1035937872572366920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 8560009900915381501960) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 792724798580326438) (lf 3277077) (lf 3277077))) (node (node (lf 3422904355) (lf 819749694476828716) (lf 3422904355) (lf 3422904355)) (node (lf 12175328519692063694858) (lf 74774642999304) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61029808136231) (lf 8191291192222633558024) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 8781650074967428808752) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 972891881070067792) (lf 548883)) (node (lf 1026915284114751620) (lf 8265042159511796252716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963874826322060) (lf 137998775795732) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8121032807) (lf 909804095509004300) (lf 8121032807) (lf 8121032807))) (node (node (lf 9887652997285959254020) (lf 1008892087498440732) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719399) (lf 9150548930943806783542) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 138000118366250) (lf 47834326425623) (lf 47834326425623)) (node (lf 974965) (lf 972874282441244692) (lf 974965) (lf 974965))) (node (node (lf 47830836371475) (lf 963880280480464968) (lf 47830836371475) (lf 47830836371475)) (node (lf 1414163272302936090) (lf 981902372551442496) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9224371956933029675162) (lf 792708304429285384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056413) (lf 999903581216423962) (lf 2056413) (lf 2056413))) (node (node (lf 990879889489084556) (lf 8043618171436002656284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217785703672605851654) (lf 1035944469642133588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 6494019600652427411464) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 7969876236634862157862) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3457387) (lf 1071984267414585448) (lf 1597603)) (node (lf 3288653833) (lf 8412697176895033917484) (lf 3288653833) (lf 3288653833)) (node (lf 14966989007) (lf 1130525562327777302) (lf 14966989007) (lf 14966989007)) (node (lf 1117020816129425608) (lf 720652910891106316) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187979) (lf 981879286095626284) (lf 1187979) (lf 1187979)) (node (lf 11879678096) (lf 963872580610555962) (lf 11879678096) (lf 11879678096)) (node (lf 1108004270019068054) (lf 1130534360165761072) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056403) (lf 1044949469739221012) (lf 2056403) (lf 2056403))) (node (node (lf 14563860617) (lf 1026938371845161046) (lf 14563860617) (lf 14563860617)) (node (lf 105015911309471) (lf 1117018059967332416) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 828744803935240200) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 8560081971703559094304) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 8265042150715703230492) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 1117010363385987158) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181492323) (lf 101164197134344) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 1044936280029069354) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8412553067204515938358) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1130500274231050272) (lf 1728595) (lf 1728595)) (node (lf 892973) (lf 104465953816588) (lf 892973) (lf 892973))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 1507506) (lf 8043744288718243676218) (lf 1507506) (lf 1507506)) (node (lf 12691900407449987481672) (lf 138002265882694) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 7986798679) (lf 792716002487304214) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 123154631311456) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 9150548940839411433544) (lf 13624713411) (lf 13624713411)) (node (lf 6376087583) (lf 7969687068957837836296) (lf 6376087583) (lf 6376087583)) (node (lf 3195149) (lf 7674638258362913259556) (lf 3195149) (lf 3195149))) (node (node (lf 10805813393) (lf 8486484144393913319452) (lf 10805813393) (lf 10805813393)) (node (lf 128106595131529) (lf 9150621013826612281444) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474425541) (lf 7969876220142187741192) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293511) (lf 7674728336952530599984) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9731907717) (lf 3441023) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 8412616117599299239990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51133264076869) (lf 1130496976098770982) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449960495) (lf 999887084514967572) (lf 7449960495) (lf 7449960495))) (node (node (lf 1204243) (lf 1116994971498381370) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 1116994970223198266) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 6124949611188743929864) (lf 16711885013) (lf 16711885013)) (node (lf 141303956185305) (lf 8560226081394077073430) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043618171440365453450) (lf 8412490002516081475612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295802051) (lf 8265105231896812109908) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 828752500516749320) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 104465954029606) (lf 3277079) (lf 3277079))) (node (node (lf 15235063971) (lf 8412535047308448284716) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 972852294155173896) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 135805726957799) (lf 8560262102494514708488) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490133) (lf 111063426596938) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1071975470918910040) (lf 1204357)) (node (lf 6912663591) (lf 9150485875051465343020) (lf 6912663591) (lf 6912663591)) (node (lf 1695823) (lf 1130488178931875862) (lf 1695823) (lf 1695823)) (node (lf 860261) (lf 1044912086343385100) (lf 860261) (lf 860261))) (node (node (lf 10537246853) (lf 1035913685531148316) (lf 10537246853) (lf 10537246853)) (node (lf 7449468967) (lf 981884781439172662) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 1130534359763107882) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 127555697704980) (lf 974947) (lf 974947))) (node (node (lf 10256777031044682629126) (lf 1117002667811340360) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 117654858416192) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 74771488473096) (lf 1810525) (lf 1810525)) (node (lf 140754267504860) (lf 6493992592248802672672) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 2214846491) (lf 9150422815860589019164) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 8486484176279750525014) (lf 1646665) (lf 1646665)) (node (lf 141302345375905) (lf 7674611221371986198536) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440941) (lf 936839987327451174) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 999913472794427462) (lf 1409359877)) (node (lf 7046832165) (lf 8412724198492798189612) (lf 7046832165) (lf 7046832165)) (node (lf 16040845519) (lf 1130494776270176282) (lf 16040845519) (lf 16040845519)) (node (lf 136355080077512) (lf 855775198061051916) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1302667) (lf 1035922481624170540) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 102261695447098) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 138002669437008) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 828747003898052630) (lf 1728691) (lf 1728691))) (node (node (lf 14564139169) (lf 117656804737110) (lf 14564139169) (lf 14564139169)) (node (lf 12819284126) (lf 7896161336625625464904) (lf 12819284126) (lf 12819284126)) (node (lf 14832803997) (lf 7453160220494521352200) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 1071957877122252832) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104918) (lf 9150485866255372320796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333810761) (lf 9150593986731289870426) (lf 57730333810761) (lf 57730333810761)) (node (lf 15504007363) (lf 999900281473581064) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 972870983906541610) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 102266125508746) (lf 954863182198341686) (lf 102266125508746) (lf 102266125508746)) (node (lf 5839151123) (lf 137999447277600) (lf 5839151123) (lf 5839151123)) (node (lf 1941677) (lf 882782497476739084) (lf 1941677) (lf 1941677))) (node (node (lf 5436219409) (lf 100062672109579) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 8265123232001670463546) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 1130517869235929162) (lf 14564384981) (lf 14564384981)) (node (lf 16712130775) (lf 8781442895090918227990) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 1117018060974129252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 981894677043822664) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 6272613635771236352008) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162383) (lf 936849888569327652) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 1008892085552283676) (lf 1335331) (lf 1335331)) (node (lf 128107668906121) (lf 1130480481410842632) (lf 128107668906121) (lf 128107668906121)) (node (lf 1062977070778040484) (lf 972852292208869384) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162443) (lf 972874282441424944) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 85770966892555) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 7896161326730020814902) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 138001461329958) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040902862) (lf 936838887815544852) (lf 16040902862) (lf 16040902862))) (node (node (lf 5570207763) (lf 117657073008704) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1008916274136809536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 7231754255613330292744) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410315186360) (lf 828750302701420570) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143888236557) (lf 819740898383806492) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369576645) (lf 9150548947436481200212) (lf 15369576645) (lf 15369576645)) (node (lf 12986944728738600517712) (lf 6272640657369000624136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244315) (lf 936849888703545382) (lf 3244315) (lf 3244315))) (node (node (lf 12013887651) (lf 8264979109117012951084) (lf 12013887651) (lf 12013887651)) (node (lf 14027415693) (lf 1130488178260787212) (lf 14027415693) (lf 14027415693)) (node (lf 9076870068535266394278) (lf 8781695088973470040072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178841) (lf 127556101013608) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 111063425695814) (lf 1204359)) (node (lf 100066766635142) (lf 954857686116761644) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449747535) (lf 1130496975025029142) (lf 7449747535) (lf 7449747535)) (node (lf 8121032777) (lf 6125012663782550487052) (lf 8121032777) (lf 8121032777))) (node (node (lf 253969) (lf 85771235967004) (lf 253969) (lf 253969)) (node (lf 4362477615) (lf 1008906379203444790) (lf 4362477615) (lf 4362477615)) (node (lf 119311441748119) (lf 138001461411888) (lf 119311441748119) (lf 119311441748119)) (node (lf 811059) (lf 999906875724562452) (lf 811059) (lf 811059))) (node (node (lf 10671546515) (lf 1026937272333533268) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998013082) (lf 1035947767908483136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321749) (lf 999873890375335944) (lf 6510321749) (lf 6510321749)) (node (lf 25636487262) (lf 747685503771656224) (lf 25636487262) (lf 25636487262))) (node (node (lf 6375596059) (lf 981870486714056732) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 8486511197877514797142) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397716005126304) (lf 7231916385199915925512) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424567) (lf 8191291208715307974694) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 1071975465952673862) (lf 2483134469)) (node (lf 1333122666856742920) (lf 9150611975841031946284) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6510223439) (lf 1130511268944838682) (lf 6510223439) (lf 6510223439)) (node (lf 58830516477995) (lf 7674593209172499939340) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 900819985864507399) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 8265042167208377647162) (lf 1532083) (lf 1532083)) (node (lf 66526963769431) (lf 16845881414) (lf 66526963769431) (lf 66526963769431)) (node (lf 958549) (lf 6493992586751244533782) (lf 958549) (lf 958549))) (node (node (lf 118759605141654) (lf 119856096428122) (lf 118759605141654) (lf 118759605141654)) (node (lf 175926223011872) (lf 8486457146985404858440) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510338139) (lf 8559964864919107715080) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 9150539909450900865052) (lf 53330676293649) (lf 53330676293649)) (node (lf 99135754527527676485877828) (lf 1035947768177016922) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731139264581) (lf 936853185225162760) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178821) (lf 936849889374634032) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1026920777310011446) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1130534359092019232) (lf 14295916691) (lf 14295916691)) (node (lf 7449960495) (lf 792716001010696212) (lf 7449960495) (lf 7449960495))) (node (node (lf 14026940557) (lf 102263910039610) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 8412724206189379584058) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043081) (lf 1130525566220091472) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577650871) (lf 1044936278686892054) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407060603027) (lf 1117019160754192486) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 9150593976835685220424) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708973726) (lf 720650711867850760) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326223) (lf 855777398829170726) (lf 3326223) (lf 3326223))) (node (node (lf 6644080675) (lf 1035913683316555804) (lf 6644080675) (lf 6644080675)) (node (lf 1044953874766045320) (lf 1130488177992351752) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 61029942616135) (lf 7674755336560062316552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 7969930285327948841008) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1269899) (lf 136348502523915) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 8486457137089800208438) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761551708356) (lf 1130517866820010022) (lf 118761551708356) (lf 118761551708356)) (node (lf 7449944113) (lf 882796790993436692) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013756563) (lf 125353386082368) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 1117002666804314176) (lf 1515703) (lf 1515703)) (node (lf 52232909905995) (lf 7969624018563054534664) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056411) (lf 855775199000576026) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 8043600157037493141532) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295801989) (lf 981901274113589332) (lf 14295801989) (lf 14295801989)) (node (lf 123710025212113) (lf 7231871349203642138632) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 1071957877524906022) (lf 3211553) (lf 3211553))) (node (node (lf 6778363941) (lf 954857684640202796) (lf 6778363941) (lf 6778363941)) (node (lf 15906513093) (lf 1130494775330652172) (lf 15906513093) (lf 15906513093)) (node (lf 1108016365720846502) (lf 738667307118788620) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 111063023042630) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155659) (lf 3277151) (lf 130854232637510) (lf 155659)) (node (lf 15369347237) (lf 94565114052652) (lf 15369347237) (lf 15369347237)) (node (lf 15906414733) (lf 137998105100300) (lf 15906414733) (lf 15906414733)) (node (lf 8121032807) (lf 104463000043532) (lf 8121032807) (lf 8121032807))) (node (node (lf 9887580933094851559428) (lf 963856091224653852) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062944631225090188) (lf 8412679167994082541622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 138001058709546) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657385143260479536) (lf 882802288551657492) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10182981046450943836164) (lf 7114063883) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 1035944469373550656) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 720650709317615624) (lf 122610245066955) (lf 122610245066955)) (node (lf 1711431637323710524) (lf 936849887898239002) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 121506840682637) (lf 9150404801462079504412) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834058006599) (lf 9150593983432754987092) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025113761) (lf 8191102041038283653128) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 1071961176059789350) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3359083) (lf 1044953873557291096) (lf 1597579)) (node (lf 3288653861) (lf 963864885371519020) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 137998776188950) (lf 7449731143) (lf 7449731143)) (node (lf 128108608659657) (lf 6493974566855176880140) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647199) (lf 900814492534374444) (lf 647199) (lf 647199)) (node (lf 4362477585) (lf 1116992771199942710) (lf 4362477585) (lf 4362477585)) (node (lf 1108007568621101266) (lf 1130525564072607792) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023635) (lf 999910174259494932) (lf 2023635) (lf 2023635))) (node (node (lf 12416458903) (lf 981902375571374166) (lf 12416458903) (lf 12416458903)) (node (lf 4362575917) (lf 123152416636992) (lf 4362575917) (lf 4362575917)) (node (lf 14832853205) (lf 6051207670890045292552) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 792721500045443104) (lf 3195139) (lf 3195139))) (node (node (lf 14966595743) (lf 7822320292945868685340) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 9150611998930776129622) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181475939) (lf 8560081958509419560968) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 792726997603581994) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 8781695128555888640080) (lf 9463472261)) (node (lf 58827831894059) (lf 7822257256844736544822) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101206729) (lf 1130493677161185312) (lf 15101206729) (lf 15101206729)) (node (lf 7315742821) (lf 792710504929165324) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473613) (lf 963870384875814966) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8265096210403906191418) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 138004280098920) (lf 66526963769417) (lf 66526963769417)) (node (lf 974951) (lf 747680006213517334) (lf 974951) (lf 974951))) (node (node (lf 50029859676187) (lf 1035951068658057312) (lf 50029859676187) (lf 50029859676187)) (node (lf 4765294659) (lf 8412679177889687191624) (lf 4765294659) (lf 4765294659)) (node (lf 6510338079) (lf 693629114103578632) (lf 6510338079) (lf 6510338079)) (node (lf 3260681) (lf 855780697229885476) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516209168) (lf 9150548916650155622428) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 114912455598217) (lf 1035951066711900256) (lf 114912455598217) (lf 114912455598217)) (node (lf 107598678058756990325784612) (lf 882780298453483528) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 972881984928546864) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899020805) (lf 3359103) (lf 4899020805) (lf 4899020805)) (node (lf 24741897609229) (lf 7896107283534492270646) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 138001461313572) (lf 14698569875) (lf 14698569875)) (node (lf 7449960551) (lf 999883785980035092) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027071633) (lf 1008908580441292858) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 9150611983537613340730) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 5682227753418909384712) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988130267224) (lf 999881586957139990) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6862900449933387776138) (lf 7822194192156302082076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11953940565910847266820) (lf 9150620998433449492552) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 53332690051161) (lf 8781370829800298774536) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162391) (lf 7674638259462424887334) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 7822239236948668891180) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 137997836664840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108203214782563847118798918) (lf 8560226073697495678984) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 8781695110963702595632) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 1044949475108126800) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 1062970472298791052) (lf 137999044263956) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7047274569) (lf 936825693675880460) (lf 7047274569) (lf 7047274569))) (node (node (lf 10537279629) (lf 1008892087766876188) (lf 10537279629) (lf 10537279629)) (node (lf 7449485359) (lf 8265123229802647207990) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1130514568553513002) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 12752191508) (lf 958563) (lf 958563))) (node (node (lf 47832446984211) (lf 1008916276754251848) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414162721943142426) (lf 1008923970718318656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029609626) (lf 101164196724744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105581) (lf 1044939577490210842) (lf 2105581) (lf 2105581))) (node (node (lf 120956816408716) (lf 8264979100320919928860) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821732469624815622) (lf 9150621005030519259220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441489) (lf 855777396815904776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244331) (lf 8191237165519779430438) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 936856480001867844) (lf 7158066364012550996100)) (node (lf 7046832167) (lf 8486484153190006341676) (lf 7046832167) (lf 7046832167)) (node (lf 16040730831) (lf 1130534358420930582) (lf 16040730831) (lf 16040730831)) (node (lf 136355080093924) (lf 6125057699778824273932) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187975) (lf 1008900883591462956) (lf 1187975) (lf 1187975)) (node (lf 11879678096) (lf 981886979388473402) (lf 11879678096) (lf 11879678096)) (node (lf 1108007568621101206) (lf 16845881528) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2056371) (lf 999917870841004052) (lf 2056371) (lf 2056371))) (node (node (lf 14564139159) (lf 1026938372113596502) (lf 14564139159) (lf 14564139159)) (node (lf 105015844192414) (lf 126450951569472) (lf 105015844192414) (lf 105015844192414)) (node (lf 1843421) (lf 855766401699463176) (lf 1843421) (lf 1843421)) (node (lf 3260675) (lf 104465953980448) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 8412616103305648078876) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 8412724223781565628506) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023779) (lf 909828288926007304) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 999903582290165802) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 837769593363054646) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 138001058627616) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 101164465569804) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 1008906381418037302) (lf 5435957257) (lf 5435957257)) (node (lf 1458340) (lf 8265105217603160948794) (lf 1458340) (lf 1458340)) (node (lf 123709622509781) (lf 138002668585030) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 7674638250666331865110) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 1117015861950873696) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 8265123239698251857992) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 8781343808202534502408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244301) (lf 7969786163542802956324) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 981870487788011548) (lf 15100813469) (lf 15100813469)) (node (lf 128107668971721) (lf 1117018059967381604) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307766132933) (lf 8560172030501967134728) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 7969876242132420296752) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900799099506311300) (lf 3473791) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651596) (lf 8486403093894271664182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972254741) (lf 1130500274633703462) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958118) (lf 747687700647411732) (lf 1958118) (lf 1958118))) (node (node (lf 1543675923) (lf 109960223064128) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 954873077803057216) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930377) (lf 6493884492663606050824) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956185273) (lf 8560262110191096102934) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618172539877081226) (lf 774704904928591900) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369543875) (lf 8412679184486756958292) (lf 15369543875) (lf 15369543875)) (node (lf 53332689952801) (lf 7453223270889304653832) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 882806693175001126) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 819749697295401004) (lf 11476983971) (lf 11476983971)) (node (lf 14027415749) (lf 1130522262853320712) (lf 14027415749) (lf 14027415749)) (node (lf 131407277777063) (lf 8781623031379431981064) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 114361961480272) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1044957171689521246) (lf 1335429)) (node (lf 30239724199971) (lf 8043735273822407524396) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436465227) (lf 1130491477466808342) (lf 5436465227) (lf 5436465227)) (node (lf 66527500738633) (lf 1071933684510261260) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11610988677) (lf 85769020735495) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 9150566945342316298294) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 101166881873968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 127556100358164) (lf 974931) (lf 974931))) (node (node (lf 10256777044238822162438) (lf 1117002668079775816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 102816351084699) (lf 1117010363385823296) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321755) (lf 909801896485748744) (lf 6510321755) (lf 6510321755)) (node (lf 210014640652382) (lf 6494001599448057430048) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214846487) (lf 900805692213428252) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 981902373625217110) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746397716005191888) (lf 8191120055436793167880) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 972868784883286054) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 1044949469739221062) (lf 2483101701)) (node (lf 7046733833) (lf 1008900881645305900) (lf 7046733833) (lf 7046733833)) (node (lf 1712209) (lf 1130496975293464602) (lf 1712209) (lf 1712209)) (node (lf 61030211084331) (lf 7231871351402665394188) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695883) (lf 1116987274648551468) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 1116994970222854202) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 138003608961118) (lf 48934106603593) (lf 48934106603593)) (node (lf 1126035161941164210) (lf 6493974572352735019030) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14564139145) (lf 1117010364392734806) (lf 14564139145) (lf 14564139145)) (node (lf 105015844192414) (lf 8043735289215570313288) (lf 105015844192414) (lf 105015844192414)) (node (lf 1810589) (lf 7674521149379438624776) (lf 1810589) (lf 1810589)) (node (lf 3350935) (lf 1044939577892864032) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 8486529214475047567450) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007331) (lf 1044936277747367944) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 104465954111536) (lf 3506497) (lf 3506497)))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 837764100167843978) (lf 963870381587300406) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14430150867) (lf 1130514567882424352) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 936825693676290060) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 100064887128118) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 8412697184591615311930) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 1130522267282505802) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130743) (lf 104465953898518) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 1117018061242564708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 9150566955237920948296) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 6493974564656153624584) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211535) (lf 1044936279626416164) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 972891882211803272) (lf 137997836255240) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1062975421309026468) (lf 999873890375745544) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195211) (lf 1044931877553094704) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 9060220939) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8043735279319965663286) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237829) (lf 1130511269750145062) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040902862) (lf 999889283538255892) (lf 16040902862) (lf 16040902862))) (node (node (lf 1812127763) (lf 119855827861568) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1026930672914726976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9150593986187843240136) (lf 630578719320277000) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1153058410315055288) (lf 855771900465643546) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537319477275) (lf 7379517370382741323804) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377215173) (lf 8265123246295321624660) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517664) (lf 6494001586253917896712) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277083) (lf 972878685722574886) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 837764095804915756) (lf 15235113123) (lf 15235113123)) (node (lf 14832722117) (lf 1130491476795719692) (lf 14832722117) (lf 14832722117)) (node (lf 1071984270166999206) (lf 675616911396077580) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3277145) (lf 130854635896942) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 122058542137414) (lf 1335431)) (node (lf 126455045701766) (lf 9150539918246993887276) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302214727) (lf 1130500273559961622) (lf 5302214727) (lf 5302214727)) (node (lf 991337) (lf 828747003226963980) (lf 991337) (lf 991337))) (node (node (lf 385041) (lf 1116978478555529244) (lf 385041) (lf 385041)) (node (lf 4362477613) (lf 9150593966940080570422) (lf 4362477613) (lf 4362477613)) (node (lf 135804653084887) (lf 1130511270421233712) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 114354578571284) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 1035944471588290644) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 119853881704512) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321693) (lf 1044909887320129544) (lf 6510321693) (lf 6510321693)) (node (lf 17249018081) (lf 7674593220167616217120) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596055) (lf 1008892084880932892) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 1008923971389489238) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397715736690848) (lf 792708305905909768) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522871) (lf 8560226090190170095654) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 1044957166320730182) (lf 4630618117)) (node (lf 1333122667527831560) (lf 9150620983040286703660) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6510223433) (lf 137999044624410) (lf 6510223433) (lf 6510223433)) (node (lf 13355938164705535475786) (lf 8191102043237306908684) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 927828394321723526) (lf 900819990092513334) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1466531) (lf 8412616119798322495546) (lf 1466531) (lf 1466531)) (node (lf 66526426882121) (lf 138002266832970) (lf 66526426882121) (lf 66526426882121)) (node (lf 991351) (lf 7674584207470803320854) (lf 991351) (lf 991351))) (node (node (lf 118759605059720) (lf 1117012562409111559) (lf 118759605059720) (lf 118759605059720)) (node (lf 1441187618913386528) (lf 954873079279550536) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690001999) (lf 5903651732698609958920) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 747687702794911780) (lf 3383707) (lf 3383707))) (node (node (lf 10625612834976808796176) (lf 8043744272225569259548) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99135754527523827993837576) (lf 9150621008329054142554) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 59930162520133) (lf 972881982244192264) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195205) (lf 972878686393663536) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (node (lf 33538393350187) (lf 1035927976698970166) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698602707) (lf 1130494776941264932) (lf 14698602707) (lf 14698602707)) (node (lf 909415) (lf 936831191234035732) (lf 909415) (lf 909415))) (node (node (lf 10805715081) (lf 900822189115768890) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091763) (lf 8486511182484352008250) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384969) (lf 1130534362313244752) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 1044939577221775382) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 136347495776263) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021381) (lf 8486529204579442917448) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926708908190) (lf 7453205256490795139080) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178773) (lf 765703200816054310) (lf 3178773) (lf 3178773))) (node (node (lf 2886000675) (lf 9150620974244193681436) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 61029942616103) (lf 7969903241739952013320) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 8191291214212866113584) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1400971) (lf 819740903148535836) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 954863183674900534) (lf 130304007577765) (lf 130304007577765)) (node (lf 120960574963908) (lf 1130522264866586662) (lf 120960574963908) (lf 120960574963908)) (node (lf 7449747505) (lf 91264163037204) (lf 7449747505) (lf 7449747505))) (node (node (lf 14161240211) (lf 125353654517824) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 963886874261880896) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 8190984947447971807240) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056379) (lf 747682205236772890) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477269) (lf 8264961085922410414108) (lf 33537319477269) (lf 33537319477269)) (node (lf 15369543813) (lf 9150566961834990714964) (lf 15369543813) (lf 15369543813)) (node (lf 123710025179345) (lf 747672309632122888) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 104464745283622) (lf 3244321) (lf 3244321))) (node (node (lf 11611185315) (lf 963864884029161516) (lf 11611185315) (lf 11611185315)) (node (lf 14027366541) (lf 1130496974353940492) (lf 14027366541) (lf 14027366541)) (node (lf 1908841) (lf 747674506507747340) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 114361557975110) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p32384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31848c98bfea32f465c8d3c033010d46960ef85e504313186135826118c1468e3bf919d908a1d12396c6ff2226099c8ae919d19721bf460d872d032e067c6248c8120fa19fc63e515d8dfe01c403a8077186a31b40d5915ca33b03448ce8c488e5b099c60d912300b232e48d0828f0dfe02ac3ac872d0ed644fc08951a1884e31e28cfc0590156455c08d519d819a04c45ef512381da03dc891519b81aa02aa8ccc8690f41448e8918c34a32f301c1fa8cce965f197c5975195832e066c618519384ba2fe28c8cc7b0bca33328c7c8570e99463661a85e5187d41ce350870720e620fa8c5c71b23131c1c83988668e7f1cfc433871aa30f418440a511b8d42446c40a5185809a026a8c1c8570f1946060ca817522ff02ac043917d8eaa21543a5517b80f6011c04d51798dfe196c57451778e1a011c0c751758846109c66647378f9e02ac39b875ca2e71cb48b8c759015545be33f8c90a2db0d1c8b5c0ab071a1d648b4c8450f91459e02d805d18f145962188562a2c71bfc35786a305ee0cc28b0c34b091e0e4a8afc5e50719457687d914d805209628a4d13d1899451e2138ca0a26f18ec1a584ff07cd443603e910ca23303b407b9123186d099e65c914704ce44ea66cc049212130260408729885602fa133d1372232018c38686ff0dfa0b848938337043a02d405e8193036606ac01681d503ce06341f691490e52313461c8c0118ca32146538ca302ea13fc13389688e5301648a9914d18121ca412e826117f130261478c571812310466c80d102ea10a4892514d8e1a063437e8bff18c230dc6258c8f192609ac0ba84ff12d145260d780b52232452460e514780c6451c0f3914d2275456e8ab80aa8e631cc40555159908a1daa8abc76b108a1d62398c7310eb545560cd819d1859454e03a8077186d452e42a8766a28f452c03186af228e0872892c0592249442e8858740a2a3123c08d514f80c64536170821ca2971c2c03d914505061c3400b8029224644b405881a50316026a3bbc8310eed1ca614980770dfa108c31d8a31049a1e3439487570156034461884ff18b545260149123005a1bf405e81b3035e0fb460f8c19182a30a4616825d0c7613fc518514785c20b2a8a2c6ff03de09628a1c5db0725450637f82e106611cc6398876d022544fe1698330a27b0614895513b8d5e0b3289cc8570ee544de38586ff050a0a2489ac07f03d20962899c8550f8944c642b87568e4b1c94897c77b038144b637f8332a2571bfc37e912980fa05aa893c6ff034a0cca892c0f701561d543ab87590e4a1ca4396877b0ee61dac0e081550a760452891c1ab21f544863b688310f09447e3b388550e81447642b876099731bfc19882fd1971446e434883ea2331bfc84fc07f04a91e1e040909e8e671ccc3c3511790d620a642e8828a21b1bfc37e910ca22b1bfc889c2e3066144463a7872d0ec60412887c07d221b03e40b7510b90aa1d52884c42519a5441e26d84aaa20b02c419b510380c6079c10e510185fe1bd287fc86f10731a1c39dc73b1071418e35f871920c61b8287ec04b20fd43ee37f86fd21f301f40b750658d7e419287bc0bd06651e7e1b9853308f11cf639e879e83e707c40f986b6a1eb18a437950f38f5e0cf2878c12105ed023e0478412a1df1afc38d50ed839a0642864d0c90f411ce6425873921d71ecc19d50e98d9a0e2424a50e785760b32872c6d705fe1bda871c73f0f5d43860f4804d0419437e22b84d308f54376365871aa1b70cf416d87af0f3721a43cd50d983660cd286bc2bd21ab0c0c16650d388ae1354868c53508f5433e22f84d50a4e11ea866c2bd0599432e35c86e48f531ffc40987a88ff321a43fc50c990d2211a3f7c8690fdd431e37f831b063a0b1412941d18a6e023c0e8818ca18b14cc328837b0811430e272871f0de5430638b8685217f219c4348832a17b15d485dc84b109a203a85cc5d30e2611e285bc6cb05b142d635e84b7089e11c2859c31f216301fc0f48252a15b42b46f183a11ba942be38f86faa15b0ed46f383a51ba542ae38f8634863f1bfc18f43b5876a0e7c6ec50a98f96429e418876ca14b0af416550a3834e157a850c6bb0b9607b63838819109a217a0f5c1eb03da1ada84fc43107d9427621a80bea13710b484cc1a70ab5425e36986f8a12b14bc2095093815e02e40e9509180be0f4c037508f8caa1c52846c587085a112a845c05f01c201ba844c05f079a01ba843c0e5056142161c584410f8a420e42a87de8abb1a8c255855c895f12bc35384a8a10316542c687148afb16142be871497e32fa427f8bf08abb1bfc56845598aba02f42ac507f80be038c1e3806ea0fb069c2c3842d0abd41ee383833b10b621743d850798416080c01750778946126c09e50758a6e1c52839c86910b141c635c86e30b8a41be424881790ba205a3cbc26d0e0e1e5c41d8860a0db1ab4835c6550a5e1c52834c6b50599419e28b8502a0cb1b8c38c9063908e41864348866a0bf1c7c180905d89e61bda07fc0ff02d1416e35886a7043a17e282cc6b90d8a1b9282bc45b08ba00ba82ac64d05461a2a829c2b7203f0c841844f83a056407c2f28f828a03145c29d84530a01414682884bd097e2bd2828caf1098e2c3a827d04f14ce131c542504f897a12fc535504d85461934136504b842a08ea370c6b90dc1) (ReplayFast.packedGroup 6 0x31ac8e0920b006600dc6018c67230a4802905c16d187603dc03a80cb017a02d402b86fd00d61d0442a8723001e0d141f68cbf069632f28e0c0b50dfe07540ef91c098d748346608c6b19760e7465e4c6b82da30ec07b8075036e042c0da80cb0326015c63581150ece21543a5920b07fe469c601520b82ea0ffc6014c6b8dfa120c90785588e8b05b437f82d3066230ec07b81b7021606d4065819300ae1bf40b8920b03821dfc42287450ed631ac08a84830ab24834660920f8afe330c2458cbca41b0e8c65e520b8e1a06dc0b6818d0dfe0b4c1988c3b01ee042c0da819300ae1bf42b28559090604543b388550e8231ac65e839d074632ec1ff8cc098d71c340db816d031a1bfc1698331021606d429c80cb00ae01ac01b822d18d632728fbc6fd0eea1dcc42288570ed61df408a91f38382471624185650ab1442637f8c1105a60cc463a4c11819605b40c980b100ae44243c28c3500ea47943b3876d10aa20c43a5875b182202ac8e28c5f006e08cc63782a923e6096c8fb8bfca38b05b461a8075019602c414c8c6f230a0aa45fe825b187300cc8fb4c11a35a30423c2c16d016208b43c282b118711e160c9822d0196015c03a91e50eda20c43ad878523fa08a48e252038bb619da8fbc175010947160c980bd18ca077c14880ab0432451c2ed8677195931ae1598c6b0366319a884c1b70e1a05b40c54c11990206cc63a416d8356480c63a91c5034206b40d5910d23da47dc608816d191b109465e4c118e1a1a8c38486ad00ee01cc03c8c4b17fe323c64683f5091e12c42ce8c910ade24aa0b6d1ed035632248fb9109238a06ac0c980bd017202d402b86fd0dfe30440b68029005603b41f681130eda20c43e5821f241632fa8e1c28b193930460b891f70356064c05e8057241a470c60880ab052619cc6644c11a21247140d0819300ae1d543ac8855108a1dec3b58113023203bc60885410381470e0a191db034202f406580cf18b22fdc1fa91c318ad48360d0870d010606428fbc1ad03563312884c1ad035644246625143883e3342884d203035631d405e9143085219cc8845143a38a450c3e588310eda47da8e1c63b0ce631728a1d20d2385089605e80b9016a1bf465f83ed197a00b41a2848f228608928e1c2d3035602f405c80b50dfa087401691c2a41b47b40a191db0356483431d8c88a41b47140d580bd199219dc02b920b8bb6458465e5209873a0e32903c5db043d48162f78676a40747f40d59201845a32728ffc4292211311e62591eb188d47f605882b0a38b06ac8e251fb84b60aa28fcc425184d47de0d581ad198a064c02b8c1301de04542478cbca3eb45643ba5131801e02ac898872698cb1bfc6329135190947ae0f491ea8f8321143e047cf8f5a1f3a8f9c0db056147c603d86ff04ee09528bed17d015547be3ab80aaa10711048418754a3db01fc8a251eb8dfe01fc13a8256a29f079c8a751e980ae030c042806b23cf46743a751e581ee044a8f1c51708a614ec28151e183560cca125c0770495477e425823b84761e24427484b8d72212a8eec327053e0d0a8edc16b0d5e0bf416651d986420cea8ebc86b23ab21743d151d380ae032c0cb81bf022645643bf44458e1a1bf438485590ac611142d051cf8fce1eb43a9518580f6036c13e9184a39747243d9513b83f60b3a885c6e3220f1c1c424885d10b51e2641d878891ab02ac885806a8abb0054023819102d90ae685d857682d744ec37f82b911d21bf4357855d0f4230ec60982cf06062bb446a899302d602c40d082a918a209f40be8c0291ab1c3446a81910567036c13e82b291ab1c3437f86ad026a073c661847b15c2130c56447a18dfe0cc22aec6fd0dfe0ae456c86af0d5a0b3c8c991c717a632740858303156a2bb414f89f7040e2b9430c884b108e21a443390ef0a72152429e8ad10aba136c57042b985721e84530484b8d7e1b8a3d0c2b90dfe1e841988caf238e042c5e986cb06062ccc425853921de219c435886910ba211c3d186e3236618641918b2b040e281a425c6fd163e1a8c3568cc50a9214f458a9107164d1fee3968c6e8f431abc16746e590d612ae42e87fa85731bfc1908331238e2f4c0858caf05720adc18587a10f4a1eac434884d0f761ebc423879d10e212ac18190dd0dfa2f0435186ad0a72152429e8bad220e2f2a255c6c50dc60b64117833a85731bf454a88d50dfe0cc48e3810b17a60c8435186ad23962a9c35f91cf06160c340f282b923a61ecc3dc884d0f76212c43886e521de12cc29c854909562a2a8e9c05906760cf414f8299032e093408991d1a2b21e3a8e7c7a110d21ebc8e6c2a50675472e37f8331060632ba879d1b30f4221a487951c9909a212a8e3cc3b238b443461147eb90ba1faa8e1c3ed197d470612c8c88a1c70cec87187a0a37f1b242a0871aa37b32fc2118cc8a37701f437f8254a37306ac19b51b78c0641c2886c1a9221946d601a8c12a3670adc1854c41885e19ca3b0c76110ae1d0a5f8cc370c7631025eecbf117b946c621a8672a35f03dc8cf5151885e02fa88cc0591926323488c819f22a146b62128c789863035c8bd4c0f9862303c5f9817317e9303e0be8175181d30c66088c3102f62fda8cad195182a065460b51ab8326312c0ca8197186e443460e51a9849a02ac898878ca3271bfc17e833098c3)) (q (ReplayFast.packedGroup 6 0xe8c1c64c458bb619ba600c0cd0186300261ec0570f920e341ce8c77045a327a0a8c6ff00fe096400f870b0dfe01fc12a8259017e07a40a84c378a7a1102612cc25186b019c37f8333198930b601080be984b05b45fac4ff00ce1bfc3a2c333197d05b6219867282a303741444067817a05b40a880c3019e019c5fa8c4307ea19cc63240678e8a06940338cbc980b164422540678e8a069c0d281a302a2033c061806723da30446028c890f431ab435184b10dfa33146118cc91982300c24783f50f422e5a602c745034e06940a880cf01862b666628cc1180613fc602477399262ffc64884ff07ea323a3a2c1510196019c3a29141189d1d163a281508edb450464342258eba02aa0a8c151044a069465e4225844a06cc0a88cbc844b0894033816d036a45040a88cb0844b05440d78cbc82a305b403391ed22a6064c02b8c11188e05446228c37187a0a4c05541519822019c8f686fd0dfe08940a8876d15b21dcc0d98c891992457c3d0c63b197d1dce37e822502a21bfc3b68ad9226e30440b681b50cb632e23b6c22502a244dc0c980570ee61db40d987a12212308a3b6c225226e311c608816d00ce47b48a9819300ae06d465c8c2501560a4c3b680f7183930961128c248ee7089489b8c471822052c64181b30eda336a112d1371822019c8f686fd0d461ab40db81a5034e30e46448cc922be308c258848f197e18ec27f8b9682a3089489b8c47182205b403391ed22a6064c02b81510ee602ac64586fd0d461ab425881b5224632e23b9d13702da019c8f6915303261d5c42b877302aa03dc61a8c2282a3089489b8c47182205b403391ed22a6064c02b8151185a02ac3b68c8b83663156644829319911db603391ed02da064c05e80b500ae1bf40da8cb905263074649848f09fe3204647876d07da20c41a2834d0f960e2c1ce8c8a985b064c37e87550eb22154422877b0ed6309429c81b30f421e148f98c80984b1d64422876b226e05b40c980570dfe06d4612913f23c9309689b8c4700ce02f405c80b50dfa30b427f8c2907da31541a68c24a26f311c608816d00ce47b48a9819300ae042c0d787851912332414980ab0eae215c3eb915f226e32fa8afc16d00ce47b48a98c470326015c6088cc919120a4c05580bd017202d437e915d87da31541a68cba844b30440b6806723da454c02b86fd0d461ab40a6814922ba06dc0d181a5034e30e461184b1191233242478293172e18ec112515d990606cc6088c83197206bc03391ed0dfa1a8c35684b119b6448e1498c1d1926123c3368b9699b7320c0d780672282311c0b691ed22a6064c02b80ab0eb221143b58c211902123c65b4c8398a205cc6094c3d988e3044033816d017a02e405a86fd18ca0fb462a834d1879320602b811498d7123c6144c6580ce47b40b68bf1a3b62fc46224c5b8c760f9a62ac759108a1f241a2802d00ae0e74903838c98a70b4c10e4c479822109c61fccb9199130e63d08cc5034a316a61ad141184130ce8ce87e2985f1cdc1c84c2786de175a112c193191a02ac3ac88450f9208941698cbd1833123c8cf4c17a2ea334c20f8cda8f0b1e146624c15a3da3222606c755015530161fa8cbe8e5b470c6444067817a19cc39681af00ce0f96664829518e9019e39681af19921cb40d78c6b198a1cb40d783e500ce31d4116822918c9019e39681af02da019c61d43e5885230340b68193017a02d402b86fd07ca476c61a8c0522a62fc405583ed0eb2463461f8345069a211461e87c9241130160b691eb045230ca1f2c72d0346019c1f28c490452311a1f2c429181a064c02b80750156019c3aa88550e961cb40d78075016a1bfc644825523e2096c61c8c0280cf10a4606819300ae01d40558759108a1f243ab88570fae1d5442a874b0e5a068c0d780bd016a1bf41f283ed068a30541a6843707ea305c6028067180e05d48cb4c0580ea31dc5fe803902ea021a033c07500ae17941c68067073a46046024c1780ae312462a8c530bca482260ac0b5017a1bf439681af034610a40c9805700ea02ac3ab88570fae0f941f683450eb221143e48c151892316462a83a322bd305639681af0852064c02b807501561d5442a87df198232f42b783a308810f9603a8429197e13fc31d83e4981b1cb40d181af0e8b032c628472d8e5a02d437f8c1b0e8a307412c81e9045230623a2c72d017a1d143398c2e8e8b1cb460d829118d630b48fc816d182a01d40c980570e8a30a427f863b1846449c60b80cb01561d5c42b87d707c91d163a2816d182a01d405e80b500ae1bf41f68c27068a0d342f28c2500720e741c687c710ae1c9c00780f1181931ae39681b30f0b06c46114745816a1bfc0ea81df04b23072396c7450e5a08b43c24c11817a19ca396c72d0e8a449c058822d056231323d0c1a7036631423c2c0b1056232723b3c85d10821a823a2c72d1892449c63a472d8e8a1d9c3968c110e8a1e140d98c81235a448c8ae816d186a032c0c980bd00ae47948e9876d02ea20c45fe875b23e202ac63682930ce6320a396c7450f0a042c05e8c6f22c619cc39647858f0a1d9e16987a08e8b3044065816d0326015c3a28c75045a30ec64e80f723ca474c3b3817102ea21546358c030e8201ac8c2803718cd1d163a28c74a21303dc03a91f702a5304637f8c1105a60cc488487458e8a) (ReplayFast.packedGroup 6 0x31f42f291788f8b1bf43e24bf9998215fc6614bf5829619ca3e2ccc120fa3142127c1470296093c33987458e8a30fa0a3c6fd0ee6019c0a5855f0ac601d402b86a30dfe1ab40a38c690f8a1db43398c3f182e2fe41498c370156301c65f8bf519a9301e31d8c06986f050c37f8195232a314461ac2ed066d301e1a5875710ae1f5c1f14bf9a3da1bf42af85630d461bfc3568c9119122fd62bf833705da12b23e2c14700ce1bf43b9814b0abe31a48f68563090601d437f84190ce630fc3e28cbf191e449c19b829318ae0b4c1768195235e30a23e2c05702961dcc37e80670ac6120c2af8565074610641a59084828f052c3b9807500ce015c3398c3f084e093c5fc83450f9221143ac80ab032a051c3b68c57193e31423b6c6fd20fa449c6604147829619cc61f842700ea019c1278bf900ae1dcc1a287c9108a1d640558147029e06543e288550e960f7c5fa91a718950d1621386fd00ce158c241855f00ae1db41a2834b17fe464462f839097ff1bf45fec08107d92fe637f8c948edb109c37e80670ac6120c2af805707160e4c1d385e5180d093e0a58673187e109c37e877300ce157c2b2807500ae0e8c1278bf90eda17945fe8c750526449c055819518911db602b814b0ee61bf4033855f0aca19cc61f83a317f2109c35186ab0bfa01d43b6917897fb1bf437f91910bca02041f68c6d005a09625fcc42721051e0e3ef8440849f0e8c0a58673187e109c35186ab0bfa1bf43b980670ac6120c03a805706960e2c3e488450eb2093c3b6c14f01560a54884414b80ce1bfc0a5912284ab08b463e414b80ce1bfc3b9842d02960ccc660414b8ee610d461f814b04aa1d16133867f1939093e32f917882971dcc2188255029632fc8a08cb282971d143b98435187e052c14980b300ea1bfc31d824f0cbe2ba2127c5db188e1f1c156885704b61e3412747458ee610c403386ff0e8a105403a8773086a30fc0a5829300ae053c0558759108a1f245fc42558ee6052c21880670dfe09543a28773086a1a8c35585fd187e019c37f863b15d2179466d42558ee610d461f814b052610c420a807500ce015c37f814f01561d6442287c90f0644240ef85e5188e08646648cbe82971dcc21a814b04aa47b41338c8884ab1dcc21a842d029630fc21884150d561a8c2fe876d04aa053c8bc85e50cfe31ba12acbf704aa19fc6514bf7851e0a54637476da2de32120a5c14b23da1db4644414b8ee610d461f8431085a105403a80570d561a8c2fe8bfd17fe30dc0a591f1191231b48938295186a46ac39b414b9806052c893819517ed30de386870b0106103a5ffd19122f12ff63b9841500ea019c37f814f029a30dc3a6814b23e231920a5c773086a30fc218841517fe052c5fe4c378ee610d461f8431082a323c63d814b852a052a3a6c0330696021c3a7874d108a215c3e487e1186d309603180be97eb1bf435586a30dfe19cc2fe8c2520fa315c62e8c490c762fd2612ccd519be18ec6124c4d8dfa313483e8ca498971bf4665907d189647c45fb4ccb981647c46484c258d561a8c37f8c2518f932d61d3839d199531fe1d7844098d3020437e83ed069a00843858c8b017e036c84a4c5f874e0e8c66b857f19a930f64358716986f015c37e83a3071647142204bf98cbe311a12ac07504aa2fe46374c0798fe15fc63e4bf980fe1bfc12c81e90466317a12ac34b00ae02ac3ac88450f92019c37e85e5188e0e4c2418563085a08b4652414b80fe01d402b80ab0dfe47ac8f8825504b2096c0ea814b0eaa21543a5807518ee301a0a5c07500ae02ac3ab88570e4e1d5442a874b17f200dc1148c7b17fa0d2c0a54bf98eae215c393875510aa1d2c03a805718d22fe41a580330297052c0424c3580ce015c37e834b0bca0e4c6238483192210b42b14c258bfa2fd62f28ae88ee71dcc61a4ad980ce44b20a5c14b001d1dce612806717ea30f43b980cb0186033c56c8c9f04cd1dce3b98c25187a30fc14991ff033a01d402b80ab0eaa21543a587df196a099c64e8cbd186e328456c4cb5984a47fc03a819d0ee62fd461e8c3f0526015c055875510aa1f7c0338c8b226e33048a08cb49943098463b4c8381660ac261ecbf500ce30f406580cd0186033c56c8c83193f322c8938c58987b1dcc6128c3f05262fd48ff819d00ea015c05587550eb2215442287df222a30f463c47fb8ff631ca61ec78301021bf461b8c9f07de10ac1f683450cbe30f263ccc79045a328288acc2523fe01d40ce8773187e0a4c02b80ab0eb221143c1875510aa1f7c5fa80671916445489bc0670dfe30dc891c3331979445664f8ccea213019c37f8cdb866631d2664c2d3066d322e04086fd1915327e149806700ae1bfc63e8cc103be179419b82d30431322e21580e9185b30b41f64c37874630da3b9c0670dfe1dcc8f68c65866632223b9cc8b184a30fc5fa80670dfe1dcc6328c9586660f92632c0810dfe09640f4825504b61a8c35585fd23fe067403a805701561d5442a874b18ee319404c865b0cbe45e40a689dc99172fd461291ff033a01d402b8c9518da322414a877322e61dac03386ff066e0b4c88c8c1d222a321a641cc0107ea32923b9c08100ce1bfc06080cd0186033c3b98259003e02fc2158ca523e2302a63bc033011131965fe822917f1311e20b80570696311a627c057188f))) (q (q (ReplayFast.packedGroup 6 0xf9437f807f04b2075465e834b0bca053c61180f70336003c39388570eae1f1c0559161019203143e28cc4829f019c5f1816f0dfe01fc12c801f23e21c34385814f081e1d160748445885a02fa17ac16f23e21c343858c41081d053e014801f0d5e1a8c356812b05ea053c09142fba2fa02220b7cc8905f62fc4351816f00ce1aac37f86ad0bfa2f8c65f8c75197a30fc02f80e10bca18ec3358ae909fe05346628caf13ba45dc0378137026212b422242fb987605bc35786a305f6454c37e86ad22ce19cc8d88415096232fc63a8cbd198a308c1a5848f09fe2a0c10a8bf7072505be6448c9502de2fc21f6ccc518a21c3437e87090b3a33042b78bb282df05bc09286a30d5617f438686ff197e31d465e8c3f1896179431d8ae9029a062c4ee416f80ce2f8a0a7c12d094d0516418876480cf2b640a2806700ae1bf437f8745187632748e3807d221a05bc3b68029005603b43ac8cbf07da32f420a8433085610c40a7825918aa30fc6628077033e1dcc0554759828a471c61d86fd0dfe01f4033816f01da007401487450eda476c03c87a118ea47b4644872d0c7630fc3b58759033e46c4662475980ae1d64055476b883e32f23acc0570eb221143b58c5302251e863a292008ee7015c3ac88450ed619fc6158c8519b91db603380cb019a45246004745828a476c03380570dfa1bfc3a28c3b238e30fc03e816f236a00ac0a78077052618ec65f83ed197a105421584310ee6330466283a3033e23523a2c14500ce1c3437e86ff18821dcc61d8cc100fa44ac0b7801d0eda05148e391b500ae10542198435197e331465e834b0e891db63b680be8ee7051403380cb0186033c62c8c0b227a310a3b6c0db01ca06423a2c3a3091e01ac1c58255a2661d020a7c14500ce1bf437f8c3b191201f48a6816e828f015c03c8737188d051656c8145019a327403a8147028a028412a814f187e033c0338cbd018633046458cbf18b61f6442287c901961f143d0834b198a314402b8069071604a42438cc28cd731d461f86fd0d561a8c2fe8cbd0bca2ef2133c83d0f761ee41a14255828a033464e814501860d120a7cc41028a033c6604145828a09540a787451972099c335822d23411d1612a84150ce5053e65e87fb04aa10540a781470286019c38686fd083e10946628cbf0abe1f1483e83f507de15fc223818d180632d40ba89aa8cd7451c6564255828a1d14335825504ce1db212ac66b029e019c37f83370e8a09541458acd18820b4c03a8c7d05da19cc6158c210ee603dc0cd8c18959b08b43a242558e8a053c6208c9100fe451412a466b997a301c566814f17f201d402b8745028a19ac8f6872d01561d5c42b87d70eaa21543a58147198230fc62d8cbf07ea32846014bf9832a1f1463d4acd98821fee0a78cc08e8b05143a291931931053e0a78415083210743398cd28edb08b43fd414f829e019c37f876d066e2b341708cb0959b051463c476d997a053e0a281470dfa1aac351814f0eda099c65c85fd0cfe3124637476d828a1db40a7c14f0ce51d160a28c9c829f05145fc814f0e891db664e867f187d053e5fc80670dfe10d40a78c7b186a45520a7c433086a2fe48f683a3028a051c03380570dfa1a8c37f86ad029e0cdc16982e105da12c460e876d0516307c5cb824715991db61d1807500ae02ac3ac88450f921dac6148cb70eda31aa60fcca7091e307a60ecc93191e30741a59119091e1dbc60ac7cf0715053e219814500ea015c0a78c07982a2fe603386ff066619aa3b6c07500ae02ac3ac88450f922fe2335c145240231d20a7d1c3188a02aa0a2c14700ce1bf46038063028a10540a7867323fe30fc211876d01d202fc335893c8edb1bf466e8cd518d2157a0a7c4150dfa106420b8c570abe31a46664145980e019c0a2814f186e449c3b68c7a984310bc6674773886a10bc66e474d81561dcc3ab4145980e018c0a3807500ce1bf437f8c83029e30dc89380e518f602fc03d808111ca32f46018cbf028a1d320a7cc9f180e019c37f833705da0b4c8a08c8323da30840a74c9f997a320c60391ed00c6051c03a80570dfa325462a80ab0eae215c3eb8c89187e316c65f808122b932566418672990f01ec040840e984301d402b8c87052602ac3ac88450ed647946104c5b8696316a614c38b001a0d2c08d8c28990b123c08a4c7b833a3312622cc450eb221143e48c47197d301e56c8c06989b1ae48324c07828e301c3398cbd189730fc6258c74980f301c6608c75028e1bf435586a3085e313465e4c6d81d23172625c6fd0d561a8c6254c658f8e317e42b87d698bb01fc05f4c5788363342603ccbd028e1bf435586a3180e19cc2fe8c75189230fa603c1470dfa1aac3518c75180e313661f8c4b8bfa31262f2865b1779301e20c814700ea10cc65f834b17ee2fe66228c4697ef1f1c3b9c8570fae0f821a2cc0323e23222127c0570689051e03386ff0ee6051c06580cf06661f120a7c673187d051e033912d028e32f20a5c0ab22ae04520a3c7730dfa019c0a585630906157c03a8057028e093c0a78673187e099c2138c9d17f21f1414783a7032a2fd605587550eb2215442287410f920d1603580050715053e127814702961dcc03a80570dfa2fd461f8427068a2fdc3e488450eb202ac0ca814f189a301c83e822d1891301e35186ab0bfa) (ReplayFast.packedGroup 6 0xbe606c82f895d302c4199428185021c5256cd1990fad2b560f5820c959b045446ad14b0ebd21a63ea912e90cf11bc0834865857a0c7a431c30502a521861a3838c90bf1ee4383485d8c961f7242dc5d1070521663f986a090af03dc0ca874f0e9645640a7811302a60b4c182832e90ab1c1c392c7b906790d4629781d2869f0d441a786b685f31c9422542f385e61aa417c484d833a449217dc07305f5051e20f8146908b033c63f484380ba4692420c42122c120fe03991e8907b17fc856463d832e18f241dc197190120c620c8c4e905b01cc63b482780ce2f721dac3b7076901ae02b806a8b8f1aec2e345c98d7617220a9c07502a502260398088811b01cc046424d80ee09320aac07502a9055e03a8156871f01741c7438d80ba0e32042c07301090f8e03c83e2871701741c5439380ba0e4a1c8c05d0721086602d82188237016408d411580b2045208bc059022d046602c81188227016408943e180f20f82043c073010d022e039808a88e71af423943e780f20f9a371c6b90dc51b9e35c86e688e31af42384823864e41322e5c6bb0b95170e35d85c28b8b1aec2e24819909a208a3cec84d0f39204e42688188fbb21743ee479390ba1e4a395c8450e551d8e42287628fab2154606472390aa1c8a3ddc8550fa91ee63dd87b88f571eec3d547998f761e623c5c7bb0f15204640988108fff204c3ff47f390261fca3f6c8130fd91f4e40987d2904b20ec4164821907620923e8c83b0fa1206e41d881a8e6b21a439a480990d2209a403c86910411eb63d688088fcf1eb43f347c38f5a1f0a401c831100d1fde41887f68f0320c43c0472790ae1c9a3dfc8570f7d1c1e43287068ff7218c38347dd90b61c1a3ebc8590e0d1f2643087068f8b217c38346a190861a8239ac83f0d41003e39a800e8e5f1cbc007472b8e56003a393c727001d1c8e391800e8e5b065439647a38a6a437a3d0c05121111e36073908c843b018c10e422180c6088210fc063043d088e031822284b301fc12c425380fe094a12bc07f04ad0c6e37f831a8a1b1bf4286450f8dfa143a288c6fd0a21142e37e850a82470184091409b80f6026a037c05f00dd0c7637f831c86331bfc18c40ff80fa03fa0b4c07d02d1059e03e81668a271bf428947858092422a3b9c0e319b11dc60338bee8edb019c5f5476b80ce2fa23b2c06717cd1d760338bde8eb7019c5ed475980ce2f5a3abc06717a91d5632887148e5b01d4078817302a51c9620190808d57137436a86f28a47195420443458b0e426a19cc55f0ac2117c28843078f5a1f720a8c0ab0dfe47f4199414f90aa1dc2055ccaf00ce0544291814f0286019c18391ed0e5a471c5f18cbf18a2327402c819700f2034460980ef026e330c05581ad198a1d5439240ab829e050c8e38c510a4632740688cbf00f2019c5f18339032e01648f6872d00c601f4386912b02e206441a280d7198201bc83f83950d5632ec65e80ab0692122c60a875c8eab10848a146ab80c6105405f43078a46053c886814300ce0c1c8e38be3197e31d46288c9d032e0ce403c80d1051a304c077813719861aac89581ad198a3234392c48902951aae38686ad08f6330c6288c1318ea0a340338be300be065c18386ab0d4605c40c880d700de0d14660907f07a632ec6638cbd0bf212b423785e109162dc21a2c0d100f20d142b987250ea918f607781128c7301f40d687448abb019c5f043ed8ae6110219cc07d0e1a1bf437f855c860f016402d8c1a829f30ec6578339029e47b48a9806300ce1c2c2918be3197e32746448639187e18ec18380e307da01bc024804722ee0a0c6308c0f12dd0fb661f8c9d00ce2f8c1e983ec860f32fc0a791ed22a6148c18386398ed631440ca8c9d01a247b43968cbd00ba02ac3ab88570fae0d2c3398435198a13fc1f0452380ce2f8c17ac0e10561053e61d82f5029d0ce6033815182622f8a0a7c14f197e01d4628819502a246f42918c9d18a2034463a805b051a02ac3ab88570f1a30fc0338be300be0c1c07183d30c7201bc6448013067118e6146806717c61c340ef863b049a096c1308c03031645ea291cc3f193a0fb633e8cc68673038c02f870b0dfe0f4c66c806f002e011c1448256860f30fc64e867f198105466578c75236205420dac05f009201ba0a8c06717c6331427f8307085e0ce40a8812b03690ce664e82a51912019c5f180e3193a1bf438586ff155e2c7c1228a01050608bc66c8cc6860f31440ca8075193a034402d828d198a1084055875b1062201c3aa8855100613fc32b870917a61c3437e86ff198216741f6856f16322b542a783390d921c64433886b10d2217442c87a310820c1c82982fd151d0c1e31c863d060e1c1c3508179089e148a335c60921810f963ad80aa868b105c8cd414f829e30ea17ac06717c604c4657416f818a46020a7c075029e064c05e91670ce6305c1f28cbf18ea30fc65e91c1069617940b78c2301ee0bd431d8c89068a47ac633803d001e1c9c42b87570f8e02ac8b080c518710bd63518c75017a19cc61f8cbd0bca1aac2fe870d0dfe19ac57484ff029a33144ee81a7031505be63a80bd0ce630fc65e85e50d461aac2fe870d0dfa042c0d1878518a213fc335863b19120d148f88175031a27320a7cc3b02de09041a291eb18ce00f463a805b05ea46f461f8cbf00ea)) (q (ReplayFast.packedGroup 6 0x1bfc38a479f89d21e7a8ffc35d23f3169c2e151f785fa439a8f9c64b0a3a1304309835d194d46f62d791bc997f192c32d85a7197e18fa8f8c2c1059d47b632c85ad0c7d0de632a809905090dae1b58379005d47ae327832703fa0a7c13951e989ce32ba8f3c1fb05a147962a08ff2a3b735e47b7839d1ee1474e7ad8f730c763df241bc813106d472e305895ca38f0ddc1ed51c58d72131c28f88caa3873eb472882611f8147063288382a37b189c2e951b983fa172a8dac4dd1cc9469e1a59130a32f009410e5191816e02d4040807d0d4e1584289513789b2399279cc0b700fe3ce2815d0610e313ce63398cde9e231acc10682ca8d431a843f684709e1b14dc2074f0b836e04f2734c7dd10921b9a731ce691cc605d47024f09a34e1c1a726c07b00fe194c7264f018c3241c277bc07b00fa14d40c7493b8a5a44da465cc590f8922ee05b80b5010201f48cb85610a1d22862d385c4911f02d404083370155220e30f86e28e7b1cf48c88883004602d4091832f1176223c8da83031141223e44788a1064a0adc040807d11961eac185814d128223e622f8c50919701f443888cb1282053478248cb810201f422f8513113b14e486e488f816e02d405684e11cca1c4438f91970abe074c33988f91196222c447889d0a7a196c81548cb829a232a47cc08100fe01f47808f091e163c3477b8f110ada18ec4a648cb91f224ec49e865b03763ce245dc023016a048c056888111b613848da8e650e221c7c8cb81d31176232a8dac1271c551e9e41287a6a35f20e43e451ad8f92206c2e151ab815a0ac2726c207050d1cf68c888830216393444086c5056e187c16d873d0dc546968c48718a2f30c8c8bc518d8d660b3a715c07b00fa38867158e20917701f444088bb119e05340dd8ef69cd71b148d24e2ba31a39ac0bd8e2a9c43388477b51a78f5646ca8d2c2db21961cf639e885295b3053456c830aa343112c207519b8a7a140a8cbc08100fa117c2885195806601ac8f3882ca32701ec03e8531039e0632441ce4d1106464603d807d0a6e063a732c6d50ded39367328e4c9d1f1cec3e44cb7996e11c2633c6b918cd399605a812700f601f41978e8f231a3886732817d1c4146360b981751c0d3a3e03d807d1c563bdc0bd8e6a91cb14f44724e4d816a0cbc03d807d1e0a39340bd8e8ea30307bc10f517d8d2a1a6c24a517b8cce1f744359154a2f3192412287d723320c220fbc1f503ee1ada8bbc6b703ee0c7a8bac1e7043d45ce2c18560a2df0394154516788460d2c2f28392a2c717941c8516181ee052a8afc07908421f528aec2391ef5456e06380d119d1455e0d5831502cd45563638718a2a703948a6c1a7017d452613a914783d2095a8a2c64b19b1450e30885cb228341bc371513f80c212ba642c45f190944f62989137899e324a897c5a70b9144ae35c9107a0b20c9c8835127864e4496151907aa2471a1c890c73b109d446661f838aa22b1b942814761820a1d84035510981ce036470750df8c760f8a85cc7770ea2021a0a9c19b01ee054a400c7b9100142b640887faa137033c20b814a90cf010c433508b876211bc845806aa1230c4c198508d81de03dc6fc508b8ec2041a844c0fd21f1052e02c814aa10b03bc0bd819b02a647d408a508380a200ba83fc6db0d6d41f614581d904ba0932826c1a901f2048a7e7c19722b604627d8c31504ad337e122865b1f61337629b80990321336e27990ae99b316942e24cd7889e12d42394cd5900e2052669c4f30a62166a668c52d08f1333e22f850c999b196c38c4ccb8d524352664c4790d62174a662c3730901330e152833e99830c841864cbf8b8620ae409882a99771f2439d868a99731acc2eb4cb78fda1fea65ac71f0e2932ce18186f69963145c2bb4caf8a4e116423d4cad82be2192653c7eb102e170c34d8470994b116423f4ca3840e0b3a650c207193f0af41674c9d8a5202640af818e99330ddc2404c958f9220943214c9388ae11ea648c37b0bad323e29c850c991b14ac6424c8b8fd61504644c80d0ae932160af850c99030ddc85c4c7f8b6600ba63ec4c318f71afc865873f8d7e1cfc4234c798d7e432a63bc5b30b6200ba63ac4c308e20d5c0c88413036e10dc2bc4c6f88b2142a62bc51918ad31ae8e5833c98d30a8c1374c67a20e1b82630c2bd0631316e8f187fd18b347248654c5788a2141262ac3152371314e03d80d9017d31462948510989f463c3e34445834e039c222411b80b2123c42090a90235312e01d8059018a311431e8c49a2961d2a622c17d0109310e2988190988300e41ce838d187f09540354c3b98723f541d88fca98730e741d38fce8ce310bc3384c37835203e40b34c358caa1042615c0b30ce5167e27885998b3e1c442cc4be9810a2fa40e04c2981fa0af40b34c2381c230860259088983f117c29285510a15307610682bf0599306e2c78714983306cc2b04c1780f6063a60ac2bb0595304e07482b0981f106c3ea4c0d80660ebc6014c0b8dda18d2603d14b225d300e5eb806a98030b4c19a4bf983661d125fbc1b321392fc61a3838a97df06bc030915097d707040438be9a31e1df25f3c34f07052f8e21a867497c31d8c3a74bdf986611025eec74f010d2f6e08988d591aa04125ebc743231e021a5eac0e32121086608a912104312f4e08a90a70e5d) (q (ReplayFast.packedGroup 6 0x173c7468e9f00be34541dc8ea50de2018c73f83950c6a174468245e78cbe179a749c65f22a93a362e7926f0b16017c3b28e909273152449c4d0f9a1e0e54746805f0aba173c9108e9187fa306a687ce931d22017c1d18d0e9d1b3a847468e909d43017c6874e8d80be157438983950b9e11dc388852924ba0fdc1fd857b0a7201841d183a91db64024783900f091e13fc42d82cb124e1ad435484b09d071b0c86545cf9d62173c75083a71d0608b47464e8380c63a0a758c0631cfe173c7588e889d6709847da4eb1845a3a82754c0b906693a862e7857b0a7244fc030805f1a1a3454681848f2481173e60985cf1d523a841db8e9e9d530e9c1d18ea88b9f017c2e78d149ce739cc75883a707464032758d001076e3ffa757c05f1d5620f4757839f1bcd3aae1d38eaa9d5f017c41e8dec9d570e8c1d490429d4f02bc84782ac9d470ff47424e9d854623c274dc297045a3cfa742c0670e2939de33f90649ceb1cfc4254e7380be36b46d9839f1b6139b6031805f051a0a2c6ba4e6791e60a8c45541518e2a02ec0108bff02a139860108011238138b66098fd09a3b1bc43aac7150bf7194431a45cd804200443aa83828b8f018c7cb923f1f290eee1dd83b7077240ea1ddd033077640da2bdc5fb0af6017c68a85cd1d3e0ee47528e91076e3a843788e2d129e0ebc92480631cfe3474936837b1252171c4a14d1d80be34541dc8ea52492018c73f83951a3938b62bd805f1a2a173474f83b91d4a0edc750924900c639fc1ca84e71a3b216c682c2291ce5171e36186e11092211c40b87ef22fa08a42e345cd80be15ec75180610b9a49ba2bdc395017602bc2bd83a307520e9c6828eb11d5a3acc688c57f089534162bd83a3072a49941ca857b073a0e9c1d180631a2234147408e9b1d52139c73a4d1b995e158a688c05f0eb2018c03080551d5e3aac7428e611d3a16442c5858f1cda0ff41f78d111cce4974285847510b608a473b4d1181ee065c06583ef07fe3a9c709841f02ea38b2682c05f00c217362bf8587027515ee2bd805f1a3a0e5405d80af2496173492a92828b9b17ec02f8d1d0af6492c43d848300c2340c6878759072a02e402a802100224a149108d19249210641cf926d1a3604d41c1849b093e341c2e686b7032e034c7e791611a220b4c6828313066d492e030805f2496136c09d528580be018c68580af051a0ac468641e183c6078439a524b8b06161c2e7cd1b073e34622bdc05f1a3a01846818d0f0bf615ec68381351a360e7c2458d190b0e24a22bdc05f1a3a01843ac8395036e04ec925857b0afe16042738d19249249542e78714a497017c9258d1c8bf70e5405d80af00be159421f85fb2507112c68c52818f9645a48539171000e045293fc39b1b9549f62d386470b8949ee2d785d4a4f31ac435284aca46348c46c447d38fa6214293bc89f0376242a939c6350c6616bc2eb416f80ea05ba2fdc43f072a02ec05792730bf60ea42258eac8bf710fc1ca80bb015e49da2fbc5fb0d4a17da939c43f072a02ec057927324ef112c74f52758a66324a939c43f072a4996179839d24423a6c9328395073a488474d80631d0239d642d82291ce949c693883bb074e4012938d0010752404a7fccfff073a3fe2937c3952441216e010801110b5489e7a292269df3174413e820c9c5b01cc01980870e9e1d2c8ac87d50426044a5f0c17d17c1388e7118ef902f638b2711c17d02e6388a936c0bb00c2017c26a9039027632bc851526b8d7e1c5a934c5090abd499e32a8099082549961bd86348e9b01e41a5874ca4c714d423f526186960f8292fc19b22c1497605c801d20ea05a2673cce719d205ec69f4ce782fa05cc6734be1810e2f84083525b80be01cc03c8cf107f236ba92cc0b9015e0ac415283351f6d495e02f8dad074236da92ac05f1a3e0e8468a52538a3a15da928c5611ac5493e030805f1a7a0e84699523b80be35941d08d5c8c1f251c91d860e85e70bcc921524d836e04e28dcc64f2371492e05d80b90ac1492692483a3075e3a62924c05f1a2a0e5c68952478a2e462a627cc4f010d173e01080110b9e0e0a6f8c3a3074237c281cc05f1bd60e8c81c5245889e11c2921c06100be0c0c09f52258dae0bfc9124c41868e3102920c2a511e53cfe031805f1afe3cfc1198f64a47f018c02f839f076e35fa7a0c06300be360c7a082331ecd243691f84b50982243291fc90f096e24a280cc0bb017201842b090190abd247e48f8215118548f63df8360a477233410a8946a47319cc2fd501988be12b2801c05f1b810bde80185e520310bce18182f3017202ec2708561066a3fca179c0b900c6018417986d705ee0b0c1995237a1ba48d619d92338f7221c2918c2271b4d48be295815f031548b6077814aa4570fec38a5229815e0ac2913c06300be35e47b082331e793d1611682291e894896031806105760bda307c0630c1e0e247cc522380c616bc2fc50e980be36b41168fba9017113c87485750fde202a910c0bb015e112a127c7470f960e8c12750db8336436a0fcc6b10d6a07e290fc52b032148761a383990715486e078817b02a948660f9821ca42f13fc0ab521581b2061404d521388c20d5435b521189f205c4182814d2252352a907c0d700dd483663586e6a417050c185520980c6087c01280bea40f212440b85c2a403) (ReplayFast.packedGroup 6 0x106c2a7443980be018469983c11b5a078c1a88d5d032e03bc08a91590efe0e549108dd301a610fc0e0817102fa33dc069805f00c234cc0cb80ef022a429c0318d7f015e0154008809b04b610e46c88277087e10ec6cf887b051a0f9221cc0d300be0184699819701de04548ac877f0ed2460c0318d7f0172007403b829103be052c1258439060a07040b381731a8d0efe0be83be8b9f02bc00882790135167603b81df0e4d100601d83bf818a021a1a8c05f030e04d46ea418780be0e5405c80af0966061c234846f098a371c1df859d06a2398402f87650e2a424c2c4871f227e24da1dfc395030e11a402f846f1b8e398426284c100c234cc0778537077e0644259805f0eca1c542008539227e073c486440180be375c2c49243129d0efe008806300be35fc0308d3307f20ffc04c8dd11ba601e420b92291b3e0a3406a814b032e066c6ae92151a8d061e02f8061096602e400e82d7077e33dc0c38d4702d2061409d418780be018469982d7077e33dc25980ef0eca02ec0578011033604543b49139030e026c32a859d0b9e10043758919124e12040a683f91ba2485c38a8dd70b124262375c65500c212bc38a85892125100602f8401080a374c1d58dc68b9f221c93a88848b3b017c03084b30275061e02f80611a6603bc0cd81150ed2447489c83bf19ee12cc0b8810702aa010c6e383f91ba213fc6eb813b080e017c3b280bb0172061c38a85890abd0efe02f80611a6603bc1df8d4703362b342ce43bf8076017c0308d3301de02e400e816921f205c4083875f0ec6452c3a781151b7202740cb8315010a35746c8825b04c245bc6cf42d7896601846578919095e14e42a882f305ab246c263892483c7017c0308d33072a120c1df85cf1ba6078c6ea84890756375c6e382d505ad167601d817b020d12463b1877485af14bc02f8765017602e438a8d1b1cc10b56030805f0b1204ea0f1c4b300be0efc6d684e709e604d416a852f03c50b561e0805f1b5a0efc2e781351ba6357406980611a66065c2b280550b02375c24882d503821dfc8ac863d05a60b5a16ac05f0b9e374c5f283c1015e06040bf82d50562367a16bcea91b710b56340867f2349078e1e0805f077e35742e78765072a02bc008859d0e2a14e43758e610bfe371c0f1817102fa33dc32a809a83c70f04021805f0b9e374c06980611a66065c1df856501de018c6bf8be500aa07043bf876322b2041c31e844f06b20b5416b84950fe21fcc3b3885103c61b9c43e872a97c305f45f546eb80be18846ec45cf80be01841df86eb1aba173c09d4939807603145f045cf8782017c2bf8dd70b1e14bc0308d33032e018c6bf87651826367c0688d130e2a33dc01d85ce8fa7017c030813a8dd7017c0308d330b0e16446eb84891ba90efe1ca80bb015e112c1df460f8ba615ee358847e877f017c6d680611a6615ec6ea81351aba0e5401080111ba61f4c2b783bf0de21bac2768301075a0e0c911860e877f017c6e98dad00c234cc2bd8dd5026a35743e9856f0922120c1ca84f7129e0efc1ab853308fe116449c43bf8c3a0efa3e9c05f090602ec05c85611bad0efe37087d3077d15ee24484bb097e0bcc4a743c1817615ec057839508960f046848d189b3b017c6ad8d61072e35721d6c05f1b3a371c6e983ad1bb136764138dcf072e379a69ec3971b0534566ce83971b4515ee684805f0af63452689c58f08061c522e7c0af00be015400f865507e6094c6e88d9108420a4417d8261055a367a2bdc5cf0782342469e857b072a017c689839b1a3e13cc2fd4d8d80c61b642fc4d1d836e017c02a8d1d044a456c0628cee9a3b0a3468e4d0d884a02ec02f87cf0726176c2f28d0d0cea37d269ec58b1a313486030805f1a620e5c69b4827874249fa2bdc3c11a12173c2bd88270e2a163c68cc05f24923462413c539017602e4030805f0042007435686a30dfa1d6c5ff90fb0962123c41389269a3b0a446c64d0d8ca218b23aec39500c2017c3ad8d31072e0e6c69b8d3d0b16163c68e475580be018c3ae87549a13018c6848e7f0b9e34846868e6f0b1e162c7424e6f8176343405783950895343668683af1a123a7a690cd0d076634242e783951a423a9472fc6f10bf534866868039075e34241e085cf0af60e54057806100aa007c7fc8ed907e6343c0cf8ffd1e62195420184210196094c7278fab05220bec13082ad1f75345e13580889a1f16449104d0d9a120f0474c4d0b8b5e174a684c3c1073a018c73e9229045a3a1a683c06300be360c0698d529a0b1cec3dc86870eb31c0c19d43c18af634142e7805f0eb23a34740852f1cbe0f0468383a91d223ab2683c19f084a02ec031805f00aa34646858ea11a3e0fbc1ff85910bc2345c6718d07108203148b49171052a19cc69043c18af634142e78d0f1d1a3a0472f848f06ae12cc1ca805f0bfe1bc473783c10fa2213c37389371a1a24ec42d8d089cdf173c7378d0e9d1708b47014e6f8de248a41ca86350ba23a2c031822d046639ba745c0631cf208a47384e5f8a5e017c3ac80611d22397a740ce8d072a018c75892211d0248a41168e8a9d63017c9108d189d1b341402f83a30742347c746805f0ba234346844ea180e601e467183f91a2d343602f80631a16089c9148d0c9d1b34141d18d0f0742017c68f85cf0de20e5431a4d059a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4057806100be00740088919124e04ec0e7847b110e05a49088d4b210a33ec1fc809b1bba13fc83685891bc9161e17c8187074a122c13f87d3036e1eb42c381cf227e23cc4438329060624dc3f9c33d0f661f468e4884a8f5b0b5449484c70efb0c0c49b42d580c212bc93a853905e60b5426084c5129d0be6030805f0276061c1e0805f05f2378c1cb84191b9a1fcc45987ad0efa03bc02f80550e6201cc03c8cfd07f2377a3d6c05f01aa1eb23bec39500be061c17c8de3072e3734466852f017602e40cf90390fa21df2459c05f017222ca466c0b900be36fc600827f05f2017c6f1843f05fa23323f9c06300be361414687ada10e369217cc0af0782061c3d6805f01de02e40e9817105f233f401d87f3090624343b4918f011a021c12d80c705523692486c05f0172045c459cc011b7d1fce02f8187017202bc1e087ad03a602ec17c8cfd02e21fcc2b08dea8fe70f0401d80ef030e23540f1477190221eda17cc05f0ee20e5417c47ad81de02e402f801d0aca161c89f8deb033e109424781e30ede073c3d688870a9e13e40b48d4d02f613fc67e83f51bbd1f467308caf1926158a3bec18700be378c41e8eaf17da1dc413f871524521bbc2c48da5227e37ac2478e77126d09fe0c383c100c2017c008801f04fe34b4077877d1b620e5c20c92571b561f440cf848f116636643f9803b008233c477c8d6c8fe7243402f827f072a0f040308d2d01de1df47398db1030e10641cb8dab0fa2067c24788b31b321fcc3b4911d231e126492b80631af202bc02a8acd10b635b40eb8727069636bc1fc8cf1019247ec0444acd80be018469680ef017202bc234810702e2139c0e9490d84fe017c0c3877d1b620e5c92d8daa9167017c0308d2d00c635e414680d524b6052a3e8c49904fe017c0c3877d1b620e843e88e728fe7126413f805f030e1df46d883a11ce60f040308d2d01de078c3e8cdb50b0611de21f82f31cea253a10bc03b00e603bc0cb83bf018a1d3c3a591590e561f5410b81128767456408a427f84fe032c06680c3030e0e8c02f855d072a48a47de8e4305f23c8a13fc18707520e8c02f855d072a018c008801f076639cc7fc8f75201e08a41168f551f7a216c2e88477041a09fc60587148767061c1ce806307663dbc1168c131f710ece02f855d072a02ec05783fd0766304c91385d107f61c54855844a8767061c1d483b307de402a1d9c18707520f040318f7b045a3f041148f5700c23b740779271006a0e5402a8079083e0d2c3e887691a1e3ccc31e81970766084c8b847d180c63dec05780550b3a3eb413a82a88efb12641ca80bb015e30142e3c05f00c204fa21dc58f0b161c520f1c19f03c3123c08a4187830e48a43e8418783c2061c1ca922903c61df42e38fd5076e10ec7e945c78efa078c0f08187072a10ec11685c688770ff421d47f190b611a408442f981760be23bec13503c11bae135808483c707840c386eb026a078a375d229003e04d461d926f0b1a161c240913f0dd6100c328865504a6399c3be88b311520d7425b90308efb3a7425b8eb31cb11bae1ca843b817602bc225805f0eca42020f1c1e3076e0ec481741e3a0620ebc81941e183c2078c9148f2683c7061c0f08063045a3c720f0c18700c601840f0843b2452078c0cb86eb1d8d078e0c380630efa061c1e080cb006a0e540318061075e0ee421f81c10efe1d8c0f187f3045a3b1c7c487f11f311fce0308fcb1fae3b343f8c85b01de11a408347d180c643a47b8443b83c2061c1e0806302e205f421d8f951cae1f448c282291eb11f46031877d9f2a08b47e9443b830e018c030843b1d8e48a4375c22d1d9910ee00e817101720f040c383af07721bac0b3816902fa07841ca80af00c6004407781970876171c71c8f891f32026c1fc84070efa0c547bf477d80c63e4c03c805f0eca14a438a92291eca02ec05c8f5f05060a2c42d85d1213611d485584830ac2142a21dc3c102e2061c375817d087648a41168e468b9f14a4207443b830e0f04914843b075e0fe41168fca88771df405c801d02ce0c143e8843b0b9d1f4603b80791f660c5480e477d803a0a341488fc522ae3e9a2e7c0af0022026c12d819701de032c02a91ef0e62460c11681e30422173c1258fa68dd705cc0318eff245208b47814623887e223224cc06100be04e20f0c1e1032e01840cc8ee700be49bc1dec57f027507861ca80bb015e078422543b3a2b203bc31e82110e550d660be9111077d078e74d8f3f04523d2a0f0c3b303c607821a8c58b1a2507860c383c1006a1df48c7843700c6018402f805518860d4443a813b0966139c26d84f3110a221c44f86bd089e1b0c31186e1109e211c3e887ef077a12641ac80ef077e1c9c0f08e38887302bc15443b38aca061c06581c106a302e40b8801d0782061c0f18e2302d214940be8e4f072a0d441fe8e5507620ecc72c8e5f1cb50d46030805f0eca1c542c7813a83c7017c3b2852f00c2017c689813a830f017c3b283c100c236b469980ef03c6061c6ea83511aba065c08a91590efe10e43758dd30b161fcc06287f08fe7162c2b2805f00c234cc0cb8765038205f43f8cd1319ed1bae2b2805f00c234cc0cb80ef022a45643bf876f0f5a1d9405c80af003a004406981c102e205f40b98cf71a8e026c0b4852f0caa13e438a85811bae) (ReplayFast.packedGroup 6 0x65c0338cef01a20a341d681db0906123c62f8cff07c215fc27c855a85bf04d402f8d6105be48a46d143f389ce163216fc19700be377420f807900c6360c077805501a20a3439882d31d5236f2140d2290501085e3a7918f22b2076c08a80a9070a085a140c02107f20e5416a83ef0022061c031805f050201cc67d8ced19de0e8421f8d0110f6139c42d822719d50a0601083f907ee0b541f7801104fe04d40c383c10172017c00e82811ac2355c67484192476035416f819f0336358c69f8509032205a216fc03b00be018c6a9828d01de0e5402a81db05f6447413587f11aa10a0601083f905aa0fbc008827f026a0f0407781870172018c02f8055003a065c0a88cfb19da33bc20c80d3087e0a341d681dd091e070467f817119ce054e284816882a3065c00883c101de061c031805f00aa00ec0be80c508022f848c7843f03b6360c1468da280430b540a88153072a0fcc01080bb17fe02bc21d844a82a7061c16a801102a20a04914827f026a0f040a982df083e017c6ac805f1b36018c02f8d7b01de02ec05c828d075a120c247900307e315fc2b042df80be36ea0a9c18705aa00440a88281245209fc09a83c101de018c02f8055003e0b7c6af8d811b9236840cb83470086034414681db2272463c393859d03ae364c6b783f11f62095c6a4830502e6054a1f8c25b04f2311467c43ad832e03440a542df830e09fc1c382d50022054491483c1072a02ec05782df08960e1c140813500be162c2bf858f09e60eb40cb819f1ac50eb638a834b083e0e5402f801f186a094c1d6839b07e217ec6b243f180c6017c1f887551b110fc61a5841f00be015410b8d1d19fe123c68643ad80c6017c02a8d7d1ab6085c67a4387817244b405542818176017c010807905022ffc3b5428185020b7e1ca80bb015e0d44225428180f201cc1ca80bb015e017c3ab8cf907e20fcc60d844a83b71da40ed91ee82a3061c008815100be48a468a828d05aa09fc09a8d9d01a2065c1e080ef00aa0e1c140843f038a21dc0ee428182a20a3409a8d9d01a2017c6e58043068e0eb409a8d9d02a236f40cb80ef00be015443b81dd038a06fc2b282df050236542ce91ee870f017c0089229030e0a9468a42df80be00740b8817322ae352a140c05f0eda02ec05c8427084a37a46f28be3066a17b42f582df0ac2126c35b41dd8efe1dec8ac87d503b70e1c08a415180c6017c69e8d7c80cf0e5405d80af089610e42c5858f0caa0542008c2d504fe04d40c3839d0b2a004403383ff03b648a479241db80c60ffc1168f1a80cf00442ca818707520e741e082d504fe04d4077839500c6019c7908f1b1c4a22cc7898c1304663c5a033c5951826004416a827f030e0f040338135045a0ea407783951c4e3cb411488b31e29019e0088187073a0b5413f8135045a3c92008c59505aa0e5405d80af0022162c22540118b2a061c1d4839d07820b541ca80bb015e076c116844b032e032c01a80ef0aca15fc2c784e70022019c5f080af04520ac4725885b1c61019e0cb80ef03ba45643bf81c102fa304c72240118aca065c0658067015e00441ff81dd22b21dfc0e0822902e2026c15882811e9107760f18e2c83b7065c0658595030e0ea41ce83c1006a0b54077839500c648842bf858f09ce136c27981db03ba078c1ff8f8e83bb15940658067015e018c00891590efe07040b8809b08060ffc7c8828124e5076e16a857f0aca065c1e080ef030e018c0ed8e371f1e05f460381e283b70b542bf8565032e12cc1e080ef030e0e54031805507de173431e885b17c22fec71d8e3f1c5e107c1a5848f03c624dc3b4876f0dce317c39387cf10920f840ee81db108213f436087668c7b03bc7208fa3077e31240f145cd80e601e471d4595830e0ea41d1839d078200d416a827f026a03bc1ca80bb0172018c2e687ad121a18f47cf8f8b24523d9c7a085950fe213543af914b03c615847ce463d874608b431e8229119918f611683a3075218f47f0827d087118f61ce83a30c7a48a41168fcc8c7b0e541d1803501de01543f8875f2452452c1fc822d1fb601e431e490d8746018c4868acd1c7a48a41168e48959b0ea41d1839d01de0e540318acd1f3e22cc7c54acd82fa01cc01a80ef00aa235431ec197019600d4077863d1076084c1088385070e44c2486c3a3121a48a47a0490d874608a411688cda4523d323d6c3a30f5922ce06180350022007c2e887f1041a1d8c12d874f10591eb60318f1f245208b479445cd89ce0e541ce83a30752173491480631fc23f347b3885b04523d322e6c4e707520e8c1ce83950b2b0a5c031822d1f3e3d0442d8f8a8b1b39842c4c5810e290b560c3806305aa0e9c1d1858900c2017c09d87ad0b9a16342ca82d5030e0e741d3806700c63e34753822d18711eb62e6858d0b2a3a8c16a45cd830e0b541d383a300c649bc2c4cf9b245208b47ee4587a27e24a217cc061095e02ec05c85cc85ab061c17c848b0b0e0b5449484c70b111736657855e8b131df413f4587830e0be41cc839f00be161c6e58eaf09160e5429787ad0b121c7c2d085cd11e60a948438da28b9b018c02f8d831276216c6b89087044e368a2c4c52f00be1db40308937027612bc49d85890b991eb60c382f907320e7c02f85871b9614bc1e083a50916018426282d70f5a12bc29c8e748f5b)) (q (ReplayFast.packedGroup 6 0x22be0628be883b710940ed41878c06061a0eec0d103b9008606280208bcf1b1c2f3424f819e093a447c0cb0381046e0cf811a828f033c0a343f380f60fca01ec03d1a2d209e1d48826911b067490b487b8c8e47fa43cc1cf19a521de213916290b703240434843834e45ca420c0e9055920fe01d8c44907b0324606482d8526210a400c05d10811fc6019883e878301441e04355882e0d5216fc1ad05bd054e0d6815285f324ec17c43bf80760efa3d6c53724cd1db636a91908ed7191c897475f8c8a47b23aec60122891d6e28e8cd68eaf14ac6424755818620b239bc71f226d011e023920e8dd71bfc447463d82be143435a831e8c4720a441a86868bf7137c25745ed8c0a07f43278cd88bd72fd4000800b223117360f382208b3b1acc2fc459581de00d441d911f00d5164615e831a871f0d1c1c7458d886619da2c5c4350366157a2c4c321064a266a2bec52d08f513f630986090c3a2f32249c6db0b5e17ca1ddc3bb1079123618f827521650ed61dd8de7076a37b21ddceab077511de310861f16c510e630086130c222d9a201c8370d0d0fce02f80d721390f0613a85d1075b07a410643a188b214321c3c6b7069e0e162db802e86ab0d241f04351863e0cda13dc5d100a2083431a827b0dda48aa178c2e318a90b7e218926885af0c0c37a42d58102018417882eb03e61adc1aa802e850317dc2f982f10db2048a13fc1af066909be32f871910da1e7440c82d90d3a17a20abd1f502ad076e03a805d090e067439b921c830f1b042d292070dc506060c0891b097a24620c0c4c3097224a2007c0bb015e01841ca8187001e06040ed83a707463bac2258181001e061c030805f0276076c1d3806107463bac1ce8ee307fa017c3ad908083b7018402f875b1a720e7c1cc8d371a620fbc1fe8d3524de14bc0ed913f1a76121c1378cb5126d09be030805f1a7202e400e84c505ae249c09d84ff039e05a469141db80c2017c3ad857c8303018402f800f04fe061c0ed818104de04d4692426f872a02ec057844b0746018409a8eba8303076c030800f030e0e540318181074648847649229045a3b3a0c0c3c1001e018402f818119ca05f40db81db072a02ec05782170c46112c69b42178a6e06420c0c05f001e01845ec81db096609fc0c383c124de34dc1d0924f087e1bc4914894f1a56085c446817f03021b9c42486810fb9085e02f800f00c2076c9378d37245234ac21f8099054222ba0eec17d0dd5076e00781870782076c0ee839d006a162c2bf858f0b221594030805f0eb61c541a883fd1d723b9470d80cb03322f820eec1db00c2017c007875b04fe061c21d83fd0eb9076e0c3800f03b60774030805f1a6e493c1ca806100be139c42d8d27042e48a4695421780be018403182271a5107761ca8187001e076c030806307460ea47768ec909ce216c1148ebe83b70184690839d07463b820a8c53308fd042608a8769223a0422033c51908a211c2010c03b17c100463788634801f0b541e0827f030e017c09a801100420a041c38067001e020c0a887130e2214bc294925d0a6e339c31141518782061c16a827f00220a040108067001e020c0398437072a48a40ee815103b50776730840e83b70f040c3827f05aa0044010828100ce139c26a82de801f061c1e0827f05aa0044010828100ce106421b8387026a018c02f800f1a0e3604676843f00f2076c9148d7683b7017c03181351aa6065c077801d03b604540a591591cda1dfc6bd81c102e205cc8ab8d4083b70e54202805f00c602ec05c8483091e361c1f98560801f0f040c3827f05aa0044010828100ce0e5409a805f001e139c0ed923b10b648a46a882271aad076e1ca802105aa003c27383c1030e09fc008828100ce398429784f309b615941d08419070e12cc077805f042e0e14247848d04de076c0ee80790b1237820eec0d3032e03bc02a81dd054a07120edc3c1030e09fc16a801100420a0403380d3032e10640778055075a01e40ed81dd18be07140e083e1065205cc0c0833b1002140a1d6c05f24523682137c187078203bc16a84b304fe0044010828100ce10641d0800f09b613cc2738217091a124c1ab8135051a0a54148818707420f041d6892504de19144b0426f8d0e20d43c987eb216a1c140c0826f113e100666e88b6875b1b84424884f10a61fac39d87b90d0e1c0c380833b08e223c210bc0d3032e159443c8937075a0452007c187078209fc16a801100420a0403383a1083204d425980ef042e120c26a84e1001e065c069843f022a21ec4a783ada2b2052c3bf828d038a070419487390dcd003e1ca841901de02ec02f80551abe48ec03c834b10b6354402081d7001e1f3c8b383932406359a16fc43f05aa09fc09a8011030e017c05d80b91252123c92842178782061c13f82d5002200841408067087e24a42478187078209fc16a801100420a0403383a108ed019e09a806300be015416f80671b06085c6b0406785be04d403383ac87ef42b42bc43ad807603bc031805f075a0d646a943ad81060e5402f8055042e355c6af915b051a0d2c1d6819f1ac615fc91043ad80aa085c01d808300e603bc02f801d03b6463c2ce8d59010e35540b8915719cd085e01d807301de065c0628217077d0b7e09a80ef017602e4031805f00aa0b7c1ff8cf919d233b403c841f0696) (ReplayFast.packedGroup 6 0x1b847d6d06f11413eae37088491f4f205c89d88a09f47020c8f54f9f864e279a7ced02b1065356e32d8d5a9f370f94401854e9f33191c30a82a5080622827cbc6c908a6152488a871a9f2b152486e4095812a085a616c08118593d7e295815f07d63d7a7c9c6290d553e4632d86150e2e461c4504d598a2e3562727c5351c9d09a635e82689d5b0a947c8482b89ba1be2134c53d0a2e3ab212fc5a70d0e097c134882b1f113e4630a86869c4b1914712438782b601f437f82bd070e11fa7c7c51d1b453e36276847a9f17196c1518fe49f13169c3204f5f9ebe0b12725c6ff22ee376259ac52b02be32342888e4b166935663648d5883db07b48fc4f5f812a063a7acc51d0a2e2de2783cf070d15099e133868a9eab0a8c82a8f4d9e0e0cea7a5c8370d153d268f98cd69e8316b43678659042a17a279fc3731cb13ca63d8879304d93c9658d832714590b7602d82dd11793c8e35d8d40903b20742e54f2182be3c4a78ec0b30ac11fee32487fa9e37057c15e8f13a1660b3a783c73b0f693c0e35e851d1cd1316e3618c5a9dff10d42ad4ef9854a27ea771c6871dc620ca776c2a10d0d3bae39f86e69c93435c3908e4898b30c9c62c87b31d3131f629e8c7c9dcf0f7c1ab84089dcb44743e34ee3a0c2397a770c2ff21cd3b6e3fc85029d93094c19a8c609917130464590b49d8f196c6834ebf866a0c6a75dc2a30d0d3ae609a818a900f201c4194eb3853e48da758c1e70bf13abe32d86cb0e2d30f63ee8c3c9d5b1f74435871c9d57213c41085e89c7f050c71f4ea9a17a432a753c5af20fd3a96228919a9d471b143608a7c803314dc3288019012a0dfc6944ea18db2157c21a85fc84df1b2c1374e9f953e13045394e9b8a3a14645da4e8d9d1a2c0a74cc29f06753a362638aee9d0f29e42628a6a9d0b147428c8b189c9702d47254b3588621582566c07b010202b405b91a089773a145668b3509753a167468e871d093a4628b8b7e9d1b2db45c384bf16713a1e25c84c51689322628b8c889d0b2d7425b8ba089772dd425d8b409913478c29d8c889d0316b432c86409cff06940c54e7d81b60ab273bc31b063a01fc1624e7380fa01fc18e4e6f9466478c51442c5858a0b1c0174c1780fa305a0e6c1cd0322035c09d475f94c21d7c52f4a578d8a1b0c52b4e6d887e4152694cd290821399e2158bfc9cc3196c9354e458a6a3912280c53b1912140272fc66722a9396e322864d146138de3228e369cb314d427584809caf48d438c4e55a246212a727c45709a611e2725c1b3218d33de3288cf69c9319446c14e478a921c5a282c1430a09391627684809c87196c31f8e418d2a1c6271fc1b7031538f627a90969c771ec41a14e3998620f6271bc64d148138be28e851716f938b61c485e69c4f184430e8b609c4b19343258a3a9c4714f48c54e1b8a3e145c4e74ded897a131c5a54deb93b2193c4b74de9853e477a6f3c53d21b9378e5dd85171789377e2a4853d174137766ee8bb50a36275a6eec5170a3e27426ecc253063d375654c85171521374e4ce8517133d0ae615c90ca9b9f0d5c23f4dcda0de1b826e5cb290a3e26926e4c251050d371e36c86b69b7f191c324896c9acb191c6b24dbd89d611ea6dac33d246643726d8d05917f6211c2b48c389b5f149c22c8dab80a211fa6d2c66723da445c8aa4da3942e145c50c4da1866a0c62686cd0d094d3676323914123f136560fd8f009b27193c3ee408f8a6e023a6c4c21d0bf916f62de90729b0f146428e8bb29b071bfc83a4d7d90261eca6b8c051070535be0fe90708ff70c9c3fd4d6789862a626b2c6491409358e2a087169ac314744bf4d5f8b4a1b048db4c7f8bb217541bf8c7e9abb06ec1a14d5ba46a341a6acc541231532de35e8cb69a931b046a44d578cae341a31ec52b0c79355625c84c31735354e0dd88549aa30a5c1414d4d852e0a126a5d06f0dcd352630186e28e4b1c94438432d85860cb418c4d418b4e191c69fc1ed0b8934f636985fc9a731b642fe4d37976612f45cb4d33829a26ba698c6c90a92462a694cbfd0856104a693c0bd066934962bb90bb0dc13486308861316d13476299837d08fd346e35f8c589a33131c25f8b9e9a2f003c48a48ef801e23ba459c6c3116532262558c8899db192c6764d15898631d43734d13a3ae1c6a687c3750f59343635885f29a1706dc66e4d0986ae10dc3d64d078d961c62680c143031d31d629b884910a21fac4088c7499ff1b64253481d8fda207267ec7d110d933ee231802e99f31ac435284a699ef0dd48de4169835203e40b44cf58bfe1b9a678c6110d0d33be42486e299db18447344ceb8c4a16bc6424ce98c4a342a673c82919af20d43424cd38d8e197c38b4c958eba1a1c11385e8990b1b4c2f94c498cbe2e325b5c53d0a822daa59ac4bd098e2cd21ddc4630d6d0ed61dd83b4988b15245ce4c3b8a7a3e0a61cd06121b9217e3238b22867f217c19f4c1b86ba42d22cbc44709de165a606c3750bad302e32d906297f731ac82c420986fe08242eb4bf58fba21244254bed80b23f3a1fbc1bb07ed2fa63258706905720ac2e24be58982130c5b14be1854a32ea306c60d1ce92f660f78258959b130426184b5169925860d081d29253196c6264927a366246e8eb8718921b191c2d38c94919b1afc46548b78c962f3a459c4bd1195))) (q (q (ReplayFast.packedGroup 6 0x37567e0822d1ef5371e29a905708f507260c8818f039243e236ec6dd21e136c604c8f0c9b433a7c5404d999b322bf458584c11651366674684c509862bd25bbc1cf0b312db65b6854916ed36567b08f451b3117ae02e85ea996b14c465a47f98d7e1fe268dcd1b1ec208c46cc4c358a6e30d26b7c52b0a15355615b8215216d352e10a8f849a830a9491b4d3781f612b268dc22f047235e267eccfd24d533b632d90c088db1afc35d8d9d08da2fd266bccd7098a12e45a54cd7967e12fc5b94cc595de12fc57f4c59a09a062a5d2c5311989229e00788a68c8709043214ba18d8e2eaa321c3df0c852e6e058833496df169c31f4a35a3ee0af416790b302b23b240f48da09447196c89186e694371aec6764945902e335a465c4510a3214c40a1850318ae14e41ef8599030a102a459cedb0fad1fe636486cb15191c9638287251a0d1c5e369871f09de43d2336c6c90a92114c88a87168aaf02cc2b1425d8cb60972226c449088602fa132ce4921ae09942268bc50ff2155c33690d3173519b625f866c8aaf1fe42ab82651c9211344a1894521ae2f145c08d550a322ebc0af845f18a23d7c5d04809855618d47f147f984ca113472490d7178a1afc5e190cb0d23211c8308ccc8cdb3cfc5ac455784ca39242268bc3146a192486b8bc50d72449c591444d84ca39242ab866d089a2ee486b8bcf057a0b3c85981430ff6434c5d2444d8a6a11640af844d0a2119b672490d704ca155c5e78b891e3631f45dc4557857a155c33690d304ca39245d08f588cdb19b486985568cdb155c62c82651c922e843fc864923ee19b43488d408ff3286c63e8a2c8d231b1435c88cb098620222abd1f70aad19b669b8f25064e31f450d455798b20994724866d0ff21a443828dd50a2e2c6c2ab8b928d2319b43fc8c5904ca392416790b30286346c348864914463e5c516469191662e4c3488a868cdb31641328e4916de19b4382851d160a36c453d466d9c92099462c866d0c92286c63e8f21145919b6724826518b22dbc35c8f211a821b1486588cb108e19b47924b6f9aaa12f45b74d4194f631f45484d37960a31f458d48b38d7222ca68dcf250ff62c441938a2298b3099486b8e49057a0b3c859815f1bc62eec0a18a3d0c922cb41938691166b47dc55146918a7a1b2c86e886b231612ac348906684cb0af41324557897a36c2226c53508fe0fe40c743858db21adc172c5b50709099622682650d7e0b942ab8a37164e14d462c84b31926120468c837316b51fe622c815f166a1fe2172c44d0aae28dc3278b8504ca1aec59383271a3612e45cf82cd05ca361c30c8bf49a3728dc5938327170a23347908d86927f057c18d45578b4e191c49f826485cb1bfc0af845f0aae0c6c6ec831f05ca07da62dc5490e7d30e61b6847e9743057c22f8b35a1660c6c725855705ca0b2a1c3c02d0419099613282cf2166057c86b844d03f62ed45e58271070e2e843648ddf1f210e1e16781fb0a6a169c4a7845708fe0d5c02885c9102a418472f8bc90db20e1a34fc69f0a0509a62d3864704d122866a585c48fff46fc68d886c8aaf057c3ab85571d7d1fe622c8b34889b11341328d6f1871113622687f90a7a186473a47fd864e3aca3fcc44d059e42cc0af81fb0d7647dc86987f914622c7c54a8d370c9e0c9c6d891068ff712f462d47f9a1a61fe436186c515051fe62d386471e011136450853d21ae0b3c2268b3314820c9c14f923723ee2a9a226c51721ae09c4859815f028607ec35d85a7089a17146a088150ff239ba226c5a70a7a145c138853521a6371c226861b162e2bf48f18e590ffa0d5c40985c8889b1aec19387fb0f8a1ffc40985030ed611346e748a1859e42cc0af81fb21ae388c5e08a33164209c414f90eb102622843b583571b2939be8f190d3162e0c9c5144e2396420c9c5194dc7a1a639bc3fe861b102628542e483571cb1365630d8e5916ad35be2618f2118fa35bc5188b1f0c9e0c9c30c8f029adf130c35f86470c323eaa61ccf211f6a099435f86b918722df45848a1d1c5e14f4193918a98733ed413285a7127f1afc6ca48098d7e1ae471186b91f7109a630c8d6e84cb0af413290d71c922f145968b8b0d7a2f3c51e86490a3a0c9c3ee886b1cbe2f344048bbb0cb609a2404c15f237e2e9c22f86d91c95099686b8265147209c440486bb165224fc74d9126927f435c1328a3916520c9c15e827102be0c7c12081fd053e2436794833a8cdb14f461c454788c216d46e345458cb6185412e4265a1ae09c48fb826484e3193c3238a4084cb0af440490d71e36099451989f104e21b92132d0d710123c6c28e82bd0d7609945318aa7152e1fec3ff8ea504e3050c78942658a3a1aec1328f1b0a3a1aec0b88fbb0b2231840a182410d963abc19387dd0e0e1f24486918b193e1b944358799103601e42a3854503f624fc683827104da1dac3368fbc9d5f169c590853d1d5d3ef6063803f22fd3eee15e8c9f2166056419a46e58a3a14f475286e521b93abe32d8eaf222e1902404d0d7170e287c58583271f6a1aec78d8b7f0a2e14f43ee886b21ba47dc540425fa39e110212ec64f0d76097c3ee87d71a8220d4404868704ba3e22132d1271665097e12f8835102e20a445082651f113eb60fe8fad0dcd36566ca82ce9f73285c8938b009f6b193c3238a1c9f67) (ReplayFast.packedGroup 6 0x2dc05a85ff12ba483c18186f9215e1b544a48561126615046eb520f92a2186c27a8912a41702dc3394c7f8ca231fa903c65b11f5324632885d28af714cc1bd857b192147fe30b86c323fd1f0e015846518a21f0c28552039606147c4cc51ff9b9a41b28fdc9bd0a3a275a8fcc413081e0d5c1ef8cbe9ba7374c28f851b1631154e1f485530a1508062d982011921386e70d89d50a362eca8fac32b0a3e1f72678c64b19e147ce13b8c30a133142484c411781de045a8a1c64b22851fd689987f484ab095485d511ba236170a627c0c9189e42ea8efc0cf208907b632381ec98d71b1463551d7808e04ea84ec0432139470636583252349461e666918724f935461909053067609046a851bd864241ea141c2970505141e0fe927c86a70d4c2838bfc998b0c8c66251b784a20c7a8d0c2bf0595466e15591978ca6081c93d51918ca6175223cc53306f611e27a8c43522a53d2e7a585ca863706b418d4f438a52142a6b9cf43246235ca7a1cf43045a08a47a84f439e8608cc7b5518989ce1202055cbff069a02aa77ac2b70611387e36288829c3b387477a8e1ea2ff19442ec4e1d82fa387a412c17d02e63872347c64522fe209431f8e430d1e46228bfc86f0f921a3438c50e3a1c6414a8bec533090145de683923323b938a635e85210fb9387e71481731c3d3bd60bd8ef4a2e7187c8b9494b92961a2a8b9c6150c162f328b7d197017d459e01b806aa2c700cc042516181ee04528adcdd709fe37428a2c1ef0bde087a8a0c1f704ad44e61a5841f071944de019806aa25f19343258a0ea25b1b143618a668f8706b40b347538f861d4a890c9ad0a7a26aa2d0c71f0b41447e4bf821513a544662d786250ba9445e0f7821c9a0b197c749860b054a21bc6828870a22b320c33a43ed873e0fb2658c53b1961136638f84d890571b5441547ff897a1ffa888c2bd0d6d441e308864b0d76319c34a8d3e88fb13ac23e50fb86520cf287ac54f02aa44e440250f18cb6251493e4821904221ba875ce93230e1d72874c4f116ed436e28d8dd5864a1f72141c5a71036209414185c499cf339c31f47a98e3e13bc37945038f52140a397c0651a363752394c1a100fa039c394424b8696107c02e8079033608948f783072306463c1f0824b029a022a022c349008a1cba80ec03501e205cc0658155203a01aa863c19f09123c6a860c425243942f620c848b243942ee20f834b071542ce078819502a942b62b68199111d42ae07c8152a11700d4845509d868e0e6423783609e573cac793848f1d6d0e8629383a09e9310fc3258f48a1371f2c8538114a10b48cc7a250818b0e242c17986d50a8223ca83fc51d248a253c2bc507380c2231c2fd88bea0df0adc9054fd9836e04ea22ac0ef08aa125a774cff70bca3faa6dec5351b793b560678578992b468c035494f86ae10dc1eb42b98a3a130c15c494ba2421b8a4a3c65f1dd1250e15b82d885073e240fd82410505161e2c380bb0ce5243e2d2864b10d621b4437881710321cec64a48fb8c3e0a843268e548b0f23ec152858700c617dc007890f0c4e250c3258629129e17fc72a865b1295161e47d80af0562251c2c3894f0d82220c42390611d25161e152860b20de018417985390cbe3f647e18ed5091e1bc42c3506f80c63f9c7eb85e51ed506062418181124a12d44a745978a5e165a0eec03b03b9093e20c824e89b31b5426c4fcb8a563f2a61ac09918692dbe3238b6e9f1b14d47c64f898c8e3e22104c655041141b632391f89923194464843f383660fca01ec0c7007921e638f8878907f031441f4ff98a4a3fe282fc6d720bd09ee1e2827a8e6301643985067832a436a426c0751099103602c928088171034389840aa0cb065c78d5045875e00e40355043849e0e8c853883b001a000c88c4d938d76364a81fc6bb0fb9136626c86f2a0730a9483d503783f6172a819c4e70af931ae63586e28aef06ec28f8576a06301ec0408410a05f01f40408510991714746455003858a00bc0ad8463200540ae2d883710ba5407689c874297431afc5d04da18db617e2263c4c71b413a361c08e8ca01706940c450099eda08a46d44e77805e056c73b5003823e040236ec2c30db93ffe1058f129ffb16440d28ebe998b091413644c5998a12e42628af09ff315446674fe580de04ea280c5170a013f861b8845b08fd0eee36c83ba9fbb01f403f831e9f7702047dd431b83660c6a7edc15b031d3f464fe851d14053f3e21685609f9b14742bc4fcb82ba063a7e2c6a70bf13ef619c850e9e4b4754792485b807e216a7ddc34d005d3b6e76d8abd098a2b1a76dc4c31db53ee610a8b829e3703bc08a4e878c7609325ffcbff0155131e74384c71e353a661938e989b6736cc7df822d1eed3eae35885108aaf02c42ab4ba18d922e827c8c18502813d7e247925e9cd31ae47344f4586420cf2794c32123653c9619191b29e430fac2044f1b94ca29ac2618a729e273acc1664f0d95c615045694f03806a01aa780c197029536566ca8d6d1e8a3cf276dc4c71571127e81f8df12089126e24d849f03d53b268c685d49d670afc160802e919b1ae44664e4b88be35ba6cace4b1b293abe7b2848f1d813a966cf848f1a553a7e769848f1fad2db67f785731e5d2dae5b58b6c9d1b0dc4737d1f1059e0afc0174e4b8466089c6bc4e499b6e)) (q (ReplayFast.packedGroup 6 0x1f543ef84a301a6105c1f68e10904f0a2c146828f1c0237fc8a28e1690030e7c25247db871a178470a47cd8466380a3d4c1e703e20b3a11acdfd046a380a3b6c2e71c091d9688b873d85c23812399c2d31c0231546fc472f8262381237dc7730cfa3852375c22f044e08b470a8dfd19c619fc3b98e0e894b3844251c1371c090bc68a78e0683d71bac0ca81991bf2384c703904d094612945f981eb243237fa0f5d04d05e23804705812b19c604bc70883a7090601f403081eb1c2e30ac5fb41eb83d621dc0028c3e83d7109c2f28077052a018402d8bf3071a08a43e691690f9e37f43998749105a0b4c37d9171024e31040358dfb1c1200c40ca81991bf2384c703807d01f2413425284a303d642441a7802e8df7032c375c1271bf51aae0958e048cef17941a384270725167626189e68ac7387473144d58a6e102208ec11d02010cce19483328963052c2068493801a0e2a205c40b1eae3dec1148db68817102c118822b1ad9102e79e82371af10c6618f81ab0631072e0e5859882cf346c72440fd81fa059a11ccd73092608e42058d73092608e46b544939ae608d411b822b1aed102e1178d6887ef0ca41908988878f012c037433f9bca0ea481a433983f60c7617e8c148553113c25c847284971944299837b2061006e30f801a8493135493a4247860620aa05bc5250e2902d632a907480e31934893401b849617fc038801b016a1b5c056807b00fe0bfc1588d470de902d600d80b7015a004c01285ff05520aec17f82cb0492083410f86730925006e181801b016a02dc056916f048d09262ff872e848f17fc05682b10e5d08e61188239046e3cea038c963049608c402b80b7016a006c056808100f601c403f807d23ee45bc43288ed0e7a0cbc7ae8efd1c6a3e047628f7f0492091c0618033033603dc20f91a685db147c19281bb067d0a16061919484970a1412582ed0bfe472c36b831d0e3e440218ec5ff0dae0c743889100863b1944566837520610a1612582ed0bfe482c249424b84960a1472682ec850b02b4154424b8496219405a832e84970bb4040807b00fe01f4142831d12c639cc39e88ed1b7235146c78cf31b76366c6978247048a0924063824a8667147c1fb431d85da0a141998339016e19dc0128221063a483a19cc0b70cee256432d8dc4866702dc3398cea863b178418e42858666158c2ff84b1050a1bac05b80b5003602b403d801300fa01bc8b786ab09ea0f1c37986fb24162ffc3698131031238ac2058889111615247c142858dd602dc05a808100f601fc012807d0e1e1c4438f8285067219cc2878ceb0442167445888b5187622b22cec07f0546337c7e4894d0a7a24f2258c5631ce61bac05b80b5010201ec03f807d11d212c438787110e3e0a1419c88e70ce6228c28788e51f1512c62ff84b08ac739cc46e8e4d114a3ce448444b1815a004c258433390ca23b446d801b016a02dc056916f12c601fc2ff833312ba08547ae82451c9a22e2199c0ad003602d405b916f0ce617da176c2ed06662522289c6a90b3912c603784f506061bea205c07b00fa06247108894866702b4009806f09ea0c0c19943c7816e02d4040807d078e1ea437987111f790f1e040807d0d4e1db429285108667020403d85ff215e1bec3878711081e40c41e38acc85db0bb4199861512a10cce43282ed0eca178405a80250666087c6bd431d816e19dc01282210102360403f831d1b1617744ac431d9aea18ec6c542ed816a01fc03e831d05da1aa436d835085db144c176840b02160c742ed8765016a020403f807d0bfe482c2f986b10d6612c41a882d30ac61f6c6f0848f0c2a24ba3edc07d0fb618ec6f988011a9d1f6e03f807d11a2350a2b1c61512a5144e05b808100fa17fc2b185130d4e1ac433985f28ac7158c37e80b7016a020403e8d7e8ac7020403e85ff0a4a144435386b1241617ca205c0b7016a020403e85ff08160bb42b185610a4a144435386b1236217ca2b1c08100fa23e2176c2ed0eca02dc05a8027002617fc2af856317fe1b643ed8c8509ae15fc1c18827122d1f6e22b84cf09590bb618e80b7016a17fc17684a309421f6c2af8bff190b32144ab4ce582ea0702642c5ff0c26245c628c44707b91f6e040807d18a10bb605b80b50102008c03e81230ac2158c17685251f563682205c40b0bfe0c7405a8335016e1b6c176923888171d94040807b00fa348c6728d3b1a6a13fc212819d06960f843ed87772436340a18ec7651292321418e840a9aff14a419c4bff816e02d42af84d90ac5102e2ed808100fa36ec6a2840b1a5e20046e0431d80fe01f418e873c8817020403d86d3004e004c2ff8bff0e3e1c5c86186f3070615fc2054bff810202dc0138bff016a01f490a4801833603dc247909b1001321636980b7015a01ec009807f004a17fc17f86f50e1e19cc1588c85050a3c426a3c70f0509252630a895690cb01fc03e886491a303dc08d8d968ecb23443b2896300fe36440408dd10c76482c6ed476580fa351c03f8d91010237443b280b7016a17fc369830322b523464a492170c0a4844012821f1afe085417f88d0a42f18144ab5215867214a42af521180fa351c03f8d91010237443b280b7016a17fc908915b8dea1c4438f86730672143c6ed915b0c7624f2908c0b7004a1b5c33b8221241f376c2ef8d7e9293) (q (ReplayFast.packedGroup 6 0x46e00e8023003e03040d780bf085a383a004c029001237fc0a380091bfe381c0f58df7033e382c24781d71bf2028c076811b233e01dc700831517b1046e014811b0bb6087a004c009091b156c70340099c16123470b85e503d637dc0cf848f014603b408d8009233d156e00f8c00891b07ac6fb819f1c16123c05180ed091a052c112c1d71bf200ac014807700f23804706843304b205945fe41d7844a380c47681d70ab619cc70b42258ab6385c0f58df7033601d470580a301da0074011801f091a075c05f80e91c1e10647af87311c260b4c47c41d78ab6385c0f58df7033601d47058059014610542198435085e08947068e131c1e1f3c1a5848f03ae0e2a2adce070f9a382c21382951bfe17940f58df7033601d405180ed05a61cc408dce0b03d637dc076801d0046007c06081af017e383c216842b1c26046c70642e3885a15fc2ad42958052381c39e821c84330b4c11041eb8046007400f81eb017e381c70282e3173507ae70380f901f608640f58e05063e444a10cc2191bfe06bc2468e0f1c2e1bac46d41eb9c0e0a5470282e303d50a5620a80b3043237fc02d80f91bf201d405183e50eee0a5470b86eb06a10a560768029086a10cc7098e0d052a2232117c01f045e08c470188b919c5123600e8023003e03040d78353817e10bc70742198eda086214ac30504b10866014821c8147028c014821d0432028a0ebc3a31002338a051cdff052a385c3398dff052238040148259052a385c2198e0d1c160d2c21a8e13003a0d4c70782911c020a347018e070152029405180ed005600540118305058a0c546fc84ff111a1dd43bc9169060e0d54704848d1bfa075c395803719c6308c40087da86a70a5470b801f085e229216ac88b03d5076e32f856f033206dc29c8e0b068e10641ca81af086e007c1c687cb100619ec70a83d51c221664243854f0cca13e42db81db1c0e01dc4958df91c0212bc18a910e80a7020400f84311172020421888dd1c2e382c704801f17e6338c47385db0bca37fc8ba8c251bfa014c8c08223043e380401488a306a60b546fb48e7883206bc62048dd9c16382400f84311172338c20c81af17c6176c6204841882e11023e6c01f06691ea6113822f1bfa1dcc70a4765819601aa2dbc1af00ba1cbc6118dfb1c1206641cb916c89470a4c7434237894a08dc02f842d01c6007c70a801b017d08de3978dfb00be08dc70188d111b908de87e80e3085a017c00f82371c1a020405f43d3881a0e2a11bce0b1c120e64413872f1bf6034403c841f1c0a04ac6fb8197091612c20f0c01f051e22e470141af819e034c473401f9c16007c11b4069872e2fc200fc5b7003e383c3d48dfb0832034c8218ce3094a1f3400f8e0f073e1064069857300d2064e3b787e7088101a60f08e06803f06bc671872f1bf6007c6ff8c131c060a3406883d31c26064c3b28068832710947054069835e338c00f8dff00b6064c1f290a70d5637dc251884100d24232420c1af19c6064c08a8489094906be7058e07035637e403a81a51bf6032c0d98e13035e37dc00f8dff084a08b47af8e03052238041148dfd04ea210249ec32121c51d9603a876483ef07dc12c48ed81a20334473cdfb0e5e338a0f0c193035e06ac0d98df7211a0784709421b8eda086a3e6cdfb0f53069470347659bf201a60d58e06803f1d94608821d016201a4111801f1c0d1d9617e8e0480d301a42f8c219044501a603482379bee06bc7034069846e38542f78e171c16109c67185f100d2128a2f8cce3016208740f38dfd04660d461588e0280d3382c2478e170bb6064c16981190ede1f3c1a8839300d2002c006873105261d94703423799c608dc178cdfd05e238122dbc48f0947384c1e9c1b31c0d0d46247839085030f3c602421b8f5208720f8c40d17da01dc0058e010726176c8c041efa3ee440a0a3c2d30439007e705801700de0e543978dfb03de380470b829300ee086c0f385b70052176c5f98427003e0e440a38df7025606bc140892f0be20f4c0f98e0f20ee034c709819911d9051e3978dfb032e103406880d31c06304c707401f8052120c4978df7003e123c0d98e12821b07bc700807703ce37f46fb88e7091e384c0d9848303aa176c00f81471c1a043470780e90f99051e10d81ef03e206cc2ab850906a1007e6fe8df7091638442478e1303aa009400f80bf085a10c47078e0d021a128c671410d8696017401b8c47028e1f1c086872691cf07bc70081e71bfa009400f82931c2e239c5fb8e13091e382a473c2931c2e0a2c70188e7114524be0d781228ecb1d9470049178432445a47cd0d91c0d0b8624581131c22065c09a8dfa843338141708e068013001c004821891db120c2ed83951c16017461748e78bde385405980b1015a239c67180e3117223a670786831c05239e2f782371c29239633d8e14914703a470788a31c1603946fd80e119c6065c03b805701d2383c06083a32086123c8b38e130e821f541498be31c2d23765fc8e0691b7304c70148d180260204056801b1c1a385403783d31c1e20b470548b980be038405f48b580ca2252458c1271c0922b60978e04914b0a341488e0318da38021f8c42f07e1228e20c8e0a912b0504445c2e31c0d0b9e70282e71bfd22261a79082905b0bd4701882d032e1aac6fb482d904e017403c841701a6) (ReplayFast.packedGroup 6 0xd8615b8766807f00fc1b08753010d13264668c7918f6214c2b487b91e8912c62708e64894b12f47d944a3897a3a0a23cc4790321127620c9042891b065c0e044798a5614c42c5444586ea45fa211d0ef10d64754255869f061500162118004882b196c7c4440d884a15b4243838b0fea1322050c7c70e860e2c050806a87a710842b6854e87830ec485691a30ec90ef6078908a873701340c741f3848a07ca1a9c6410f4e0c221a8cc77040e079a19bc2071cdd0bd63898e8d19720b3a178c4df09590bae08986171b990b9e2618c66841b18446264155807e03140ba90b902a900a6014801504190b8630a864d0cbe100c2f642d58416327a11dc61f11060a9411d42959e9a1a1a140c205193d08de1948321131908d629089aa845f0204218914c8457111c84a421f972a15045d8421d8c9618042d28685106e170a10dc45708f108661608ca283e7191474041f186e645f20f3c6530bad078616d848921b9076e1ab83df1869075e12282b706460c220a3c6a90d4e498c090c2cf06ae40da089c6170b9504360ff8dc881db081416740eba3f6148428f8b86815300bc82b836d24c5014e74d8e91170d007e32a8db0803b06ac805400b81a6303a002c34921bd000e001800b19c600146ff828d052208a47018e011bfa002613a82aa800b381c00180a90009000e0018e0b001237dc029800b0832109c2128e0f2212385c00e8e128007381c0018dff000b1cf40048df700a603040058ce3043a088c8818dfd0466380c07480e51c1e37ec705810d2085000e70380091bee014c06080b3015a002c6718057045a08bc1148e031c2a37f407480e51c1e37ec0cb801f0faa45c43a0916901d600140018731042a20c4705401f801237dc02980e51bf6065c03b80750e66007a075c0530182002c671806b0746382a01bc583028d007e02980e91c1e00246fb80c10016338c03b80071c02044c1e090a71c121d1c82240098012086c6ff40099c160024899805301d603a4707801f0906002c67183a3083221dc85d83911c2e38342ed858c8013007c5f980ed1bfe17c436c80091c2212740f9821d01da0b9a004c01f00a6002c67180eb01da37fc2f886d90e8203a470780c1015e02b40048bf3076e00dc8228dfd1c12440c0f382eb111103b63a0805301d603a4707801f090603040058ce3046208a470a8dfd1c0a04bc70883b7208a38241e08e010522382c20c82d50bd503ae70180ed003e0484701800b19c6440c0eb401f915a002400f812300a6002c0759109112903ae0ed80eb1c05076e0058ce30012007c091805301ca22d2075c00b086e014c14b88b101d506be216884281db37fc005822d19c5014e0298dff0016338c116835080a70d440058ce304660bc2005c00b1c2a03b40058e1500a6385c00d805f003e0ac4701868306a503b607080e311d1014e0058e1500a617747054053801638540768dff00a608ac6fe405380a6383c37d81f081db06bc8c0917501d906be0058e150cae006c02f80090bee06bc02481e7005e16d42f986db220506be32b800b0bee245c076c00b1c2a014c70790fd1bfa382c2138e0907360d1c1c687c72306038c00d801f1c0208d40ec8c2508563834156825b0945014e472800b9c16014c70188270d5637dc0768e0f0e5e37ec0d784a50832065c1cf848b03b6002c25841db873e087a029c72f1bf623440ed8e1700a638120edc0ed1c1e1cbc6fd801f044a382c4168e0c80a7308c704872f1bf6234402981370432382c0768e0f1c220eac241841d035e1cbc6fd86ab1bee065c416834707a607842574053984638240768e0f0e5e37ec70581db105a384c0298e0c8433308c70486ab1bee04dc70882190916382a10cc0ed1c1e38441d5872f1bf615cc20e81af0d5637dc0cb8b450b32382c416834707a60786706843103c103b607681f185ea380a076c82711da17fc0768e170d5637dc3978dfb046e384c21481971c162f542478017009610347048677068e37fc1c985db043207c2112c4331171087e0cb848b07a507ae20c839710c1075e1198dfc806f00dc3b28dfb0466039470140ed83ae038c6718c131c063854217920501d9075e6098e031c2a10bc00f81d71bfe08b43d48ce283af17bc904415781ce10bc140411b8332457a051c0e922a10076671801d0236236a00ec01d003e1d14051401d8102007208dc06301db08b46ff40a39c06381c6fd8ce3045a37fc07680a305be0072051c01f211a37e405183050e7a0cda076c10b0779028e05384150ac2162c24184f902ae20ea00ece0d083e382a004c01f0046007470581d71bf20024212841f0832384c7068e0f089a0b7a004c2e11c2e0a546ff80091c26007401180a31bf61cbc7a88e8b19c5028e1708e17044a0024709811b043e07ac6fb80a301da3c02170c0091c26046c10f81d71bf2382c0f58df7014603b400e8023003e0b8470186391c1e11146fd81972086338c45c84311c1a01e40a5444585c2421c70142e1852a1bac6ff421f8012384c08d8e0b03d637dc2458e1109060a546ff80091c26075c6fc80ed003a008c2468197022237ec3978583043e338c0a38e171c1a17941a584451c1e20c43e590a705c23812246c48d090607ac6fb80a301da1cc40048e1303ae37e400e8023003e01e470684310a12155c05f421f886a210a0a3c4312131)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2324657907f118512662de8cb6865f0cbc05d8579127e12642e3806100be04e42c389190946214c3dc81b7219a3d1447045c7920a23c224cc49911e115e619788f111de249424cc4eb0b8d0cbe4788579017623bc24c88f10172018402f858723ee04e409f90cd036e12cc26f88eb065e24dc1908ed71fd60cf424788f2893312642c3893f91e215e627885c6893347dc26180bb11e215e424c890519e6432c42987b9219a3d14471490589be171a24cc1b7093115e6030805f249a113c28e84c31d0621243f58473248a010c42888110906159405c80af00c2017c4858579120a477c3a1911d0272074c0b8883d020a03bc0788e19030a3ad2485ccf305712416030805f1a5a123c6d64901992a070247ec2bd127d23de834926291e347dc47848f38ee2494a478c5c7093206dc4778d17001e22fc36280bb0966432c42987b90172018c02f83351b523db4116834091df489492c80ba90030a947db44d98b4a3aaa1edc6471f4d089e25c9244817723bc05d82271a06137c47942278b0e089c67e88f2844f018489f92790a7240646869080817723bc05d88f309ae136205dc8ef09e20f6c400890b0176018447888fd044e176c32f8675207a123c77842278d7e2404113865711ed23f6477805f0bfe111c5a1422780c2089c777848f2075089e48090cb109e1cec477806300be189c47e864b19e21a1421b83d706ae450c11382331b0923de477806300be17dc2ff862711fa192c47b8e551bde08b47d048f78cb62412478c3db100231ec485480191de02ec03180610e2e13bc480867509b21b1c32f88f3207a3bc47d0848f0bc2200482443db91de02ec03084b309b223cc1ed890b0e2e346c4808675090e12244a343db8966136447988ef00be12e447888f70bfe18441ed837711f923de25984d911e612e447886c90dc6211c8308d210a9247a447b4d219cc2241268dc4b309b223cc47780bb0e2e240433a860b0cbe1b2403088012082122c77948018c561fd447e44d991de018489f92790a72343448584d90e3e3e4c2ff862b1202200447e4d0d90061834480480380c6363469c85ff100518062d286010b85340e2c38cfd8a820bcc3ff890a99f7116407f43178d6e0c5c8a04cf38d861b144634cc98a82349260ec0511839183e328837b0a66183a274c62b06ee13a4379870f0e223322640c6052095272629a84808d4b1a9435384e91901072e26d81ca938327242a489c08a4730c4297852299d7389c6908bce99cb39440be8f3299c71ad41674cdf8f322512669c61508ed333e5dd853d1789331632d865f178d30162b78c048d1f196c3474cb98d761af45c54c99882e11048e78088990b138c296848098f3415c23f4c6d868e31b2637d23d0f8d31b602e842722d53196237840c86cb11bc0218364987f121c76c44a58d86129261cc6fd0d6e119e2338c3898770bc42308cfa987311940174c2f8caa08aa148c32910a9077e0ef8291049930967ef848f1fa5305635c910a981f05942338100980b105c069811b0f0503f60d5831301f9140e2a4850298030cc41628ebe86b303bc01d835897bb04143b18bdc97eb2fd40c44bffa19a439c1984bf5a43e23325f9c077051645c25f6c8f918ca42ea5ecc0990caa34a2138c271147a19245e744d389d607c2063c0c7029507b635d81ec8437134c10d4ba58c263d225a7c51b169d17be06f81b481a30a2c06885ee866710fc1994b958c961cba5b6c6470e89140e290814d08a2140c8d94b4387ba23ba211c14d0a36108a03ac07509fe10847cd4ad98a3e354a56ac7d72316466434c88b2959b2b8c28f8994944706ec87d499fa0c245524c6d2030a4214744cf4989a3aa41ba42fc85f164d12a622f8ccf186e12a24acc6a9095907de35486af0d6a07da497c0fb125d22560ca889492a7193475d42f18db20bc24a8c19520390f0601c83c087e306cc1f84119832e04624a4c6c91ac51f0e1f587c2928b1924662492b8d623f1248bc4e31749243e116915c91f3107c930464181d21902034c41900d123b613b8e7c91d309e4870422581020892473c5331871154e292855291cb030c89b48dd890e430246dc1732165165e38f859691a3149c63748cd8352443a236c64708d909ee0f4827a8d43117c75042dd8d7a1a8202cc05905b922e61938f54916b191472148b386420c2a458c5291e4122b62b28f8e914b2d0c2a08b4e914715ac7f74895818a33920cdc19b22c122361309162911714bc328844706ea1022441d13b0b9521de2758c9890c30a5c21b868a907720b413248318a821bea416c6551b05209e301864f18cd05de8f181771961200e32b8cfc8df706ec37d48018d8e1fd632f890f19a51f6e36491d924661c6a3e6c51b029a22ca3d4d1230dc51e9e0cc85ee8ef31b6468646898e3242fc344476d8db2115c25347538c9a1d1635c8bf48e7b19549004733865619343e24731856e2b62397c32920711c4e19487c48df7437491990fa8dd718a471e46ab8dfa11646d78ad48d3f191451146778cb6197c5e84641885e112a31cc6470c9e281a170c2a105c1185e35d86bd167517ce325865b128a41b22f8cf9d0d09087632f821c8bdf01dc8d445eb96da3fc22dbc65f1d2620842f445b5a22e1636630831f03560cd22c5c2ff182915a616586a90ded156e37687148a9f32ec3ee85731c75) (ReplayFast.packedGroup 6 0x207a0e9c1fb0b15071e191832113f5070e0fd8c9e837b0a04003863d191a094423341b98ca242520c0d0011eee179480a41458d6a256202fc05f059d044616786b524c502ee16786b508f502e610a860b04dd02760e3809d038502be2938ca480c7050c794406188320e2a02fc6b508fd003e8168f870bc2408a003c32f05fa0cbc007800700be0c0c48a405f800e003c45f86c50dbe02ec057806300be0184488864b0c2218d415882a504723f5c7b58da7129607ec20c8215019e31048a140618176003c00388bf1c3e0a9442987b900c2327c8ec88de80c302ec1038e99114d001e1138007017207ec0de81450d8a081c088837703a60182088c0bb00c622a4088861f047619343d4891f0cae189c2fb4145800e0cbc0a281bd044e13ac0dc86270c56256c17c8180837b001c1978303037a134c49241bd89a606f20e9ce59190a424a0dec2270d8a02e40fd8007123a192c30f90710b4e24820dcc05f09d6471a087c6c5182902e60878007044e0cbc05d80b9110a05141528329030f1ce470f406180c2017c275813a83030cbc18184a30b7905161818924817313ac08780b9015e018402f813b03a6338c819410f800e0cbc0878303059e249435a8dbc821f043c00382270176327c16786b51b7a238470f83210e71044674e88a8821f03ac00380bb059e1ad46de829f115103ae14b8054800f128c0034055813219541444007830e03ac11380af056205c4197800f0176018c030805f000e08547608f651aee39e4087848b006a04147b4814509e204d43a385871e2e06f40354007815e0ac422786d102e20cbc00780bb00aa044425c818120b213c409a8849108e214442985870fd61fbc40887b90a3a0aa423880430462084c17881b9000e06f476a4007800e01aa0dcc1b906810bc602186d100c2017c6cf8d2b1d4a043c75481051dca07aa003c7410e864474082800708aa14fc3ea423180c6018402f8f651aee3abc78b80cb188210647544111865e0c0c05782b102e2003c031806100be0604278813502223b046bb8f171cf2043c01a80cb0ec1044625980af0562003c030805f022234ac72e8eb71d9a00d4065823100d63b4c3a083cf079244cc76781eb1d95044610982110b0e02bc1588171001e02ec02f8111021e0bc47938e891b3e06f401a876085e3161c05d887d00aa123c17881bd06863a6420043438a3a113c3d887b70fd62044238875b0aea010c1a3843d22610606197830308d202ec030805f027606dc0e7858703023f54768848f05e3494c3b88340830f03ac05c806300c2017c0c3834306e617ec93c85c7078a256c178813b039e1a821e2c18701d60d0c0b88227015e085430582b100c6018402f8e791d823d946bb8f691ed603bc01a846f020a3d8c0a283c5049e3d9a1b9c77d065d0d0e27a84df126d061e0758227065e02ec3628187096613c426f813520b2161c424884f0a3a1cec1a189310c0e0dcc21b83d919ba24b44558327104d0f6605d82271a1e22ac326912a86e702ec82a8cdd11550d0e1a18cf712590d0e3c980bb19ba085c7d188aa830f089c0758343030e24c467b892d041a196c49a4187844e1b1405d86070dc6213c42388530e761e6c3dc8187125a0dcc21b87590d150dce113805f07ba0f5c2e88d55193e238a0c3c60700be192c0c3894f12950d0e362806100be17ec24b853900c2017c2c38fd9057103ae113806101d6128c1b98343110e137c2fd92790a72200c306889286870f6405d8329092a0d0c3d991c91c3d1256259806100be3f621ecc0bb06521ce482c4373894602ec07582270972416442987b906e6161c1ec83291ab90f66849805f00c202ec25c905910921fac2c3813b0a3a49141ab88511022211c3f7884f0e76113c362800f10ea48a41ec85ff079e1f4c15c8495037a06e444c86450d0e196432e8c6c8fa7018429c8f2b0ade309476743d98b0e018402f83d9086e15d474f86110c0e224467b889286e703ac25c84a309e248a405c83351f8d03ae113832f01d60c0c1b94579813a01aa1b9c32f0176227c19484a30af206dc09a83730b7b24dc057806300c20ac410a8ec11eca122c7b44579894602ec44f80af00c6018402f82b1042a3c5c0dd858709e204ea251c2a501750dce05d80610bf614e46da40eb865e03ac181895a81d71af407586290c4e227c4aa85210c961cbc05d40eb80be03ac1ee844700c2017c849813a81d71af423484f509e2227c2c380eb24ee0dcc67b895486e702ec325829085e7214c3dc8a22844f0cbc2de800f06e614e483982f309e2017c251822686e70bcc278805f094615e446385c711b2089e62886c310fe17fc371844710921fac02f83d706ae089c1b988c2844f148411345c786060cba2bcc2f309e20cbc2de806124f2200c30688d289470bcc278805f00c2125e0e7813a85e702ec2c3857909060bcc25984f509d6236446184a30d86147422785c71092211c42887eb0fde204492280430fa6242c24b857708aa06e45ed47d38a82161a179c2f30fa5171e2bc8587065e12d43ad87ed10a23a0c2de457985e6018402f88c709be04ea179c587065e003c03081b7026a15e4463907324f20be429c88c305e6236415c84c30d82494c469880f1b1a472467a4579865e04d40db85870af216f618188d88af3017c25184bd109221443f588111962)) (q (ReplayFast.packedGroup 6 0x14d4370884923aa46cc0a1818b036e2fec775864b0a7239a41d084fb15e508360e3803100ee02ec11d82290c960832114c535096632bc6498827209d083637388530f72418c33286631dd6294c46088bd02e2221426491d903320a9c43440bb99a614d45368759109606dc4248989031501de55f820d0cb62b0a018c03107b1016604c878a8063071c29a82350d8a1c0c3b082f9064600c425980ba80630adc77b85350d8a184437390631dd6302c42488470cca14e440b91d520c21e6c02c834316aa116465783a111a2498c0a1834d07f20d5c18781910b96170c441807703b2093409985a90a9e1e3c018872b1cd60b6411480ef0c6a347a1a1cde70a922d6c89e8b4a85f3071c11a87610d8a0be41a184b30a050d0e29a80bb817627240fd880e846b29141908a5283c3302c53841c78c2e071c26281e116c629cc5628b410d960d0c3d58234868721c425d42358d9646cc0a182350a3a2d747fc8b4d16d2113c66685a706c221aa11ac64b0fae418425d41e199a6078426281c7078a10f411a8b3b134e192c5328aef18d6043c0bc8595236508d60e381e1098a0f1421e86bf0c2e12e411a83430d7e192c21487ab10e21c1c6668521136510a626191b3028610a4290874488531ce47fc89ac868712cc2638a670a4a10a211ac4c5068621ac11a443d89662ae476d84b90a4a2aec214c55109510f1635f86e71092211c8308343087a1b9c423906110921afc3258ccd1c5226ca1a1cb3b135e1f4c71441e199a6208c3408171098a071c27c83430d7e0f145328aef056e192c635810f189a212c73a8571033210a4424884723aa41843cd91b303c213dc16d43c5838e208c25c85930986131434085952366050c3d283c510951e9629581cf031516563e887a48b2712cc263859514cd0d0e2598b3b0eb20d0c25c8e75036e2d1c29c859290c324a45384823898a1b9c60588530f72473457d4681838e2ae417c8680898b13141ec42838cb60a0a262c4c5158a1dc61908afc8e63196c666828310dd131666981c70e620c843b884b3098a16546cc47718642302c57d473195721a0628184b309723b6c55d8595839e15442c9cc1f18860fd42cc450398162b0a25dcccd16d10bf61ab82fc887b333459f42fd8a6e0cba11acccd16c1071e66981c6846334cc5a841c7838e0f6421e823507b2185c42588490fba192c1184235846a21fc4d342318c2e2cec57b8abf14da2d4417e82b7046110f630b8b4116c629cc5628b57136a08d43258730838f0cc425d81c70966334c30b88271b32140c5b18b5d00a6192c21e4503909639d43f9856d0789071e2598cd30c6a209c0e344bb8662334c31a84bb0906409c2818ff4838f1c8466380b5038d140e09a812f026e3cdc76f8dc31d2e032c2ca44f781ee43d225dc63519a612ec1ec84f70e72164c2818a728b2712cc1ec8331098a1afc37188530f720cf42c7c1b71d2e05f40b98e531e1e011c61b813a89ef18d466984bb07b20cc4663861710ea2184813887f0a0613dc43e87710aca44bc429852f211e1ee42c0858f0b2640a48128f370332034c20d84410fca1e040e28681067512ee1988823204e209c25d450396822b145ab8503169922265ab8d311699221e5348d3114cd1ce639c89a6910b29cc3f98a5290ff148428d8b3690fb1f5c3ee906110921dc45ab8f95169921865398a6910c2299a43ac9b5135626a4430c5491dd5209e29881cf1886062c02388cd0275208e0b8833109ee159429881cf1886062c02388cd1b863a5c76f8f37019600d40cb8900903f1aec8d6480f86ae450a401c3d915ee26bc5ac81bb0eb104060808d1d005d1fbe4bb851b14d111fe23f805f08ba116c10281ff005d0f661fb83d915511fb64cb8aa921b62bca3e9c64b0f6f19145b0478b8a6a32bc23d845d039102a629a8099031e056c60b8281193e07fc054477d90c21eb21e2c8530f7221248ea8abd15ea0f145354771a25a1b823b0cabf06422bda3adc0990391071e0e38aa9064e27ca17cc2f915891d665b18af718d629b22fec6b10bf906ae0d58e7e8e7326d425c89a88e5307f42f6829f103e1e2c6404007800e31e2350c0071871119e00384668cbb001c61d463d800e300219bc007066d0d460038350845f001c11742e5800e0b921c2c00707090bd600382f48c4f001c604460d800e2222051c007014502a600380a88c0f001c63b45fb800e1ca22e3c0071e2517060038e768b7f001c80145bd800e3eea2ddc0071ffd161e0038dc68a9f001c759444d800e113229fc0071cdd0b1600382c48a4f001c63f436b800e0daa282c00722a513ae0038c5c89bf001c62944a3800e2fda24cc00717f1125e0039078817f001c05f402f800e00ba24ac00720ad11c6003905a88d306ec661443d854a153a200c2bd05022f9c61a921317b10f7639e8a3487b30c84192899685bb1b0c22782b707b212642dd85c105b90f66361844f18ce1b8442487eb06c216fc92243c5a0a60cec120829705460de4506437389e6073c2d0434397ca2d62197c099186a063c1ef8504846b146411a42fd96a22bdc507851900e1089e113927c85f3184455f42f186c216fc03342878caa026414342838e76192c141868685130914411423b8c2229ca11cc61115f908c6190884910a647543dc830b06120cec0a68241052e0de44d7422799be) (ReplayFast.packedGroup 6 0x49cc35a8581069a35ba1b0c531039e062c44584470b3e14240d69164839b14c40e784e7139207341b04915839e3372488c6510dfa057421d88b1092d21de298818b02861bfc917843b08120f7c62b920714011df60fd877c8e2714c40e784e710ee062c4e4904d070207347f2436b8e26280a0f3ce4d040e086465186b3057e0dac0f348df8132237a088c37b0221242e1bd917c86a3081c1bb835091df3a6450e437186e223ba482c6491f592406152869e91ef081c2bd48f3854227fa31ed08700a90dc647b8ef706e216ea0d5c15b035618f2116c22d1f6d23c63d685bd003d23be1688c1d11ed1df63be805491d700ac05d48e78ca63b22471c1fb06ae1622446c329064225ca43ec329064e25922ecc64923e90d468f8835103ce1acc07643379c9a194c81585d907020cda163c6b510f90476163811c80231b7c00843dd8a6e0f723fac6c70fe91806061888c87db034c1f6449d81961272293c4c90a4d044677b81108aab192c30043738a620dca0e5c55503951a9631586a48f8714a43e144c98b621322188c6b9197107de18881f691c30ba4497445b88b6239a46fc51d1a29236628e8c7491a71aec3e242e78a3a0b9a468c64519cd1fd630a87f487a706641e9400b8332002a464c4bf23fd0fb620c83ec808b01e402248bf8c9643c21a8ce4d06a116ee2dd82d08c87192c3228aa08b130a1c3218c34880f162420388be918f25d419589e4918727fc195899a9183290c1928974917f162455648bd938a46fc4ea48ad9156281c1918ab491570c9c19089f6915322a4503832b134522a6193832912dd229e4528ab5064a268a2fec6a70bf9229619483211325227e62d8b1e821f319c087904e8e6b0d5c836446b8d72169c6ce846b0e6922665c2851f1375224e0fd8dcf0b95224644885210a3225f2448ca770a3625e2444c6b511ce21f2443c9a10a3e2c8a442c9810a362a42440ca7b0a3a2a62411cd87104521fe4b2851f13d521f668e854e90eb29fc28c8a9490c33d645c048239c5e2e12407c9850a4229fa401c9e71c5225923f6c61f021d1f46440851f119d1f363e6899106522aca3e6c321064a268226bc65b1291117626b87d082230444931820b08b91db622985490f991346268876c8d6f34dc35b47d188be1e962a88cfe86371e9418d8a788f4b130c25e8a748f1725e425c897a8ee32a6428f89808ec329ec25c8a868a23056c017418d84f2063218dc4b91509058e0b185110a1e1ad418d451182c6144227dc4fb14f515de591851d1609087e10f853d188910a6214857713411d6652f8a7d0472260a39fca9b098629f239cc2c7181d1c4e1918ab08d5b2a7428e8a7e8d031a04193832113c51a06521832313c918e64ba852114a9140e2818a790a3e25e22fcc5f913da191c4f745f98c92193c55045a98c72359459545959b7e37aa2c9ceb108e1163e0dd91dc8afb00ac2e3445d840612520b0c45d092d04760b0811c8aef0cac50245718a62125c0e781910316011c07c813a8acf19143268a128a0714846b044fb8a322a4227bc8ad1b46146451544c986de3242262d2351999119e233850a89771254819447d8406082c24a847c88af15042bb443d8bfe183a214c327065225b2211c0b11e39101e194898a88030c9c4fa43d98a6612541e2c37d09010f062b081ad0a210d861e3813a868706cc05f432f853e476217cc5210a32272a126c1fb00a908ee3ff8b1084730ca471440bb88c20e12008c23b0d8a004457b823901750046669801105f2212c42987b9189a472435c864b0cb60934187c7052399093638989b28177212c4239061199a2bea008c03110ca093466980311096211c83082bd061e0b3c0fd90cd05f208ec36290dd228600441ab84831392139c05d40119096211c3cd90611092205c0fd86c50c963a4c8a1814720e20d5c2d1869d1392498c85b801108ae083c2fc8b48861f334c01882bd05f205c411d884b1092213c40b84ab0f120c3c5798aef0c96114428c8c7d11061cfc62d8af506ae2bc42988c9f065e07ec4fd863505560a8426d81cf047e3f8c1e08f2c861f212c42390610d8a33345aa86c5108e41846668e9321ba214c3dc8de70a9247341938a130dfe2d6c5b2853116961b6420042f999a6313432d8b6085e31c8441d424d946a06f60af82bd11fa06f40d98ebe847729b411d88608463114417841c78646364a05dc8a50a7a15245a2407781320622018c1c700622d8c5398ac50d76192c05d89b5064a01dc5ab81e10fae147c8f48b5c83c341848cc90dd0a7207848d942298a7a491a05dc03115fa071c56287710a6a2d8c32586bb14e61b2c05d845924c608340db819103160fe40a188d1236614e4689420d9b6a43cc29c81e182860e8205dcb5721a6222428b8b5d09ce209a018ccd3006101de0a6851b1e1100c60f080bb0062071c03b84b3041a192c2598caf045239d43a28567169e4482114c52d0afa120435a83570d8a44ec8a1420d866226bc3ac86350b1d01de0f086c5017601dc01881c70dc2212442991d50f7246cc0a1820d1dd614e41d086b90c9647343f6420d900647a411841e1817601dc01881c714da192c11d81e1096625dc35c8caf14d21fbc211853d110e24ec53540bb99a608340e3803100ee02ec29a8229096632bc23d89c90f161ab42038827046b1c8483a42298d8a))) (q (q (ReplayFast.packedGroup 6 0x2122090c91901ee22b43f6411d8492139c2698b1522fa2bec1ab81fd097e0baa087c919165603dc2d48a070d8a187c593810f1612147426186e11092071c55a826511520b9a087c919164e03dc2d48a070d8a187c35c824909a637b43708849021e47d44d1410f8d8a187c48c8b27165603dc2d4824909a637b43708849102e242422d82c7146a051c16788ad0d56043c28b8b1e82171b8c8e488d281ef082448c818f01ee042c362861f0dc6214c3dc8565023a0ca48e6411d8d8a187c37188530f72211c83088971136276468390dd0c96199433182a512960d040cc87148217063c48c89a301ee242408e8b090a422cac08588a702fd047627390330206005c1ec410b92321954297818f1346242414082bd1c3e192c42484ab02062c2429082fd06ae0d7457d8447185e10241ef810b162a072c75f814318ae2c7c4588165085200ba085c2bd1212195462d8b1f193e22c40ff8279005e059418f410389ce40cc22d842907b103de0c7825b1232040c08e88a5021603dc11e86c50c3e1b8c42987b9108e1e6c42487eb23aa0bcc5c28ae1056e3ca4829894305b60cf4833814903be05cc3c782a9076503de45286c50c3e1b8c423879b1092475435c89d9137627544c984c30a3a0adc794905312860b7416d906701ee077c8e8811482171b1430f86e310a61ee4423879b10924754124812105e6116c2998655129a2b8423f82c7056e3ca46a8837d05b6050c0ff810b092a0402090c6c50c3e1b8c4239061117904760818919031e04740908231047b148428f8b8484630ca41798bc302ff192c097c61f0e8904864ec864b1376275415e828110ca1b1430f86e3108e418464f81fb03fe357c83889dd0b4604843508c7d139d048636c88bc823b0af414088650d8a246430f81030dc6063c2998249219a327c22d81ff092a00bc23d812f02021ce40a1811d07ae2e7c62d8bb2823b27544e287fb139d040e48c818f0d8a187c35c89a316562c9c28f8103023a2ad40908b0909860b9c16e86e1162a212442391d520c205fc58f852908be46cc0a18c8f0e3505fe3f5823082432c9c12487ff1629047648c818f1656040c59386c50c3e1b8c08e8b090c960b9a08ec2bd050224241248c9f08b62c540ff802f092a047475f8165113d040e4d18b270a3e241c48489030d8a187c38188a7057a1b8c424884f108e214440b87eb0f121e6c40881211612130c653835f06b611440bf8103193e3f3415c81fb083641c434e85ab0e4e1d0c8ef823f047a035410991ef033e0b6a228cb0908e61a6c0e185c4824314cc090847e85e71b1430f82f285fb268c362861f0d721b8c42488171baa172c0e18ab4831f2464362861f11b21b8c42491d50a6e026466e818f036e050c0b58f2905fa1c0c63542fd8412016466e81cf036e21444088849102e187c17e85bf11062b9457084c30a3a11446848ca69107082466e81cf036e14dc04c818f182e187c140815b193e0af40fd81ff11e200bc21b80bb08a22f0c66c8bc688a3130c7e642fd99ba06dc29b8099031e1954428881111d60bf464e8ad1089e2b8217ec2090132195442484ab102e472430f8823123a181c22882fd110524765d9844f172d23ae5b98b8511d612f465845bfa1a62e242df8ac891d72b240af8b7c8b7f434c49186ff193e0af414081fb03fe33642df88eb1719220e5e188d311060c8415e8ae091b3245448c891d21a62c24362861f164e130c28e86e11092213c39d86550132236434d877d04122caa3bec8170c96329c3be85c4923b246458a891d122a2c9a48ec9190d8a187c25e86e10caa026402c8b09089f113c46c49198d8a187c371884720c23b1a44ec1cf0a6e02540c58c1709b61bfc15e815b0b7e149c05d8633088e22745bb485f8b82217a488c1c324f923fe0dd8c6a91cf117c7a14887808e35e2430c6470f49217e41384470396422487c8029059d08261038655059e08243598c268413081c72682cf0a7e1acc104454f8a42153a3e6cc2905991e9637188491052205c3d2477d86ae1df23d2c5a71b3a238c93e460788a2237a2e0c4db183e15441fa8b768803081c26d88e7193e0b3c0f38633104e1ad43d24385870a18ca1b5c36b064210022cfc215176d13560e78c43031641341b091d6857f034c22042198ca214c437f81ab08760dbc26a4093840e086465180930b3e327c47386070d520afc8448633182236221ebc6c505e70bcc37142358dfa08d21c0c651059e0dfe35982c1057e175c1b7837f005d082e4308f590a322eba0d5c5c1035600ba0e6c52d039e31640e640a98a660dec101820b000d017e7f0805f070214fa02ccef708b60b1c16680a919ba04d402c422b8ca213c41ba8447045630c41eb471581a621a22a7c519133910a60ff853e8477169c88d416186f602ba0a8c37b0af6116c0b0815082ef414430f871502ee16a460a854f085105de30f817720a22c3c5788b111336191c2a791c482ef187c38a905102ee08ea38acdd3015e0d5c6ce88868477187c11d810e82ef1b844288811109212ac2a78b2311fe26843e68177219a327c1408b1b03fe32bc097873908b600ba2a7c7030b4e3674450835703f614cc02f423b8c8e08ec42f415d82ba149c2a785d11221153e32882cf24e60dbc2a745278992125c293459f8dfa14c4329820719461c54049853f11ce) (ReplayFast.packedGroup 6 0x73c0c58191122a28d442f418f80ce03dc0bf81cb031e08f453d8521130108f603380f702fe072c0c787010e0a187c35f86e31092077c118c2691005077e371884f0caa0a0a0c7c06701ee05fc0e5861f031e2a1c3b086c30d221b820c7c17f01ee019c0e5861f122a169c38086b90d7e1b8c8388849108e07ec83082cf056a11ac3b38a75031e121487741cb8a2a139c8f4893b09020d5c0e1888509a61fbc4648a830a3625ea0e1c93b122e07320bfc0670c3e05fc321874482ff03dc033817f14ba0ca41938981122a27b20bfc70301ee019c30f85a7022205ac15e86bf227641c2088c915146a1a0207bc11101ee1454033861f0dbe05442818209182e0e0413281fb03861e548e486e702fe1b8a0e1c1c30a3a296c4f582891495070e4f38a550512291a0d5c9e70a3a27aa0a4c97f0a362a3a088c0f70e0a019c30f81110292049c440846d01ee019c093850304ca06ac30f89e7148e07f414f82268293187c03380f702220524440818f0a3a24144f5418f920a279a0a4c61f00ce1b9c42480f7022205243b8890510fd052622d8793102e3bdc13282c7059e07ec93e8a5d13da0a2452641118222049c28188810d7e2182093c24909a6413a088c5150dce04444248059102e1dc43e8906d02430d5c23f41118dce212441488170e02140c44085a71142238c83640f780ce187c36f80f702a208240858111098e33dc39f86c1182a1924090411180ce187c07b82090216191473440f780ce187c088812701ee17e40a48e6881ef049c08880670c3e063c5b680f68357296c2618a54831f0444033861f0dce39a442986470f72297454c818f08d226020c7ca5d10a61ee466e81b70679049e08880670c3e0924269904f0dce39a442886470bf2204452e8a99150e016422b89808223019c30f86df0e06042c088818f01ee0c6c26381ab0986296c4678329064225fc5258cdd0f4a0a0464f90cd024e1b040ff865d0e7d06ae3818a55118a0ca41908979148e33743d28281193e43340938ea303fe19720c7c6e71092205c0c78a5b15320c8493e81c31495063e3738849102e063c0d5816b057a072c19483db1301072e15e83db14b906ae32a88df0c0e1a5c4308a5d15220c8464e8a4c831f295453d832124fa070c523410b82160472088c2490e060164088417f898e1b0467b873e82f3191460a417786f614cc61a87ad1fc202bc733416b911a23020a4c0f71e4607f4090c59d13d5047643e88c68223019c30f8111111a0ca464f897b12fe26040fd84a48223295c26981768217099434040f79ace29ea033c6c500ce187c07b86e310a61ee418740f78216054403385150e0a044448c8b090a32148458f89a3039e48bc0c58ab50286387c86491b280c7018c0c5406781ee2464033811d11521b1430f8148823b042c088852f0d8a019c30f86e310a61ee407b8919182e0e041018e990d8a187c371884923aa073c297818b02863ca442390610dbe27dc917889d1462316c51340679232019c07b811c80cf246407b8a071212044408586c50c3e073c298816503162c240a1816b070202540fd82030dc619341508e551092213c090894b165e1fac3c482bd245e056c0d58cf7047e2c7c05d8afb19ae0ebc033416592761c4a097c8990a3a14844ea411181ee246408888a9025e1b1430f86e310a61ee40b28e99146d05960b286c50c3e1b8c42987b91d31059630f88ff12dd05461258150825f042c07b8919022222a4362861f1212281c593815116121934173411d940e22a4326812e8223246408580f70d8a187c13288ad023a0524593851d02222c2208ec0f71232099445686c50c3e04740a4c6e310a6051e3dc91cc823b03dc48c8265115a1b1430f8a07021f193460a410b81ee246408e81471152042c4ec810f0a42146c5c491e91771043e71287ec821703dc48c8147023a043c45486c50c3e1b8c42987b91c4a042c74c896f0a42146c50e91e91461051e362810f0c3e1b8c42987b901ee24640a38e991475051e08786c50c3e1b8c42491d5023a073c298818b02863ca462180830f2603dc48c8a3502910476362810f0c3e1b8c42987b901ee246408e814713b228ec2c78bc2828f22a4362861f0dc6214c3dc884923aa051c0bf8165031e3ca419e81791d3225ba0c7c9930a3e2b820bfc61f0c9e165447f8a3682cb22a4085c6c50215051e45486c50c3e1b8c4248817028e40fc28a8e1b02ca226411c851d13a9059622c8893193d051e362861f0dc6214c3dc864f0b2a288c51b411d8d8a043c30f86e310a61ee442491d501ee246413288ab023a2b9451d8f2920a6477419d814304c606dc60a85150315047607b8919021e099445586c50c3e1b8c42987b91092475429b8147023a1c040b2817f0a3a2b847948e3f23b905fe362861f0dc6214c3dc88ee82cb187c51b82e71439047648c80f7021e051c13288ab0d8a042c3278fb5146e130c08e410b8c3e042a0a3c537182e0994362861f0dc621248ea8793102e1b7c1248f3f08b600c41638d19059a0b3c0fd8029023a1c040a385cb0d560d5c0e4848101063ae40a18f29029347ac4fb411d84ca22ac50d410f92322cac07b85a9140e043c0a488a913461b1408e8b090a4204ba0a4c9190d8a03dc503811d161214bc30f8a35039e2ad4621818b0286048428c8b1f0b822c5425c86e11e4a)) (q (ReplayFast.packedGroup 6 0x3e744a942f38c960bca200c6cd0cbe150461e42c99d0a0b22013cb090a3a2c9a009c013004e0e0c81843db8a5e40bc2a980be839b434c0e643b5808e0ed21ecc63d19b90b265808517160504d609a8cdc82db196c6668127059221aa051cc11014605b400f41df8c9e077a1ebc1fd0f2d0ee681085e51f09025e04b83828293052428f83b887770eec28b851b12d50eee515851f12d10ee628b897c876715044df43af99b2267c40a43878e6a02ba1c2c5a51c59005e00b842887031a94274410188b604021bec32115a906f643281bc86df14dc3ad4317a3760c5a03ac19d00e905560ca815486d300ac29f43618b7a119a1afc0c9193104fe0a0813f0346048a1adc31d00cd0d46292850c868340247a9431b8ca20c6c2ea433f86522b6217ec2a505f90cde193890c8637303431942b98c9a0bd207fcdd9057203fa187c32121e50bf61508a088443081c1a88633066d077e0fe81de82c308842e691a0800f058400342f9978a276c0dd8b2c85eb0a843d442f38c26013216ec2dd134a0c9455b42eb8c8a22da173cb75171e0e245a0426384c62f3a16ec3290642265216ac5a50bd10b2621b80f6858f0b1c290851b142d0b1e4b3851912d10866558851d155508061008a090402086215cc25306310ad6295908885532ccc1908aec852f02641b48c2e85132ccc19489e084d324ac23d423f849a08fa131cae7048a28f2126c323064e2ada11fc9f90642282211ec23d0a3a331211ec65b189108c62ef85dd1efd08ae19f83b91be2375a10cc32912e1047608e8b7f0a3626f2087c54f021d085e276847b0e221bda100c32b064e26920efc6bb1a7d073e16882050b8d02ae386870b0156104a0aed04102ba37d20e5cca3040e1acc8c8417f80a205fa05dc3bb017600ba084c0ef0211071e015838280bf0bd402f41c386ba322a0c7c18f1af106460c885df0bc2401a0c8cf710bba3df20c7cf7107463dd20c5c279063d05fe1c3838282f30c943b641778b3214942ab4003806a00cc001416b819607120b2c6b10d4e164a0aec3a3208d04ee5d385491775049e32d85f0823f196c201411d8a4214644e84113841238da088c35d103a306a026c6bd0f92206c1ae85c30d3632da003c57b04960dec29986511fc234a402680070402026c05980dd17fa4312087c9990a362c0207bc817105241b47738b6e812b0be45bc851b1371024e4e9851b1761019e0338093012a03dc0878151101d043e049806701ee02544c2861f0d72212c42991c90f72043c39989ee821f29846508a4f02170a948ec40f781ee019c0498095130a042c407851b23d22a52085c09300ce1afc5308095130a0ca430f8643182903de0338093153a298404a89850a3e06ec07b8a7f098606ec194861f241903de54e861f0492049c54586c319910256033809311ae1b7c07b81cf0a62042c0b2810f10ea085c0c580950b8213541b0815c821f019c04980f70d7e298430f891513de0c9c087410b8126019c07b81cf14c2187c550810b0386245453f823d042e27bc545808309721b9c424879323d5042e03380f70c3e245408885f90e8903de03380930c3e2a7407b8a8b21a629fc35684c3022627bc085864d1cd1044e104806701262a7407b8a8b21a629fc26186ad1542044c4f7810b03fa441a089c4c30c3e195437388df1092213c34d873b0ef903de0498067153a298430f86c3097a1b84424884f102e1cec07b87010d5a145c79f8a9514e202bc21f835706f61a2c82a8aa1052e27bc126811281ef019c0498a9d097a187c36186e123921ae408e80f713de193408587c481ef194404c817701ed04760338093153a12f430f86c30dc22124550811d13de09940e38a4e823b195404c805901ef113c53f409380ce187c07b817f031e024c26d811d0e02145408f88910dfa154460f845f09520f7c09d85af0db2444209dc6bf19de20a48f68758823f05ac08e851501ee024c26d817f0dbe073c04a82170316464c02383811f2204ec2b882c9023e44342308385099105ae08e806701ee024c0c7861f02d6136c22388910aa216640db86390e0a1fca0b5c0f70d7e111c30f90e90a721b8c42390611cc10476033817f0c3e047407b809309b605fc36f81cf012a085c8c983810b8205ac2b888270056118426486ff057a0e120b5c09301ee1b7c0bf8401039e085c2e085310316019c32284db031e187c67b83751116111c35f83df182a1b8c1188849095620a4465823f0ebd024e049817f01ee063c033816b0c3e0824115863903be279c0bc81ca812705ac28a817f01ee019c30f86df039e13540c8818b232612cc27880930432146404a815d13d20a8434f42198c3e05ac28a817f01ee135425981cf09e206440c586df2326024c0c7806714aa072c4f3417994ea12fc532416b843205fc033861f023b05ac08e86450e8905ae65086bf02d605e210cc18f02fe03dc033861f0dbe073c29884d5031606448c984b309e2050c04986451cd21b9c340884905aa327c0af815b0956080c24b865104320dbc1ef823110ee315c11fc32713d108c67cf8a5483bf14843c5890083970a8c34f418f82a205fe07b806702fe14540e5818f09b6077c53d84fb0a42154460f898116ee073c1fa819083bf187c03380f702fe072c0c7823d03be1afc3808705109608c442441df8d7e077a11ec4db0a2a) (q (ReplayFast.packedGroup 6 0x99402a820b06620aac15186ad048a427c7d2420ba3ee08aa0d5c32f1afa17b20acc6cf0cbe395a08fc24501d7196c3808705061102d6097801f04b60994564851d15c10156523851d1495014e15081fd0c2a089a00fc01f00aa47dc033812f0caa08d402940a3a3ee019a00fc01f00ab3f448fb81ab0e0a47343d790611d8e056200fc0a304121c1408f801f0aee1b2c02a851d054a13145c440558d96082438282a5098a2f0a00fc11f025e145445d820b037a1bf405a87010e0a185412882a500aa47343d887b30f6a205c3ce873b03ce1a1c34585a30d2a1a7411e843705b21b4c00f820f07d603ac2fa42518caa145438086cb02da009a08fc12f0a2a22ec10582091102047c115ca550a3a296a08fc12f0a2a22ec10582a50c2a047c356420b81323f2c37e86d70b160aec17f81ff0c1a073c1f58c34823f04bc38085a7023e079e2e285c303f610a2075c6ef039d028e27b82c9025e082410580990caa14543828823014647e414184370f6a22fc19d81fb01d5028e1048615041501560518055226a0de20e8c6af21a9056651b851d143904be4c691f70a061b2c38282a51cae196c09740af8da61bca054c0af03ce2bac65080a8815f2f343258b3102b2277c0578b8f0a421af439740af83a22f3435d80ae83a323dc05440af8a6602a432a8bcd0c9602bc55286cb22e605b45e840af979a02bc32581d1015219dc0f38aeb05861954598815913be0ca4196831f19f608ac49d83db174202446a68e568457079c57582c3063e050c0ac89df177e146c336893b175502be057864717a102be598815913be0cfc5e440a982b2277c0548521171e146c5df80af06f6115a110c52d231102a651f854f179a2cc414f815913be0ca4155864d015207ec2bd8b8f03171af483d40a98a9e2f34598829f12ba01c435e8c6301522e3a0acc1e715d60564178415b85020af40ad8fdb03160da20acc1e715d60af40ac8ca31662056451f864d0442090418d81fb066d08860f38aeb02b20af4598895d063e056c74c85270f6a17fc39d8677090107461208bcd166245cc5e88677054a188c20a415983ce2bac8b9862f02b228d40f38aeb057a14c44ae828101323f6c0e88287063207fc18e41d19662079c57582a5062a0744158845082b3079c5758bcd1662257447e8c610b222efc120822b02b605641108b8f0a32094451f82810639094632582a50d760c9c1eb42218a6225741e284cf17561524110422b84a228d2110c1e715d62f341ee870f0dfe138c21d858116ce10e4316822b026e405a0f3c1e703f6088451f81fd179a0c6e8c6831a8443079c0fd822107b2277a110cb31064247341108bcd0ae228fc32a87b522e60a0c5e842218ae2088451f457183ce07ec5988321065e07f43d88bcd0af62e3c714864917a108865988321239a1ec41108b8f1c5219145e841e78ae22cc419091cd0f62205c0f38bcd22e649f45e841e78396079c3194571947e2cc414f832f0f621e4c4a28bd08aaf326c8de45518c8a1b2c29e8cec8a9f15145e841d78d96075a292c6c90cb6391a28bc64519d913ee065886889d33fcc7f584871fe1136e2f7813105a1136615e858c88eb4674472438388ea0e0a263c6c109b235221a9c4f90ab10c2618487ab10e239041a944a989c212a210bc4c3042d12e638f905c89031934776431d889a23c217ac6d30c610ae6369848083a742148df4147840e0d6a004caf1001234145a4400995e200240e98a668013002455d8321063a195c683814710e1002615c82f518c20c0c852800910010ae618e81d31a4e19ca0e9c2f505722d1c325831d0cae18541528687106a20cc40b90610e321a540e985c485eb131c15cc31d0cae0ae425c8a0b1dc223ec5a642b989720bd415c8b4d15e2282c15086d314ce0c7432b8303064e193437a871f168a1b2c8bb92370ade1a2215cc4b914160c7432b912d0c3e0ae217ac4b91416193418e86570bfe18945a6912d05e912e610391970c4a0d6c5a641d79236075a18ecaf1063a299c25c8a0b16960ce676392331d310c765788b4b06720c743128b470cb6074c7cc431d969a0c749038a0a86732d2c26d8b4d0c3e212c424881709d22d1c19c927c89d31b6c57885af232e0d6c2fa8a0b03f6083c6f444db95e20bfc152865b1f86406c1558615232e2d1a25cca671696019c5a684db232e2d1c30a8af1054a196c25c8fe717360ac226dcb4b15e217fc3128b470c960a9432d90ff1d8d0c7603386df063a081c263cb4d168e1864425884f0e76131c32d8b4a898f192c30f8687054a2bc2261c6b521a9000e001806a897f15043ed44bd80ba01e420f91708973185432d902c87370e6c1d6446b865611aa255c4e303e112a636a86f8894b13b47c686a70df1127e20b88448927452c899848f084a124c0f14039807201ac8ef80cb1e3d125e15288f2866f0a7c19b44958e3e41aa0e3c015038d12167b884251ef1120631286f4876714f41d9447f8d8e16da23dc53106f64622239c4470ca20dd471c9094845708ac24f446d906a020c3c9827288d31934305865f08d111ae32684699d1e3bb2233c65f0cd5118629e8b5088af45cc31782fd0556114633786771fcd113e5c8851d1795076e2f981db11a110a602a835718261eb2209ccb70d36207a199c64b06650ebe3338703075d0f161e285868807) (ReplayFast.packedGroup 6 0x39ec1fa819d877e38ca0c9c00b0c4d05d61f78f6e82d706dc259813c82cf23747728866825f121c24780e91eed04665ef806a822b477c619849e82031aa425c40fd87de3dd207dd0fd1af103661fc80d881cb23940618bd681bb3dc40658c41046a064206dd13322960e2c006811481b321047b9403381a600cc60140018332034c3f187e5000246743c088e522ce05ac71982991e7a46147b040d79efa02d62518f6c812335e48ce88e51c66059c159840a81170ffc7194089874e0954472408784b60d7a039c1291d85002e00582511c65002e73d80dd1eea01cc7bc800b1e3215bc20d81dd018200ec0be825f010d002e0398f79001602cc05884df01ca38cc7b08e7b01161dd4044825b04c202447ad8efb033a07d412b817b01e2218a044c08b0e9e02c405984df1c66037c6bc803301820222045c0b10166137c71980df05b235e2039c00b0116036478c80e701ba3dd406080db1af2038406b8f611c6601cc7b8805d083203ec05a8e7b031200ec04880850e961f547b6828f08f23df205ac0d91e32036c6bc80d71c6603ec045800b01623db447080fd1d863bec42b80b481f7002c058817102ea30a477d40e7832e3db44708ec281b7002c03280d91e323dc416480db1ec2015c0738ec3032e03747ba8419018203ec8ce8bf31eb607dc7b640fb83ba030413d40e78016022c05880fb0576048a06cc0ad016614147b080b109be38cc06f822a8123002c35986a90d6a096c1308090811703747ba848301163dbc06c8d7923be1d0489980691ee103667b8808b1ede03747ba848300d21f1c8c7810081230c5c7ad408b81ba3dd404584191ee1022e241800b01ba3dd47b6808b1eee12847b88ec301ce35e412790a701b1022e7b6808b0966002c35486b5095a037c78c80d71c66012c241800b03ba03747ba80ad05d23dc473d817d0076313c7b9834d058a4412045cf6d001635e4048808b1d85024606e8f7501223c642b981dd0182064c0488f190906002c08c819b05a6424477d40918906002c0ee80b30162137c71988e50e82452c0488ec301b3066c77d831323c10246005808b85d22e6a005c0dd1eea07ac719800b1ede022c20b81e8811707ac719808b1eee04bc6bc80d91e3203747ba857303ba03040488bdf0ec9024609782591af1002e0f58e330122002a0f5c0ad0166002c0f58f190a0a3d84097822b9af2077411e828483d70b0c097cf7101ba3dd406f8f1901ae38cc0458f7707da08ac3f0410181ae04bc719408b81ce09447198f710016077405980b1015a31cc6bc82c91e32160c2828f61011636540f58f6f02023dcc421855f090613e45f641eb83f602b40598f190a0a3d8406e8f75011617fc01981dd068e0b7c3a791690f8201a40f583630cfe1b3416a8cd50eb90b7e05680b30a0a3d84150875482030d341e4858300a217446b8838310860b7c250849b02010b2671982c39af20b6414dc74f016909460ee80c101ae35e4128827b80d6096601a8e7a84a31d04899800b01ae02447b780db1ec235e406e8f751ee219fc7be8be30bb6311c0f4c3f91ee5024606d8f6101ae35e406e8f751ee210640608c410bb619fc01ecbe31ef9002e005803d1ee1022e06e8f750d063dea01ecf79016202cc06e8f750ade3c6426f8e3301ca3d8411e80b1016603747ba856f1e32137c71980df1af200cc02b80e51ec215ac7bb841b03ba03043aa874f22d2243c6ca829b05f6150c03483911ede176c2e883c90c61002e7bc8f71012238cc0058f1901be35e40728f6101ba3dd420d81dd018211043f08d95231e1d5412d826104a1002e039805d01ba3dd420d81dd018200f40058782807b03747ba841b058635e40708f6105163db47ad827b0fc2463c060803d1e7a07a4858825904b60c54164808a85b3077423a40919ef203747ba841b03ba030422080d91e32035c6bc80dd1eea0774060800101b63d841458f5b01ae02448588d94858703747ba841b03ba03045ef82c2859305d477d42c383ba2392097c0df025d09ee0ee80dd1eea0304220400180ae1f8c3ef919d00160004035423d84b609ac13082511e79077606e8f7503ba3ddc1cf8f70846705f4603906483bb0374073818e83b747bc0cb80e9825a3b0a073c0d71c66037c78c812d1cf60d6476140dd818231cc07480dd01ce038c7b08e331e3235e4039803300ae076c7be81dd046601ac79e823d050e243c6d98f7123b602d413d918f1eb60fbc1458f73083e47ba11ec23d1eee0a1e1d38f7083bb1d0c8c78741029e038c6bc80e71e32037471980e91ec239ec0be81dd107e180479e825b1eb6451c0f48f6d060a3ec43968efa84a342c47ad423d8332065c7bc8f6d1d8612841f8423587e23db2113c3151eb5076e0ed80e301ce05020edcf71084e03a47b0828f01c635e402b80dd1c6601cc0738f190182076c11391ef0457463c05a422781ce3c640cc8f790afe108a0edc0e71e32076c0cc81971ef208662508ec283b73dc421380e91ec20a3c0718d7900ae03747198073018247bc8c780dd1c66039c097cf19016b0efc73d40558d76192c3eb40278b4e02648fc843703b5007e097801f04b6099402a802704320ce405a402780aa04bc00f825b04ca0b4c0338331004e0a8c49e8245089e082e155811f86063eda013c055056e007c08f802680ab47dc097801f04b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc40008f73083e0d2c73d80691af200d4065806b0e8244cc1c686cd00ba12cc03c800b18e231cc0d88073032a039c77d8f6d01f2413425182ef1efa0d3c2f1802f03aa1c8c07980f510b21152039c07b00023dcc20f834b22660e3402e807900161f5405f843500df19847be40698072006c00583c6801b39ec0be800c807b031406588871c6500e60058039085a006c039844a807300047b98f71083e0d2c0198f6f00e601a43a1806f071a01740db80791eea00e40698d7903b6176c330803c80e73dbc0008f731ee2107c73d85650afe3dd40698115088235e43f087e5231e1e041df8e330a4605c4096848d1d8501be01980011ee63dc41a5841f0f8e45a43f180690aca15fc15f8f7480d3317c0008f7306a60f82019cf7100023dcc0348e7a80373dc40008f731cf60e5400d84f1006601a624184a1217601cc761401b872a00047b98f710696107c73d800b07860f2c1e48f751af23dec069803500d6006c3a09133071a02d40c8403380023dcc7b8841f1ede00cc1e883cf1af203747bd40339ede00047b98f7500660f546bc91df0e821eec1a9835480673dec00d8f75001619ec06b400387821562000c0011c66000c78c8e7b02fa00340198f6f008601bc0aa80db1af100060008f70806f04b46bc40018002029c040800b01f900061fa8f7500663dbc1cb841900063c640698f7900d206642b781c1088205c43f1800122d200dc6bc40a787ea3dd40198f6f072e10640018f1901a639ec21883e91ef201a40cc856f038211040b881730fbe3bec24981691d8501ce854906480d33dc40198f6f0efe46748ef8d7922d23de401bc12f00d1000e0018e3307ea3dd47b8806f00e601bc05380331ede00dc6bc91df0e82452c00581e303d1029e73d80ef00e500de099806e800701bc0998037010635e40618d79090600cc7b7806f1cf63dc48ed80030e8244cc8a58bf1014e121478d821881b7476c0724037806601bc09991db00de00cc73d80371df605ec0998d791ede010c07240378bf601bc0948ec3006e3de473d80ef00663dbc7ba8f71072e1064064c1e3091e1dbc3e78bf0806701bc73d83f91c6600cc7b883ef1eea0034064817d02f63c6477d81331af2063c001874102523b0c24980371ef101be73d806f1c663ddc1fa83f91eea3dbc06d8d7923be1d0c3df909d1ee1036e0378e3307f23dbc1fa8f751eee39ec7b8909d0f7a1f0489987e3217a0fb40828ec2810f1f043f183ec80df01bc78c80871ef239ec0be800d1eee05ac0d8819280df3ddc73d80db1af2030c0378efb02f60ef40ba800c80df036c6bc8f771ee20e9c47287470fee1d0c3df874122660f7c0378f791cf6142407483ef068a3dbc241846f068e48741c784cb06ca109c30184c681d30f7c06d806f1ef214246bc8f771ee20e9c21880c31eea00340b890ab214603a476140db9eee3dc40848f6f07de3dd41cf80da82133dc47bb81251d860e647b883471cf611bc01d848b023248740538108823311bc01d8c6e820f431c85488dc81b73dc47bb8e7b1eea0034064817102f63bec0928ec301d2041c7bc856b01b5041e2848431214503a62b280db1ef214240a9802b0f0d036e20c84930f05021e73d803b1eee03140cc817d0ada2faa037cd79018601ba042c1b31ed901be7bb8f731cf635e401a806f1eea0edc2b5841b023101be7bb8d7900de39ec01a800b07ea0fbc7198f6f076203940b8817d02f63c644b08efa80df10dc7bb8e7b1af200d42b2844707ea0fbc8be8e331ede0ec4237806b01ca0a143a1874702fa060c32687bf0fee2bbc1b384cd0546184413340519cf600d42158f731ee20e9c243804b84aa01aa01fc00d01b603ea006c00d031e003406d8d78801b00fc00680511cf603a40778ec301e23bec0d48f750076002c3d08f7b00de04941ca83cb1e323ddc2b9867b0d063df47b082251ee6021c156400d80163cf4006825b04d60ab47b0400d9eea032473d803b010a1d3c8b481f51ef600fc083804b01d203c477d807d01de3b0c006800b00de04941ca83cb1e323ddc7b88573115e10641c6819903223db42518f7883eb041c01f800b1841041e0838d79031e1fc2083c25b00160ab46ca4105824a3c62074cf7501d239ea07ec3431ed903a6064803b17b900fe7ba8e7b00763dbc41e885b1af21d3c3b1803f075603a201fcf751ede216c3a78763107a35e473d803b007e03a67bb81051cf603bc074403f90b61d3c3b180c908de219c006803e81b739ec01d80e4806703f401980db1af100ce083803303ea3c62019ce7b02fa00ca0fac4831ee2041c0648e7b007601ac20c874122660e2c0068073049e429c005849d03c63c640f4c22f1ef1036e1fc8e33020e3dc420c84831cf6036c7bb81e9024a3c641df91cf07d907a600584af045e04f206dce7b026604b478c8ec3077e065c06d874a820f10dc2418f711cf60e7c0c78f7707f204cc7198f19025a0efc761874f22b24192010ce7b02fa00ec21b8ec301de065c0ee829b0ec6041c1df80210e9612d43dd8c8911f23dc20eece7b035b03bc0be803b11aa41920aac3df07de0fd40ee8f6f1c661d3c3a891590f0205540d68efa82ab39ec259843701e222540aa8501033603a20d6ce7b03d206b428482e3090612840f5d0651d8507a67b88e7b00163de40cc812f1e363b0c0d4862683bb) (ReplayFast.packedGroup 6 0x2e0008f731ee23b0c01990bb072a0d2c20f800d1cf603bc02e80790016045c0f1819b05a63de477d8f6d036a3cf4020802107c61f6439581d918aa3d6a010c00b00fa128c0008020806739ec07780011ee60d2c20f800b0f8e1f2c62f90a707c6045c0f1819b05a63de477d8f6d00fa128c010cc5523a500367618f7100023dcc73d8d79006a0084019800d217500ce0108e7b1af200d476180ef00023dcc7b8834b083e01740028f1900f20e540c783a707523ddc7bd81571efa00cc7bc819f03c62f4c3b4876f03aa317c3e783e30726474c334814b019a030c7b08e3304ee094a019c0050f1a3c62010cd791d863dc40028f190906123c2458f791eee069c2c180211f9e063a010c0051e32160c0d38e7b006a00047b98f710696107c0108f75019e01ac3a091330f7644e447c83e30cb213e477f8f7c804300140d78f18801b1f2c3e790a70e9215e478d4005804200347198033000a015c4434005800a00847ba80d300023dcc210819900f239ec01c8c0522e23dc401f818f1d8601149164039807a3b0c01c803f80423dd47b88043031e0e7c01f404380023dcc1a5919d22d200847ba80d31cf601840228f031af100e6010800d1c6600e47b7804f00f600147ba856f01a6066429c80011cf6002c3bf81c1038a05c40b9829d0136101477d8f6104ee09f407c816906c207e4285403d801600f41588f60807b39ec077800500423dd42b780d303320a740e2877f1ee245640f14039806600840068e33000a3dd42b780011ee6045444340339ee20e54010800d1c6600147ba856f01a600047b9834b007a3dbc01c8f77090e01848b48032807b00047b9834b000a00847ba856f01a6108408a84411af21f8c022916900c100e61ca8021001a38cc0028f750ade034c1e583c9012200ce3f180d8804300140cc80011ee639ec0108f6f008600cc01c803d072a0f446bc8f71019601ac8ce84bc807b00e40198021000a06640008f731cf63dc401e84bd00ca45640284065806639ec0108f6f008600140cc80011ee600f425e9169233a01ac85d80451af101468ed812d025e07aa01cc0011ee600847b780051cf63ddc23780391df6019427c806f1e1601440b488cd139201cc1cc8f7080e700147bb856d00122ce436e873700ce2d02037c0011ee600847b780051cf611bc1a48395081a3dc2032cf7700023dcc00280211ede10841a4805107a6201462f83e080a3121c7b8403981e205cc27f88670922236a019c033007235e47b88045825e001201cc0211ede00147b8809f00023dcc2108c410bb619c40374033813e39ec0108f6f008600047b980331af23dc48ed804a806f06dc0a0403380023dcc0108f6f0692001473d8033072a0f447b88c651eed00ce0198ec300423dbc0028539000239ec01b80f11df606a403488cd186e3dc47258009073200fa01bc0331d8600dc7b087851e7a029404f80211ede00140cc80011ee639ec00580391eb60a4c0ec8f6d1efa01145f786410f0201f403d8565104a070201cc0331d8600dc7b080211ede001473d8f710072059c01fc12d1eed00e673d817102fa47cc719403780160a2c1478f6d1eb63df403f8bee806700847b78e7b000a41940198d7903ba38cc0238e7b01de00047b98421072a03247b84033a14e1d1c04f8e7b00423dbc021806523b601aa010c1b7004243f409c402180420e5401980011ee60014210819900f243f46bc8057019600dc77d807d035200e47bd80511eee00fc7b884f9069605a4466806909f612f42b2853b22d20e4c2ed86330dda20ea034c07d001602fc2178f7d0526089c7b64051819600140058051017d00fe7b890fd006e3bec0db803f00023dcc87e8d790196015c002842103321d3201fc0f9035201f400580bf085e3df414782931ec23db47ad831522ae23b45fa403987523dc201bcd79019639ec02b803300023dcc0028421033201e427f88db0eee053c1f2877b037e0a646098f60804300cc01c8f77007e3bec03e8021035200dc0008f73000a10840cc8e7b0016015c01a80cb00d61d043a391330f76046c3c081c1017e10bc7be8f71069642ec89c853b0cd20f9a010c03f00023dcc010808a807f00e47bb800500023dcc73d80f109fe254446d8d790eea45640968ec303c63dc201cc033000a066473d856d01f600d43b291a3111d00ce73d817d011500160008f73000a107c7b8401ba13a3dba002cf6d003606dc0a08e7b00363ddc01c8f6f08de3de400580051efa0fcc2518e3300fa24e40788efa800b39ec01c8f6f00863de40d9800b006610b42758f5b036e0a4c002849900fa01ec77d81890ac638cc439816e800b00047b98f5b0c763dbc7b0803f0ee63cf483e8791060e001201fcf610cfa3dea01cc03301f6006c7bb82871cf600cc1ff8e3302fa00fa019c01b1eee00047b98e7b1eea003406985731c6600cc6bc8035022a0edc3b28f6f0e921f9c06c403380363ddc7ba8e7b1ee200cc7b78087213900ce7ba800b1ef20034719807b09463df433d8f7b079a003401c401b9ef2006c0198069001a00e40c740699ef2006c005842d1a2100e60238e3280673de473d803900d235e401a80cb00d61d0c8c7803307fe0672019ce7b1ef201a46bc8035019601ac3a08f71001a38cc0198ec3032e021403940339ef200e40068e33009e01ec00d80330012)) (q (ReplayFast.packedGroup 6 0x270c1938c97022e17fc2528020822f2c4c14f8c970c9a2e741938fc10c56002421f8cbb02a2007a08ac6211cd904465898b9d037647743d8807b16e21af42ec8ba88213028c05440a784620ee2027d1f7009e2c1c0538b0b013a2952053c6df0221013e0888115160a029c00d8b0914aa1b2c0848aef087e184c2d3804f0cb6154446885390a822c041ef88e715fd029e08a8b0516122954365810915de184c32d852f022e27f40538506822f192c32a816c822b04245778113003610fc3108a550d96022458441138e3e0c0c15c4109821204460338b0a821313d40848b0700df18a4037410981722952055cae901550036190800c820f0824155408186f60202082c0b1059a433415a90ec8203081416840c99a4e3062050d0a501923182040c71f09ca0284668401599b602043b984f30e6e1c7c2b484db036a05dc00a407b999601ea07fcbb70e2e2eba07ec2a1054a280207dc303097103e61818fbf18264032070c3030169027610a83030065015e80280f501c6403c06f80e1008e015c8098f330ae63f047288e9501f2339441f87510f020a9404e405781ea038c80780df1e66038406080471ca204b476e8e9500ae405c07c8c4b05a643647fa40f99f82394412d826b23863d5c866914680af065c2b7805681eb06d416840f38d96249a02fc24b06ee11f402f40f18cb6278206cc32b01b103ae3058ee281d319143ee40818e3e13cc04040e782024352072c6bb17d102de38f80b681bb342c18740db805e0b148db40d98b4a18140ef40d782260baa069c4630d6d033e25a9010800f11ec00340cd992e41ea065c2a11df103268669148818f081c16540c58c4a466a014c0290391030e18186ea817f196c5e340b599b60bd425c40af8d762172053c837090101ce0398e92814b081c2c540a18d4e32ca048c6bb0121023e8fb808e813f19441bf400b8d96002a011c02302b50236193808c804b47dc0e64017804a005a04dc6b501fd0246323823a811f14c426a408d8c9a31a2044c645024d005638f873719b613cc82f85a10b3605045ea813d002a06c40914081860615a2018cfdd0a223762008caf723ee00445b190d723ee2afc1908a6d00621b2c15b87b7011205c4040808d003e185c3e28707237a21548d2918b0f3a1eac153829d0cc60b6c42691b2811b2d643d18009054a12fa040cabf00621edc040808d0da634145af408994da1edc4d78d0516be1b4c0448b590102023638f82d681130c8437d833f037611841068616801b0a9400640878662047a040c3210bfe2d8432d807f854a0a5203cc68d1cad01ce2d2864b0cbe21ac436886f102e206439d85550bce0e5c342404d8d9e197c201403d848a2ac48fb807323ee01fc04089f50c9a0a7c1b5804d00f200f2040c03d028e081c571862b088901e61c0818b003501368fb803d003e0e0403f403d807a2b8c55e861d0102007c03c835b040e27d41b58752807b013456f8089010e2ac41b5803d15c1013604489f50542021c03c8625009a0aac1808fc0811718948cb4089841201e2043c6211579021618182d0807b020400d86bd003e0a9432c803c8103054403cd1f700e701fc56e8ee100e62b8432d808115ba185455882a5010a2b842d386471f321a1c0fd8835102e20a403c85c306520d5c2c4898e810b0dac040807915b90206312919713ea2ac4525833915c101fe0338ae280f3292c55882a500f2061c57140798da601e403dc303042d01e655882a50c961aec01040738c2a292c56f82150b4a11fa026cab1149601bc25984ed09ea138400d801f157a2b3c0398add0c96184c026811106d60ca40fd898f026a0b42039c06f09da006c2708acf09ea2af400f830305721c3c6748357216a1fa48308ec715c101be181909680d7184c325865f070a201c3424069854a46f2032c62b048d018631280ae80bb199c7a088211a0d015e247823280a308b46d440278cb614dc32a8026809f10fc30985168097479c8504045848a03ac8bc40438892023a01dc9c7071226d200dc03b003500fe325903f006b1ec48e6403382c2000200dca790066006c50c803f1702194c10391190069010615e8303059500fe00f8b03054a192c35d91bd158e43341818032807b19148d7403b9dc200ca01cc64b07620edc7a540359706182c7dc826e8067028c5c3401b9606193414f801b170e1ae41938021803e41ea00dc01f06060a8c12d82ab192e01c2006c65b0d92395a005c327053e395a002c20705550006006800b1ee2001478c80011ee639ec00d8f75024a35e40c78035019e012a00dc00d000a3c6400580011ee63dc41a58e7b024a35e409480351eee02241d38e3301420ffc3df801a801b001478c800b025200342418021002a439c09f40218906001478c800b0346439c09180230af900360028f19024a002e7b880051e323b0c006800b091604cc7bb400b801a39ec76180ef00023dcc7b8834b083e01740028f1900f200cc85d800b0ed2317c8c788f907c613e40108f7909fe3bec01c8171030a38cc01d808d0e4e096c0ea824304a63d6a01cc0051e3206840cf8e7b01de00047b9841f00f244a40998f77020e0e7c1d28f6f1eea3dec61183ff00d23d840638e3280433dc40008f730696107c76180330726176c5f18f7100023dcc1a5841f1d8600cc1c9800b0ed2317c1f186671ef9) (q (ReplayFast.packedGroup 6 0x2eec32885d30bfe175c0fd8bc10cb600541048a330c9a09942218e23164206e4151846d12a5010601f8bbb0ca2174c2ff85d703f62f0432d8015041228cc3268537008209940218e2316420a8c4a9883510661e4c830827304da3b1c0418241152e10441968c2c80832f0432d803f177608245198adb23ee075c54b403f8c2a005401f8a3300822b6c0298bc08083005451a8015007f009c5e04015807e01ec0208055010201c401f801500be1c5c026805d003e012c5008545163d012e00f80c7009628aa02ec05d1521017e0388055009a010402f8a2d16362edc548829f02b1017e033808100aa017c58e810f01b2280202fc06700e2020402a805f13d22a4c44880d880bf019c040805500be1484163872916f5017e02a80c700be28ba033c07b007d017e02a801500820b8432f8a0100ce017a040c99d010247dc4be408180aa25a414f804d1396193c35d803f002a01043fe872920f614e44e68717022e134400f4055807e0c0c01f80150dd601c401f805514b2027458e4055807e0c0c02a405f8c9602bc41a8eac80ab017c01f80150082022c363865f010207ec16586b50d5e1e7c24a801f0e32418402a408b80be192c03886bb007e005402089cd15260a946a0907b067e14e42cb8092810343ac02f40719dc200fa02fc03f002a01344e5805f05fe2c6c3758d05176d017e548805d013a2eda02ec5db0c5203fc58d8a2310621bec3d78b930a72418426e8d570ef100fe0518b21014601345dd89d1008200fc5da8ddd009706ec050403f814601345dd8015008213c401f81f10239005600480a3002a01345dd861b164247dc54b89d100962dfc02f8ddd00ba088451983571d3235f48dc405f80962dfc0638a3300bb250422d88890492005c0768b99097620c45da404b8d7614845ca401580120134020807b0606005402e84b70982012c5c98737175d012e004861b00120d7418180b5003e192c025405d860601ec8fb8009009a01045bc804f0c361aec02e86d30972007c00d864b087e2f8200ac30300f647dc004804d002a2de402789b700ba1aec36984b90666006a02eca77013a2dea00ac0150012010402e899d239a186c3d8881710f6273a02ec5210012005402082f2802b0c0c03d804d0082272c58d809500ba06dc0dd8baf09e600540a0405d963647dc54886bd052243ec3d887af23aa418468390d715ae022c77a404d8412028c020804d00ba28cc02f811d16fe1af42348cf70151017602680410c560e040328cf708e6396c00f855900ba1af45bd8b6b0c16338202ec05d004211a4510405d8fba21ac02e8bb109ae2ef202ec40108d228aa026c0a300e20134087807b164101360518071009a054408e404d81fa010403891f70012188402e804d01022244163833902b22ef2026c3bb003e0524026821b043e350202ec62502260172038c009014601040388a011642188407e864d00f6013c35e846919762c7421f8113163101c6051809b00e205445bf40718ca20aac0048071142e34141bd8ce9145d01c614f862100e234146548c970c4a1bc44858b7a81371af404d89691cb61cba04dc6bd00e1022e31b8bb880cf0eec25582c680bb183c00f40418146029402e804113962674381806705fe25f408889ce80cf43340334041a3ee01741948b1b00ce296458f86cb0cb6185408d881324fa07ec020405d80ba019e11b8aaf064a267202ec05d139e0ca458f405d80ce026c02e808b014b27441948b2080bb026c03380c506522c840528b1d00ba2962062c09b00ce27344e880a512fa0176305805c816f0a84075409b81360cac1948a00813725a4193899c80cf0af437f86bf06b6051c30f820301361b8c42390611cbe02dc7538066816f28bc19589cc813f182430e80a8810f196c5c840378cb62bb2015cffd0311004615e831f02861b92004c11f010e04bc008871f09e60c0c37b86a30da6002405b8b52801304bc08f80110e3e0c0c27986f70da62be48fb8a6f005626c419484b1001200542a480371b6900ae0088087023e074465a4011a3ee00ac52986cb013e047c06283310196022c0088afb010e185439840cb823e032c10540c5a1ae047a050ccc30f720392015c11f06060a94062802b17fe3eda015c11f06060aac8d58c1323fa04040e78335005a00ac05088f107ed0316094809f023e01ec181801f054a033483d80c50c2d04a62b3809f0fa6022c08f409f8252007c0978af9013e004435d811f0c9640e419090d71581031e35d864f224d027e08f807b025e2be4489801f167a1af40388a11040e047c04f80c6825f04bc8fb8d0514a504be16985db013a047a043c11f21ae1954043412980f6047a043c2ab019647dc043811fa3ee019c08f41278cb6046a08fcafd023e0c9c1908a15158a0af41678b6903f6081c32d8f990021047e8fb8a7315fa0a946ad8b68823721b438c411986ba130420940a786ae42d202bc13700ad004e2978013088e321a007c0a7001d045e1d989c08043045c5d180211266081c0a3809f0152031e18180c6822f2c4c32591f715122ea4088cec70cb6023e437873b1d5900865128021174618540fe81110f62205c93e8ba880432c4c512832700420a8c3268109055613cc589830300f6023c64b8b711386148483d402180420422088ce991625008651282ab06061934589829f0222) (ReplayFast.packedGroup 6 0x2c2a055c0a313ad02a60518970814f028c4f040a581462cca050c0a3172102760518aa68137028c5e540978146258a04ac0a312bd024e0518bac811f028c531408d81462a02045c0a3143d02260518a388107028c50440818146290203bc0a3153d01c60518aec80df028c4fc406b81462942033c0a31595019605189f080c7028c4d240618146265202fc0a31451017605189c680ab028c4c34053814626f2026c0a30cb62902025c4590029010e05986ff0155010632a840f012e102201ac45d002900ce1d08014805f00bc1818cd30c6a369a017c009008e04dc0958131005e06d40f78303014630ac22b86350bed00be7188e711e9e3af478a81ad01de12dc49c402d9f2e2eb2015cb2d006600bc5d3802b005a276c298803500860a940118281008200544ab8bcf05d6149432d886f0cda1cec0a1868701b60a5c23b402f805600b44ed8531006a010c0118655013200ba021c02b006600540218ae6805700b44ed802b174e1b24026804b15cd013601689db006a00ac5d380331bc600547cb814323ee0af47fe8076806b00cc51e8035199e013201aca3d005a276c0198041006a017409d804d8ffa2cd2020c02d13b600cc00a8519171600962698024806b0c9c1389124805b00cc0168ccf178a1bec59a402d85d60ca44ab8041006601345738281020600d200bc02d002d01060198a3d04e2010418891f712762a8c09d87fc808300cc00a851b06524492019c04105d600cc4ed832923d200d65c582390069010601982f9178a276c194833d0f5e41848df8ba705d60cfc867831080672cb42958033054a01040af8cad057a32741cd82ce80832cb4573805323b100ce5968bc5006600ac6858ba723ee074c0de8ae680672f1451e826500822b9a015d1f7154600ac02a8ae6805700ac5e28041147a017c00a852b08be00cc29c850d02860372019d0dd006636d202fcbc5008228f4015853d1a1636d202acaa300562f1402a92371b6a0a7c6858a3c80572f14190832715ce28f415e90d3171647dc55181bd059e00543728011028623a4015402f979e035c32d86ff12ae0af4140810d005e0a9407585470151017689e831080ab159429c8541199e1d5c5d34053979e1ebc83087b11052333445a86c907be307c5d3404d802a010c596404b979e012c5964033836e21ac8ea803280970c8415284c480872f3c19082eb001a196c15291cd174e395c3d8868d01d2436c28c89db227a2e2a020cb2d064e096c2b2829f1d3212fc3d88ba723aa010432682ed0fba010c4ed4041965a0c143498263203d00ce8fb8063154500c61528f072399009e0198031004e27fc19190d71559009e01382091621009e0198041155a101c19189ff0c2a009c58a40418066010451a88c2808300cc30a86ff006212545878b150cb601ec181804f214a2e940fd8009075e1bac010403380662c4401880410096165c38b85390fea0082025c04109a600cc58886150c961aec00f87c50f92204c02589ff0a0e2c52025c6150caa0a0c58a404180662c4430a864b00120104587804b009e007c08c404b80f600c2020c0e1006100ce0188b150cb623d418182090556125c7e185bb0cde1894264403181462c5a014c9870da2271a00cc5290029000e388850b0b02000a00ac029003200cc8fb8a590062002400a804116321c7c279887906e6018429c84370d962c7410484670c9a2802020c0190052010402780330062002421f84c10a3a19440258b0d0a82202c2ba8b1d101a33a43f580a6809700a4019803100320824020804f0012130421f84e101fa03e2019c019005200540188009006610dc1b9843f163100ce0148b1b009a00cc0188019002a021486a90d700f6012c0bf403380522c3400c8033163a1b4c0188009002a391402781c301f62c62026c05300522c6c00c803100120134027835d09c20c0c01880090052006439b8ffb09822c62029c0310032013400a81c7010a435c1b7817e809b00643d18014806700640188009005200540358033043a2c341ab8e4f009d00ce018800906ba0872018c031002a00a40198b1b0c2a009c58f4043a1a6007a018c019006213740148a0100662c6c170806f163900ce00c8065006300640188717005213bc58e871f21ca027452c4031805200642ac8b0d1632150403d830309ea033c0274029803200cc0618029006247dc5488043145a1ff429c8015003221e40148031008628b474c87b50e76002408a8bae8087002400a8915005200c431091f715221b2c5d7843f01122ee2019d1f70052006418180330062167c548403180320c0c8fb90d706620214083820701fa3eda014d1f70062006401490d7149100a68fb803100860c1400a86bb0b720cc44f4864f053e07f419791270f6214543c991eb0556020c0148f4680870c14021404b85820dba018c2d3003200c4198804b01fa082a025c01921ae010e00a80990a6e010c16081c88087435400c404180f6006201fc08f1a0d00c686b8019814600fc5dd801906ea0024310803f177608245908bc10cb628cc4a9883320c23b1c8fb8a9680332f0400a803f177600641048a330ca214dc02086b30b6216cc2d78d29006202a40418adb03e609144178799011a2c82020c03f17762f041048a330ca2175c02090b100862b6c12280b314662c8487b82af05463e92021c041007e)))) (q (q (ReplayFast.packedGroup 6 0x47dc11183311a96032a00cccd303d90036044854100bd002e00880190cb60034031800b0d7a000c06b801d007e020c043846b0a8a006c01c401d8cb6018c00180c5238247dc047401b99ee00aa00cc00b0d7a003400180d70036006403480608033002c00d80110d7a196c0068003020603a44358d07003247dc0354019801a000c06b87070f5603a4435868f234a1c741ef86990a7222cc0a1814d003200b200dc0110cb60034001800b0d7a004401f810101d220d406b801d01ca1a1c00d8038803b00fc008802b0a8a007200dc03f055603940068101000633dc040400b8022013c32d801b007e022c00591f70119006e027800d00a60ca400180d700ce0a9403c8068801b47dc06b800d003601dc03582a5002200dc19c8ec700de21bc01a88388037003403b80c4801b0034027808f0d7a007c00d40358bfe18540e5802a80371b2c182853701ae00d40768655041200ac30a801b002100d636591a50cb6004200fc08f056e013c35e801f0022011448a8082801b035c1908071011a473415286bd1a0a01a43da8109003e146439d809d0cb6003434380cb006a00e2038c3050662035c038807301ca0aac2ab40738642082401580af0f62042a038c01f122a0394190807280ab1524010403f9942033c008802b00e247dc048865b00fe0ca401f805480ff00ac30a801100fe204c4884091a3ee32840158011019e1aec03880030fae41840388003199a1b2c02a872f011d01fe03f808e810f038406e8011016e0422040c10900220374070866f195645ea00ec04d003a020a03fc6cb024d01de0388a3480e7356c0084071922a20b486b872080130e74004405d8746002202bc3a7001101061d4800880770e2400440398c420022018c4f90abd00be27c90f8802b143400a402d8a1e0052014c45f002900763258eac803719140b64013800e47dc86e806a800f03ac122830c8007000c00d802d0036000c003802b0026134c004801d0a360174030845323ee015415b8613002200ac00e80290006006c04883570441004e00184d30026006c28a82bd23ee16d427381510c6a09a200ec2490005004e00184d30012042400e84fd00e600aa001c0030056007467b80090c4200bc38087050026148403f806280271c04382807f0169000e008803903fa000c05485210115000e00d80310caa004428a87010c2a196c0018ead088e03dc41a40038022196c30a85a70b721c04004863500060f7c31f8cbf10520d7441a8ead0169000e004801b01f219540088515183e00ec900801308ca154c28580030b0a0ed42e7401382c619542dc8013089a010201dc0090c2a16e43e18041086e17cc1ae8067019a003405a40398cb63e64018c04f0a42018a017c0f10a42021a00ec01d02a203843198009013e042400d80f9002219bc0178c1f20820434290803a805f04242d686330012027c1ef88d1208210dc1cf815d00ae412200ec10900361c0444583df1b4a004200dc0110cb600bc00f84d323ee006c07d8725003900be0158031005e47dc64f801d03f61b2c8c38010806300ac00f84d30012036438281070c3647dc00e81e1002220541c3401d803a01da017c01f09a6008e3098008803b147c02a401b8046007406180ab065247343d88e2902a2006a011c64d0412022405481bb0105007610480e50012188421f810100620024310868b106a018c714815101690046008801d11ee008a00ec0230022016400880cf00561aec053801d00e2029419f809b1276024c0bc802da3d2005200ec0fd014e033c008853300561aec011873d0e4224ec049802d003a0052016c0110a66008c39e91e90e41008e016801109a6002404080a5117210fc011402d8022134c21e8cea8047026c273801109a6020405282a31216008c669880880470044269800901020294151890b19a618d4155802b1f8207f401c802e803b146c698401181ae02940508011014e08e43d880fd2399004600880a10d7a029400e808123ee027401680710046007c14f86cb014a0c9c00a833b1cae48dc3d887b30cae14e48ea879d2366250c0a1820f06a217f4070402d803a28d2011c0a5064e1f743d8832e803b004400a852b014a007403880ff041202648e6802b0f62185440b91d503ce1a74680830a803b004464e80148023028401180d723ee026c35e80a5013a1b2c19f86e50452029c0a180ff04ca0af4167859100223afc13c801c8047008c06e80a50046020419380a10a321af489240238142025403891f70146146435e82bd013a029437f80970e5e02e405381090a620a0401182cf05ca07fc05d802d02860c7c7fe818c814732840674095812a24540534095814a0c8412d80a1029a02548fb809d1e5203cc8ea87b10cf2476204ac14d014a0c8428c86bd012a0df411c87d70a9a152c3d8919919820c2c0f2907b01a23d12016c0a30059021e05180868057028c0154029814600a201bc0a3006d043e0518f0c81e3028c07840d78146035a01dc0a30075043605182e6820f028c566410381460b72080c0a3040103fe05182a881fb028c14440fb8146372a07cc0a3023903be051827081db028c11f40eb81460932072c0a305f90386051867681bb028c71b40db8146377a06cc0a31bb9033e05182ea819b028c5ba40cb81462a32063c0a315a503160518ab68187028c59440b58146) (ReplayFast.packedGroup 5 0x52009c0030bb6005c27a800d0cea004c3388d27086a006a00bc0170bb6088c000800d01923ba200dcff311463fc200cc4f50005005e00185db0446000400682f700263ba427a8001030215b419a81a51e62179479a40158002060417b8489187d002e00583308027008405c8a84802336a47f7805d1fd5003e8668330801b039c0014007800e003407180f4801b000c023800d010a136c0da81050311003607a8003001a1384007800309c21b5426184a6801f000c05887cd0e6e1b5406f8047008602cc8fb80310052486416686b30ce634f400791f700160cc42f5400fa3ee002c1988e21223e0002006c0df001a01b405880ad23ee04f42be8122801b000c06f804700860304058800d0dd213cc21182cd000613cc8fb812d008e002c19886b518524864710800f1fe63fac21280011e0a3cbc76b82131099003e8fb800b066225ec8f2897e801b000c8fb800b19b612a400782d103de06d405880b3084630a400186a90dea1c4435a85130ce60032007d0d5000500361988015001e01547f9400ba1ae000a003c3030007002c0a8800b002e14cc00991f7000600fc1988cbd0e42423a001c00b049247dc0038017001a036c01581010022193c00140118152020c04486fb00c9000e00582490ff2005c00680db000e000c01586bb2315003600585330096003401f91f7193e36ac1d684d8801b00ac35d80070006040c00b80110c8e1f2440d85a70016134c299824923ee1fe400d8023003a462c836807d0242003200bc0170016134c00c4017802e00fc00f40198026334c31a9020802f001c08080030016134c015822106ae00640084007800e00940054007801600ac124802701de00442d3801700963474931835706da3bdc1b8853f03f6172440a800720c2017c8df8088802f002c12480db06a60044077807701da00ac35d91f7213e1fe41988faf002e08a401e401fa3ee0cc200bc00b0492017c6ac80888027004c00f80770016005c07691f7004a01940058249010600340729236804f01640054013803e01dc015800b0492004c084802d004e06ac06340138016007c12d83711dee00cc8fb8889059e001c31a8164800f07ec015800b004a01dc29a824924c643441ab8eb9028600443b5881520c246640098007021d00ce269800a805b002c269803a803f000c015800b09a6005c080801f0022008c12e401f81de00ac35d800b0492017c364804d2349006e01181de802f005c00584d319a5005e00b800b09a618d200bc01b002e042200ec00b0d7600cc29c918b0c8e004200bc03f001614cc8fb8331198e423c00b847120661c8200dc03f0016134c12485db0076)) (q (ReplayFast.packedGroup 3 0x4352008c00717c60052005cc13210e17aa004c0030dd6001e00580091fd2000c0038da90aba00441fe8feb07f6015c0208ff10ab63fd2004c00b000e36a40048fea8023001c00840058026002c00385db0446000400b8ff70bbe3fd43188341000a014200bc0071b52176c7f5805d0ce23fba009c5db0446000400990d917c63ba2009cbff0bb6004c00a82231dd2000200ac003236a1c2426e86d50906088c000805b222a19d433880bd1a4e10cc7f78ff11fda3fcc7db8cf9094e15ac06a828d01a600a48668075005e3c12009c5db0026006400a86751a4e10d427440158032004c2ed822300020034774827f0192) (q (ReplayFast.packedGroup 2 0x1c000807b09ea3fc400584b51f6e0a9402740018012001400882230002016c0068a9b0422084c0068b25054a3edc609911523fa320c1589087055609d47f78ff70ac20304797825b1f52107432d87a71fe5004600482230002001c002800d00223fdc05f800309ba20ac005805100922f542f58125028a) (ReplayFast.packedGroup 0 0x3060647dc00782d10006002400280110042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32384 : (runProg 6 (evenMask 217) (s32384,get4 s32384 0) p32384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h56 h63 h64 h74 h76 h84 h87 h90 h94 h96 h99 h102 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32384 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R (R Z7750 u28 28) u99 99),(R u1 Z4 1)⟩,⟨Z897,(R Z5239 u96 96),Z897,Z897⟩,⟨(R u102 Z1965 102),Z6060,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u56 Z2667 56),(R Z6889 u74 74),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4064,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,Z5471,Z1121,Z1121⟩,⟨(R (R Z2188 u74 74) u122 122),Z6440,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u56 Z2894 56),(R Z7102 u74 74),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4450 u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u76 Z1430 76),(R Z5609 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2316 u61 61),Z6729,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u62 Z3191 62),(R Z7334 u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z665,Z4960,Z665,Z665⟩,⟨Z1758,Z5768,Z1758,Z1758⟩,⟨Z2486,Z6812,Z2486,Z2486⟩,⟨Z3472,(R Z7599 u31 31),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R (R Z7780 u31 31) u99 99),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z5277,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6196 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6923 u31 31),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5495 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2222,(R Z6508 u99 99),Z2222,Z2222⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7154 u74 74) u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4574 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1504 62),(R Z5630 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2367 62),(R Z6747 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7421,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4985 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z5800,Z1824,Z1824⟩,⟨Z2506,Z6833,Z2506,Z2506⟩,⟨Z3589,Z7629,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R Z7832 u99 99),(R u1 Z43 1)⟩,⟨Z1023,(R Z5308 u117 117),Z1023,Z1023⟩,⟨(R Z2052 u38 38),Z6272,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2741 u61 61),Z6969,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z334,Z4323,Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5527,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2253,(R Z6584 u31 31),Z2253,Z2253⟩,⟨(R u57 Z3020 57),Z7216,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),Z4644,(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5670,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2407 63),Z6766,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3351,Z7496,Z3351,Z3351⟩⟩,⟨⟨(R Z780 u12 12),Z5022,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1844,(R Z5833 u117 117),Z1844,Z1844⟩,⟨Z2572,(R Z6853 u31 31),Z2572,Z2572⟩,⟨Z3635,(R Z7695 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R (R Z5439 u96 96) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6356,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u56 Z2832 56),(R Z7050 u74 74),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4382,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,(R Z5568 u117 117),Z1372,Z1372⟩,⟨(R u76 Z2278 76),Z6701,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3092 u64 64),Z7267,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z637,(R Z4714 u117 117),Z637,Z637⟩,⟨(R Z1734 u38 38),(R Z5694 u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2452 u127 127),Z6788,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3413,(R Z7578 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z825 1),(R Z5052 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1893 u38 38),(R Z5992 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2623,Z6871,Z2623,Z2623⟩,⟨Z3690,Z7725,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R Z7754 u28 28),(R u1 Z13 1)⟩,⟨Z909,(R Z5245 u96 96),Z909,Z909⟩,⟨(R u102 Z1971 102),Z6080,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u56 Z2672 56),(R Z6893 u74 74),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R Z270 u38 38),Z4088,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1128 u94 94),Z5476,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,(R Z6460 u31 31),Z2196,Z2196⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z7121 u74 74) u99 99),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4456 u96 96) u117 117),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5613 u96 96) u117 117),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2336,(R Z6734 u74 74),Z2336,Z2336⟩,⟨(R u126 Z3195 126),(R Z7364 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4967,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1773,(R Z5775 u117 117),Z1773,Z1773⟩,⟨Z2490,Z6816,Z2490,Z2490⟩,⟨Z3512,(R Z7605 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R Z7794 u31 31),(R u65 Z31 65)⟩,⟨(R u20 Z973 20),Z5283,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),Z6212,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2700,(R Z6936 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z316 7),Z4214,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5509 u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R Z2237 u99 99),Z6525,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z2957 121),(R Z7163 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4594,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 Z1516 62),(R Z5636 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6751,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3320,Z7439,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z742 71),Z4993,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,(R Z5807 u117 117),Z1828,Z1828⟩,⟨(R u57 Z2515 57),(R (R Z6839 u28 28) u31 31),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3595,(R (R Z7643 u28 28) u31 31),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,Z7851,(R u65 Z64 65)⟩,⟨Z1041,Z5423,Z1041,Z1041⟩,⟨(R u102 Z2071 102),Z6300,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 Z2781 62),Z6987,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4338,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1316 90),(R Z5547 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2264 u12 12),(R Z6600 u31 31),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7222,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z605,Z4656,Z605,Z605⟩,⟨(R u1 Z1666 1),Z5675,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2413 63),Z6773,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3359,Z7514,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z785 76),Z5029,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1858,Z5845,Z1858,Z1858⟩,⟨Z2585,Z6857,Z2585,Z2585⟩,⟨Z3645,(R Z7702 u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3881,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1087,Z5446,Z1087,Z1087⟩,⟨Z2136,Z6380,Z2136,Z2136⟩,⟨Z2838,(R (R Z7072 u28 28) u74 74),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z370 71),(R Z4408 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,(R Z5577 u117 117),Z1379,Z1379⟩,⟨Z2282,Z6716,Z2282,Z2282⟩,⟨Z3105,(R Z7277 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨(R u102 Z1739 102),(R Z5703 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2458,Z6793,Z2458,Z2458⟩,⟨Z3424,Z7584,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),Z5214,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1899 102),Z6008,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2635,Z6877,Z2635,Z2635⟩,⟨Z3707,(R (R Z7733 u28 28) u31 31),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7763 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z919 20),Z5253,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u102 Z1975 102),(R Z6112 u74 74),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2677 56),(R Z6897 u74 74),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u102 Z289 102),Z4098,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1141 7),Z5482,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2208,Z6476,Z2208,Z2208⟩,⟨(R u57 Z2936 57),(R (R (R Z7130 u28 28) u74 74) u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z512,Z4490,Z512,Z512⟩,⟨Z1484,(R Z5619 u96 96),Z1484,Z1484⟩,⟨Z2346,(R (R Z6739 u31 31) u74 74),Z2346,Z2346⟩,⟨(R u126 Z3202 126),(R Z7369 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4973,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1790,(R Z5784 u117 117),Z1790,Z1790⟩,⟨Z2498,(R Z6822 u99 99),Z2498,Z2498⟩,⟨Z3525,Z7610,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7799 u99 99),Z35⟩,⟨(R u20 Z980 20),(R Z5288 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2018 71),Z6236,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6948,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4228,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R Z5514 u96 96),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R Z2241 u99 99),(R (R Z6544 u28 28) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z2961 121),(R Z7168 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4602,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5645 u96 96),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u126 Z2390 126),Z6756,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3324,(R (R Z7446 u28 28) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z749 71),Z4997,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z5818,Z1833,Z1833⟩,⟨(R u121 Z2541 121),(R Z6843 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7659 u31 31),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5429,Z1054,Z1054⟩,⟨(R u57 Z2089 57),(R Z6316 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6999 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4348,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5555 u117 117),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2270,(R Z6644 u99 99),Z2270,Z2270⟩,⟨(R u57 Z3034 57),Z7244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨(R u65 Z1695 65),Z5681,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,Z6779,Z2428,Z2428⟩,⟨Z3376,Z7520,Z3376,Z3376⟩⟩,⟨⟨Z799,Z5034,Z799,Z799⟩,⟨Z1862,(R Z5864 u117 117),Z1862,Z1862⟩,⟨Z2602,(R Z6863 u99 99),Z2602,Z2602⟩,⟨Z3656,Z7709,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1101,(R Z5450 u117 117),Z1101,Z1101⟩,⟨Z2157,(R Z6409 u28 28),Z2157,Z2157⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z7084 u74 74),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4430 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R Z5589 u96 96),Z1387,Z1387⟩,⟨(R u76 Z2286 76),(R Z6721 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3117,Z7289,Z3117,Z3117⟩⟩,⟨⟨Z652,Z4935,Z652,Z652⟩,⟨Z1746,Z5756,Z1746,Z1746⟩,⟨Z2467,Z6801,Z2467,Z2467⟩,⟨Z3441,(R (R Z7590 u28 28) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),Z5220,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1952 102),Z6020,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2648,Z6881,Z2648,Z2648⟩,⟨Z3718,(R (R Z7737 u28 28) u31 31),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R Z7767 u28 28),(R u65 Z23 65)⟩,⟨Z943,Z5270,Z943,Z943⟩,⟨(R u7 Z1984 7),Z6180,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u20 Z2681 20),(R Z6907 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4106 u117 117),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u20 Z1187 20),Z5488,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2213,(R Z6496 u28 28),Z2213,Z2213⟩,⟨(R u57 Z2941 57),(R (R Z7145 u74 74) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4554,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1495 u94 94),(R Z5625 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2354 62),(R Z6743 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7413 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4981 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,Z5794,Z1820,Z1820⟩,⟨Z2502,(R Z6829 u28 28),Z2502,Z2502⟩,⟨Z3534,(R Z7616 u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R Z7827 u99 99),(R u1 Z39 1)⟩,⟨(R u20 Z989 20),Z5296,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2035,Z6252,Z2035,Z2035⟩,⟨Z2729,(R Z6964 u99 99),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z327 71),Z4248,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1254 57),Z5522,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,(R Z6568 u28 28),Z2245,Z2245⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7194,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4622,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1620,Z5665,Z1620,Z1620⟩,⟨Z2401,Z6760,Z2401,Z2401⟩,⟨Z3333,(R Z7460 u31 31),Z3333,Z3333⟩⟩,⟨⟨Z768,Z5015,Z768,Z768⟩,⟨Z1837,(R Z5824 u117 117),Z1837,Z1837⟩,⟨Z2560,(R (R Z6849 u31 31) u99 99),Z2560,Z2560⟩,⟨Z3619,(R Z7689 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5435 u96 96),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u121 Z2115 121),Z6332,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u56 Z2826 56),(R Z7018 u99 99),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4362,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5562 u117 117),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2274,Z6664,Z2274,Z2274⟩,⟨(R u121 Z3058 121),(R (R Z7250 u28 28) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z628,(R Z4696 u117 117),Z628,Z628⟩,⟨Z1714,Z5687,Z1714,Z1714⟩,⟨(R Z2448 u127 127),(R Z6784 u31 31),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3385,(R Z7547 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),(R Z5043 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1867 u99 99),Z5961,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2612 u122 122),(R Z6867 u99 99),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3665,(R Z7717 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3939,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5466,Z1108,Z1108⟩,⟨(R Z2183 u122 122),(R Z6424 u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u56 Z2882 56),(R Z7096 u74 74),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4440 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5593 u96 96),Z1392,Z1392⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,⟨(R Z3121 u122 122),(R Z7300 u99 99),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z656,Z4956,Z656,Z656⟩,⟨Z1754,Z5762,Z1754,Z1754⟩,⟨(R Z2480 u64 64),(R Z6808 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3449,(R Z7594 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z859,Z5233,Z859,Z859⟩,⟨(R u102 Z1957 102),Z6048,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2663 u99 99),(R Z6885 u74 74),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3733,(R Z7743 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R (R Z7751 u28 28) u99 99),(R u1 Z5 1)⟩,⟨(R u90 Z899 90),(R Z5240 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u102 Z1966 102),(R Z6068 u31 31),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2668,(R Z6890 u74 74),Z2668,Z2668⟩⟩,⟨⟨Z247,Z4068,Z247,Z247⟩,⟨(R Z1124 u94 94),Z5473,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,⟨(R u56 Z2897 56),(R Z7103 u74 74),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z447,(R (R Z4453 u96 96) u117 117),Z447,Z447⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5610 u96 96),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2318 u61 61),(R Z6731 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3192 62),(R Z7346 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z669,Z4961,Z669,Z669⟩,⟨Z1762,Z5769,Z1762,Z1762⟩,⟨Z2487,Z6813,Z2487,Z2487⟩,⟨Z3501,(R Z7602 u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R (R Z7781 u31 31) u99 99),(R u65 Z28 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5279,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1993 7),(R Z6200 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u20 Z2686 20),(R Z6925 u99 99),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z309 7),Z4200,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1197 56),Z5497,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2228,Z6512,Z2228,Z2228⟩,⟨(R u121 Z2954 121),(R (R Z7155 u74 74) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z545,(R Z4576 u117 117),Z545,Z545⟩,⟨(R u62 Z1509 62),(R Z5632 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2370 u38 38),Z6748,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3317,(R Z7434 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4987 u96 96) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,Z5802,Z1825,Z1825⟩,⟨Z2507,Z6834,Z2507,Z2507⟩,⟨Z3591,Z7630,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,Z7844,(R u1 Z44 1)⟩,⟨Z1030,(R Z5418 u96 96),Z1030,Z1030⟩,⟨(R u102 Z2058 102),Z6276,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2744 u61 61),(R Z6982 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4330,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5528 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R Z6588 u31 31),Z2254,Z2254⟩,⟨(R u57 Z3021 57),(R Z7217 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4650,Z599,Z599⟩,⟨(R (R Z1632 u28 28) u64 64),Z5672,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2408,Z6767,Z2408,Z2408⟩,⟨Z3352,Z7499,Z3352,Z3352⟩⟩,⟨⟨(R Z781 u12 12),Z5024,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1855,(R Z5839 u117 117),Z1855,Z1855⟩,⟨Z2581,(R Z6854 u31 31),Z2581,Z2581⟩,⟨Z3641,(R Z7696 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1080,(R Z5441 u96 96),Z1080,Z1080⟩,⟨(R u121 Z2125 121),Z6357,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z7058 u28 28) u74 74),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4386,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,Z5570,Z1373,Z1373⟩,⟨Z2279,(R Z6713 u74 74),Z2279,Z2279⟩,⟨(R (R Z3093 u28 28) u64 64),Z7268,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z641,(R Z4716 u117 117),Z641,Z641⟩,⟨(R Z1735 u38 38),Z5696,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2453 u127 127),Z6790,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3415,Z7580,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z827 1),Z5208,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u38 38),(R Z5996 u31 31),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2625,Z6874,Z2625,Z2625⟩,⟨Z3691,Z7728,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R Z7757 u28 28),(R u1 Z14 1)⟩,⟨(R u90 Z910 90),Z5249,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u102 Z1972 102),Z6084,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z6894 u74 74) u99 99),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R Z271 u38 38),Z4092,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1132 7),(R Z5477 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z6464,Z2198,Z2198⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7123 u74 74),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z493,(R Z4462 u96 96),Z493,Z493⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5615 u96 96),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2342,(R Z6735 u74 74),Z2342,Z2342⟩,⟨(R u126 Z3197 126),(R Z7366 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4970,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1787,Z5777,Z1787,Z1787⟩,⟨Z2491,Z6817,Z2491,Z2491⟩,⟨Z3515,Z7607,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R Z7795 u31 31),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),Z5285,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2007 71),Z6216,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2706,(R Z6937 u31 31),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z317 7),Z4218,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R Z5511 u96 96),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2238,Z6529,Z2238,Z2238⟩,⟨(R u121 Z2958 121),(R Z7164 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4595,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 Z1520 62),(R (R Z5639 u96 96) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2384 126),Z6753,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3321,Z7441,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z745 71),Z4994,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z5809,Z1829,Z1829⟩,⟨(R u57 Z2516 57),(R Z6840 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3596,(R (R Z7645 u28 28) u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5424,Z1044,Z1044⟩,⟨(R Z2081 u120 120),Z6304,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6990,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4340,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5549,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2266 u12 12),Z6616,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7240,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z606,(R Z4658 u117 117),Z606,Z606⟩,⟨(R u1 Z1672 1),(R Z5676 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2415 63),Z6774,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3372,(R Z7515 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z791 76),Z5030,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1859,(R Z5848 u117 117),Z1859,Z1859⟩,⟨Z2586,Z6858,Z2586,Z2586⟩,⟨Z3647,(R Z7705 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3882,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1088,Z5447,Z1088,Z1088⟩,⟨Z2141,Z6392,Z2141,Z2141⟩,⟨(R u63 Z2839 63),(R (R Z7073 u31 31) u74 74),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z386,Z4414,Z386,Z386⟩,⟨Z1381,Z5579,Z1381,Z1381⟩,⟨(R u76 Z2283 76),Z6717,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3107,Z7283,Z3107,Z3107⟩⟩,⟨⟨Z649,Z4930,Z649,Z649⟩,⟨Z1741,Z5753,Z1741,Z1741⟩,⟨Z2459,Z6795,Z2459,Z2459⟩,⟨Z3425,Z7586,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),Z5215,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1902 102),Z6012,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2640,Z6878,Z2640,Z2640⟩,⟨Z3708,(R (R (R Z7734 u28 28) u31 31) u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7764 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z922 20),(R Z5254 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1976 102),(R (R Z6136 u31 31) u74 74),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u56 Z2678 56),(R Z6898 u74 74),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z290,Z4102,Z290,Z290⟩,⟨(R u7 Z1145 7),Z5483,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,Z6484,Z2209,Z2209⟩,⟨(R u57 Z2937 57),(R (R Z7132 u28 28) u74 74),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4496,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1485,(R Z5620 u96 96),Z1485,Z1485⟩,⟨Z2347,(R Z6740 u74 74),Z2347,Z2347⟩,⟨(R u126 Z3207 126),Z7398,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,(R Z4975 u117 117),Z705,Z705⟩,⟨Z1791,Z5790,Z1791,Z1791⟩,⟨Z2499,Z6823,Z2499,Z2499⟩,⟨Z3528,(R Z7612 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7823 u99 99),(R u1 Z36 1)⟩,⟨(R u20 Z982 20),Z5290,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2019 71),Z6240,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6961 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4230,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5515 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2242,(R Z6548 u28 28),Z2242,Z2242⟩,⟨(R u121 Z2962 121),(R Z7170 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4604,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R Z5648 u96 96) u117 117),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6757 u99 99),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3326,(R Z7451 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),(R Z4998 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,(R Z5819 u117 117),Z1834,Z1834⟩,⟨(R u121 Z2542 121),(R Z6844 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R Z7667 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3864,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5431 u96 96),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2095 57),Z6320,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2816 126),(R Z7007 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4350,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,Z5557,Z1341,Z1341⟩,⟨Z2271,(R Z6652 u99 99),Z2271,Z2271⟩,⟨(R u121 Z3046 121),Z7246,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,(R Z4680 u117 117),Z620,Z620⟩,⟨(R u65 Z1703 65),Z5682,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2429,Z6780,Z2429,Z2429⟩,⟨Z3380,(R (R Z7522 u28 28) u31 31),Z3380,Z3380⟩⟩,⟨⟨(R Z808 u96 96),Z5037,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1863,(R Z5918 u31 31),Z1863,Z1863⟩,⟨(R Z2607 u122 122),(R Z6864 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3658,(R Z7713 u99 99),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3898,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1102,Z5452,Z1102,Z1102⟩,⟨Z2159,(R Z6412 u28 28),Z2159,Z2159⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z7088 u74 74) u99 99),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4434 u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1388,(R Z5590 u96 96),Z1388,Z1388⟩,⟨(R u76 Z2287 76),(R Z6722 u31 31),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3118 u122 122),Z7292,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z653,Z4952,Z653,Z653⟩,⟨(R u102 Z1749 102),(R Z5757 u117 117),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2472,Z6804,Z2472,Z2472⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z853 65),Z5223,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1953 102),(R Z6032 u74 74),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2660 u99 99),Z6882,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3722,(R (R Z7738 u28 28) u31 31),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R Z7768 u28 28),(R u65 Z24 65)⟩,⟨Z958,Z5271,Z958,Z958⟩,⟨(R u7 Z1986 7),Z6184,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2682 20),Z6909,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z294,(R Z4107 u117 117),Z294,Z294⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5489,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2216,(R Z6497 u31 31),Z2216,Z2216⟩,⟨(R u57 Z2945 57),(R Z7147 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,Z4562,Z519,Z519⟩,⟨(R Z1496 u94 94),(R Z5626 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2358 62),(R Z6744 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7415,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4982 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,Z5796,Z1821,Z1821⟩,⟨Z2503,(R Z6830 u31 31),Z2503,Z2503⟩,⟨Z3572,Z7623,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7828 u99 99),(R u1 Z40 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5299 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u56 Z2036 56),(R Z6260 u31 31),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2735,Z6965,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),(R Z4320 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5523,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2247,(R Z6572 u31 31),Z2247,Z2247⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7197,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),Z4624,(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5666,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2402,Z6761,Z2402,Z2402⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩,⟨⟨Z774,(R Z5017 u117 117),Z774,Z774⟩,⟨Z1838,Z5826,Z1838,Z1838⟩,⟨Z2561,(R Z6850 u31 31),Z2561,Z2561⟩,⟨Z3620,(R (R Z7690 u28 28) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5436 u96 96),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6340,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7020 u99 99),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4364,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5564,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u76 Z2275 76),Z6672,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3059 121),(R Z7252 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z631,Z4702,Z631,Z631⟩,⟨Z1720,(R Z5689 u117 117),Z1720,Z1720⟩,⟨Z2449,Z6785,Z2449,Z2449⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z819 1),Z5045,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1868 u99 99),Z5964,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2613,(R Z6868 u99 99),Z2613,Z2613⟩,⟨Z3666,Z7718,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3947,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,Z5467,Z1109,Z1109⟩,⟨(R (R Z2185 u74 74) u122 122),Z6428,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u56 Z2884 56),(R (R Z7097 u28 28) u74 74),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4442 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R Z5594 u96 96) u117 117),Z1393,Z1393⟩,⟨Z2299,Z6726,Z2299,Z2299⟩,⟨(R Z3123 u122 122),(R Z7322 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z657,Z4957,Z657,Z657⟩,⟨(R u102 Z1755 102),Z5763,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2481,(R Z6809 u31 31),Z2481,Z2481⟩,⟨Z3469,(R Z7595 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z864,(R Z5235 u96 96),Z864,Z864⟩,⟨(R u102 Z1961 102),Z6049,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2664 u99 99),(R Z6886 u74 74),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3735,(R Z7744 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R (R Z7752 u28 28) u99 99),(R u1 Z7 1)⟩,⟨(R u90 Z907 90),(R Z5241 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1968 102),Z6072,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u20 Z2670 20),(R (R Z6891 u28 28) u74 74),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z268,Z4082,Z268,Z268⟩,⟨(R Z1126 u94 94),Z5474,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2190,Z6452,Z2190,Z2190⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7104 u74 74),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4454 u96 96) u117 117),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1447,(R Z5611 u96 96),Z1447,Z1447⟩,⟨(R Z2320 u61 61),(R Z6732 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u62 Z3193 62),(R (R Z7353 u28 28) u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z680,(R Z4962 u117 117),Z680,Z680⟩,⟨Z1767,(R Z5770 u117 117),Z1767,Z1767⟩,⟨Z2488,Z6814,Z2488,Z2488⟩,⟨Z3503,(R Z7603 u31 31),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R Z7789 u31 31),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),Z5280,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1995 7),Z6204,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2694,Z6933,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z312 7),(R Z4204 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5501,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2234,Z6516,Z2234,Z2234⟩,⟨(R u121 Z2955 121),(R (R Z7156 u74 74) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4582,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 Z1510 62),(R Z5633 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2377 126),Z6749,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,Z7436,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z739 71),(R Z4989 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1826,(R Z5803 u117 117),Z1826,Z1826⟩,⟨(R u57 Z2509 57),Z6835,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z7634 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7846,(R u1 Z45 1)⟩,⟨Z1032,Z5419,Z1032,Z1032⟩,⟨Z2061,Z6292,Z2061,Z2061⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6984,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4332,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5530,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z6592 u31 31),Z2256,Z2256⟩,⟨(R u57 Z3022 57),(R Z7218 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z602,Z4652,Z602,Z602⟩,⟨Z1659,Z5673,Z1659,Z1659⟩,⟨(R u63 Z2409 63),(R Z6770 u31 31),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3353,(R Z7512 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z783 u12 12),(R Z5025 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1856,Z5841,Z1856,Z1856⟩,⟨Z2582,(R Z6855 u31 31),Z2582,Z2582⟩,⟨Z3642,(R (R Z7698 u31 31) u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1081,Z5444,Z1081,Z1081⟩,⟨(R u121 Z2126 121),Z6360,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z7059 u31 31) u74 74),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4392,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1374,(R Z5573 u117 117),Z1374,Z1374⟩,⟨Z2280,Z6714,Z2280,Z2280⟩,⟨(R (R Z3094 u28 28) u64 64),Z7269,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z644,Z4922,Z644,Z644⟩,⟨Z1736,(R Z5698 u117 117),Z1736,Z1736⟩,⟨Z2454,Z6791,Z2454,Z2454⟩,⟨Z3417,(R Z7581 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z828 1),(R Z5209 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1895 u38 38),(R Z6001 u99 99),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2632,Z6875,Z2632,Z2632⟩,⟨Z3692,Z7731,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R Z7759 u28 28),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z5251,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1973 102),(R Z6104 u74 74),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u20 Z2675 20),(R Z6895 u74 74),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R Z272 u38 38),Z4094,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u7 Z1135 7),Z5479,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,(R Z6468 u99 99),Z2204,Z2204⟩,⟨(R u57 Z2933 57),(R Z7124 u74 74),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z506,Z4478,Z506,Z506⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5617 u96 96),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2344,(R Z6737 u74 74),Z2344,Z2344⟩,⟨(R u126 Z3198 126),(R Z7367 u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4971,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1788,(R Z5779 u117 117),Z1788,Z1788⟩,⟨Z2495,Z6818,Z2495,Z2495⟩,⟨Z3519,Z7608,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7796 u31 31),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),Z5286,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2012 71),Z6224,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2713 u120 120),(R Z6939 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4224,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5512 u96 96),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2239 u99 99),Z6532,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z2959 121),(R Z7165 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4598,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1591,(R Z5641 u96 96),Z1591,Z1591⟩,⟨(R u126 Z2386 126),(R Z6754 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3322,Z7442,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z746 71),Z4995,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,(R Z5812 u117 117),Z1830,Z1830⟩,⟨(R u57 Z2518 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z7650 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z5425,Z1046,Z1046⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6992 u28 28) u31 31),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5551,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2268 u12 12),(R Z6632 u99 99),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u57 Z3032 57),(R Z7241 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z609,(R Z4660 u117 117),Z609,Z609⟩,⟨(R u65 Z1692 65),Z5678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2417 63),Z6775,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3373,Z7517,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z795 76),Z5031,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1860,Z5855,Z1860,Z1860⟩,⟨Z2589,Z6859,Z2589,Z2589⟩,⟨Z3649,Z7707,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3883,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1098,Z5448,Z1098,Z1098⟩,⟨Z2147,Z6404,Z2147,Z2147⟩,⟨(R u63 Z2840 63),(R Z7079 u74 74),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z387,Z4416,Z387,Z387⟩,⟨Z1384,(R Z5582 u117 117),Z1384,Z1384⟩,⟨(R u76 Z2284 76),Z6718,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3114,Z7285,Z3114,Z3114⟩⟩,⟨⟨Z650,Z4931,Z650,Z650⟩,⟨(R u102 Z1743 102),Z5754,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2461,(R Z6796 u28 28),Z2461,Z2461⟩,⟨Z3427,(R (R Z7588 u28 28) u31 31),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z847 65),Z5216,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u117 117),Z6013,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2644,Z6879,Z2644,Z2644⟩,⟨Z3713,(R (R Z7735 u28 28) u31 31),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R Z7765 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z926 20),Z5256,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1977,Z6172,Z1977,Z1977⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6899 u74 74),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u102 Z291 102),Z4104,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1148 7),(R Z5484 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z6492,Z2210,Z2210⟩,⟨(R u57 Z2939 57),(R (R Z7135 u28 28) u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4506,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,(R (R Z5621 u96 96) u117 117),Z1487,Z1487⟩,⟨Z2348,(R (R Z6741 u74 74) u99 99),Z2348,Z2348⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7400,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4977,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,Z5791,Z1818,Z1818⟩,⟨Z2500,Z6824,Z2500,Z2500⟩,⟨Z3530,(R Z7613 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R Z7824 u99 99),(R u1 Z37 1)⟩,⟨(R u20 Z983 20),Z5292,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2023 71),Z6244,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6962 u31 31),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4236,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R (R Z5517 u96 96) u117 117),Z1235,Z1235⟩,⟨Z2243,(R Z6552 u28 28),Z2243,Z2243⟩,⟨(R u121 Z2963 121),(R Z7178 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4606 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5663,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u126 Z2393 126),Z6758,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3327,(R Z7452 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z754,Z5000,Z754,Z754⟩,⟨Z1835,Z5821,Z1835,Z1835⟩,⟨(R u121 Z2547 121),(R Z6845 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,(R Z7669 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5433 u96 96),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u57 Z2099 57),(R Z6324 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7009 u99 99),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4355 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1355,Z5559,Z1355,Z1355⟩,⟨(R u76 Z2272 76),Z6656,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3047 121),Z7247,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,Z4686,Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z5683 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,Z6781,Z2434,Z2434⟩,⟨Z3382,(R Z7526 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z811,(R Z5038 u117 117),Z811,Z811⟩,⟨Z1864,Z5956,Z1864,Z1864⟩,⟨(R Z2608 u122 122),(R Z6865 u99 99),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3661,(R Z7714 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3899,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5464,Z1103,Z1103⟩,⟨Z2164,(R Z6416 u31 31),Z2164,Z2164⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7090 u74 74),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4436 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,(R Z5591 u96 96),Z1389,Z1389⟩,⟨(R u76 Z2288 76),Z6723,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3119 u122 122),(R Z7297 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z654,(R Z4953 u96 96),Z654,Z654⟩,⟨(R u102 Z1750 102),Z5759,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2475 u64 64),Z6806,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3445,(R Z7592 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z854 65),Z5228,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1954 102),Z6040,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2661,Z6883,Z2661,Z2661⟩,⟨Z3725,(R (R Z7739 u28 28) u31 31),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R (R Z7776 u31 31) u99 99),(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5273 u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1987 7),Z6188,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2683 56),Z6919,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4108 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1191 56),(R Z5490 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2219,(R Z6500 u31 31),Z2219,Z2219⟩,⟨(R u57 Z2946 57),(R Z7149 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4566,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1497 u94 94),(R Z5627 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2360 62),(R Z6745 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7416 u99 99),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4983 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,Z5797,Z1822,Z1822⟩,⟨Z2504,Z6831,Z2504,Z2504⟩,⟨Z3575,Z7624,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R Z7829 u99 99),(R u1 Z41 1)⟩,⟨(R (R u20 Z994 20) u28 28),Z5301,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u56 Z2038 56),Z6264,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2738,Z6966,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),Z4321,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5525,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2248,(R (R Z6576 u31 31) u99 99),Z2248,Z2248⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7204,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R Z4636 u117 117),(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5667,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2404 63),Z6762,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3339,(R Z7491 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z778,Z5019,Z778,Z778⟩,⟨Z1839,(R Z5828 u117 117),Z1839,Z1839⟩,⟨Z2563,(R Z6851 u31 31),Z2563,Z2563⟩,⟨Z3632,(R Z7692 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5437 u96 96),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6348,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u56 Z2829 56),(R Z7042 u74 74),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4372 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1367 u31 31),Z5566,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2276,Z6680,Z2276,Z2276⟩,⟨(R u121 Z3060 121),(R Z7255 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z632,Z4704,Z632,Z632⟩,⟨Z1726,Z5691,Z1726,Z1726⟩,⟨(R Z2450 u127 127),(R Z6786 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3390,(R Z7569 u31 31),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z821 1),(R Z5047 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1869 u99 99),Z5968,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2619,Z6869,Z2619,Z2619⟩,⟨Z3670,Z7723,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3967,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5468,Z1114,Z1114⟩,⟨(R (R Z2186 u74 74) u122 122),Z6432,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u56 Z2885 56),(R Z7099 u74 74),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4446 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5596 u96 96),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2306,Z6727,Z2306,Z2306⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7323 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z663,Z4958,Z663,Z663⟩,⟨(R u102 Z1756 102),(R Z5764 u117 117),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2482,Z6810,Z2482,Z2482⟩,⟨Z3470,(R Z7596 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u20 Z877 20),(R Z5237 u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 Z1962 102),Z6052,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2665 u99 99),(R Z6887 u74 74),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3737,(R (R Z7748 u28 28) u99 99),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R (R Z7753 u28 28) u99 99),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),(R (R Z5243 u96 96) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1969 102),(R Z6076 u99 99),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 Z2671 56),(R (R Z6892 u31 31) u74 74),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R Z269 u38 38),Z4086,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1127 u94 94),Z5475,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,(R Z6456 u28 28),Z2194,Z2194⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7120 u74 74),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4455 u96 96) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1464,(R Z5612 u96 96),Z1464,Z1464⟩,⟨Z2332,(R Z6733 u74 74),Z2332,Z2332⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7357 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z693,Z4964,Z693,Z693⟩,⟨Z1770,Z5772,Z1770,Z1770⟩,⟨Z2489,Z6815,Z2489,Z2489⟩,⟨Z3505,(R Z7604 u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R Z7792 u31 31),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),(R Z5281 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),(R Z6208 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2695,Z6935,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z315 7),Z4206,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1202 56),(R Z5504 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2236 u99 99),Z6524,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2956 121),(R Z7160 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4590,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 Z1515 62),(R (R Z5634 u96 96) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2380 126),Z6750,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,(R Z7437 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z740 71),Z4992,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,Z5805,Z1827,Z1827⟩,⟨(R u57 Z2512 57),Z6837,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z7636 u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7848,(R u65 Z62 65)⟩,⟨Z1038,Z5421,Z1038,Z1038⟩,⟨(R u102 Z2067 102),Z6296,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u62 Z2777 62),(R Z6985 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4334,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5544,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,(R Z6596 u31 31),Z2259,Z2259⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7220 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z603,Z4654,Z603,Z603⟩,⟨(R u1 Z1663 1),Z5674,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2411 63),(R Z6772 u99 99),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3355,(R Z7513 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R Z784 u12 12),Z5027,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1857,(R Z5843 u117 117),Z1857,Z1857⟩,⟨Z2584,(R Z6856 u99 99),Z2584,Z2584⟩,⟨Z3644,(R Z7701 u31 31),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3880,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1082,Z5445,Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z6368 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2836 63),(R Z7065 u74 74),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4396,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1375,Z5575,Z1375,Z1375⟩,⟨(R u76 Z2281 76),Z6715,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7275 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z646,Z4927,Z646,Z646⟩,⟨(R Z1738 u38 38),Z5700,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2455,Z6792,Z2455,Z2455⟩,⟨Z3422,Z7583,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),Z5212,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z6004 u99 99),Z1897,Z1897⟩,⟨Z2634,Z6876,Z2634,Z2634⟩,⟨Z3696,Z7732,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7761 u28 28),(R u1 Z18 1)⟩,⟨Z917,Z5252,Z917,Z917⟩,⟨(R u102 Z1974 102),(R Z6108 u74 74),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u20 Z2676 20),(R Z6896 u74 74),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u102 Z288 102),Z4096,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1139 7),Z5481,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6472,Z2207,Z2207⟩,⟨(R u57 Z2935 57),(R (R (R Z7128 u28 28) u31 31) u74 74),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z509,Z4486,Z509,Z509⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5618 u96 96),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2345,(R (R Z6738 u28 28) u74 74),Z2345,Z2345⟩,⟨(R u126 Z3201 126),(R Z7368 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4972,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1789,Z5781,Z1789,Z1789⟩,⟨Z2497,(R Z6820 u31 31),Z2497,Z2497⟩,⟨Z3521,Z7609,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R Z7798 u99 99),(R u65 Z34 65)⟩,⟨(R u20 Z977 20),Z5287,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2013 71),Z6232,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6946,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4226,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5513 u96 96),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R Z2240 u99 99),(R (R Z6536 u28 28) u31 31),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u121 Z2960 121),(R Z7167 u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4600,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5643 u96 96) u117 117),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6755 u31 31),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3323,(R (R Z7444 u28 28) u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z748 71),Z4996,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z5817,Z1831,Z1831⟩,⟨(R u121 Z2535 121),(R Z6842 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R Z7657 u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1047,(R Z5427 u117 117),Z1047,Z1047⟩,⟨(R u57 Z2086 57),(R Z6312 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2790 62),(R (R Z6994 u28 28) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4344,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5552,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2269,(R Z6636 u99 99),Z2269,Z2269⟩,⟨(R u57 Z3033 57),Z7243,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,Z4666,Z615,Z615⟩,⟨(R u65 Z1694 65),Z5680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,Z6778,Z2423,Z2423⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z797 76),(R Z5032 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1861,(R Z5858 u117 117),Z1861,Z1861⟩,⟨Z2598,Z6861,Z2598,Z2598⟩,⟨Z3651,Z7708,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3884,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1100,Z5449,Z1100,Z1100⟩,⟨Z2151,Z6408,Z2151,Z2151⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7082 u74 74),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4422 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R Z5588 u96 96),Z1386,Z1386⟩,⟨Z2285,Z6720,Z2285,Z2285⟩,⟨Z3115,Z7288,Z3115,Z3115⟩⟩,⟨⟨Z651,(R Z4933 u117 117),Z651,Z651⟩,⟨(R u102 Z1744 102),Z5755,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2463,Z6800,Z2463,Z2463⟩,⟨Z3430,(R Z7589 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),(R Z5218 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1951 102),Z6016,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2646,Z6880,Z2646,Z2646⟩,⟨Z3716,(R (R Z7736 u28 28) u31 31),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R Z7766 u28 28),(R u65 Z22 65)⟩,⟨Z928,Z5269,Z928,Z928⟩,⟨(R u7 Z1981 7),Z6176,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2680,(R Z6900 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u102 Z292 102),(R Z4105 u117 117),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1182,Z5486,Z1182,Z1182⟩,⟨Z2212,(R Z6493 u28 28),Z2212,Z2212⟩,⟨(R u57 Z2940 57),(R (R Z7143 u31 31) u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4508,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1490,(R Z5623 u96 96),Z1490,Z1490⟩,⟨(R u62 Z2351 62),(R Z6742 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7412,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4979 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R Z5792 u117 117),Z1819,Z1819⟩,⟨Z2501,Z6826,Z2501,Z2501⟩,⟨Z3531,(R Z7614 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R Z7825 u99 99),(R u1 Z38 1)⟩,⟨(R u20 Z986 20),(R Z5294 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2030,Z6248,Z2030,Z2030⟩,⟨Z2723,Z6963,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z326 71),Z4246,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5519 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,(R Z6560 u28 28),Z2244,Z2244⟩,⟨(R (R u121 Z2964 121) u122 122),Z7191,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z592 76),Z4614,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5664,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6759,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3328,(R Z7459 u31 31),Z3328,Z3328⟩⟩,⟨⟨Z758,Z5013,Z758,Z758⟩,⟨Z1836,Z5823,Z1836,Z1836⟩,⟨(R u121 Z2548 121),(R Z6846 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R (R Z7688 u28 28) u31 31),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5434 u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2112 121),Z6328,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2825,(R Z7017 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4356 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1361,Z5560,Z1361,Z1361⟩,⟨Z2273,Z6660,Z2273,Z2273⟩,⟨(R u121 Z3048 121),(R (R Z7248 u28 28) u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,Z4688,Z625,Z625⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨Z2440,Z6782,Z2440,Z2440⟩,⟨Z3384,(R Z7529 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1866 u99 99),(R Z5960 u74 74),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R Z2611 u122 122),(R Z6866 u99 99),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3663,(R Z7716 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3923 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5465,Z1105,Z1105⟩,⟨Z2173,Z6420,Z2173,Z2173⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7092 u74 74),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4438 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z5592 u96 96),Z1391,Z1391⟩,⟨Z2289,(R Z6724 u99 99),Z2289,Z2289⟩,⟨(R Z3120 u122 122),(R Z7298 u31 31),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z655,Z4954,Z655,Z655⟩,⟨Z1752,Z5761,Z1752,Z1752⟩,⟨(R Z2477 u64 64),Z6807,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3446,(R Z7593 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),(R Z5231 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1955 102),Z6044,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2662 u99 99),(R Z6884 u74 74),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3729,(R (R Z7740 u28 28) u31 31),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R (R Z7779 u31 31) u99 99),(R u65 Z26 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5275,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1990 7),Z6192,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6922 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4114,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1193 20),Z5492,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2221,Z6504,Z2221,Z2221⟩,⟨(R u57 Z2947 57),(R (R Z7153 u74 74) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4570,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1498 u94 94),(R (R Z5628 u96 96) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2364 62),(R Z6746 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3302 126),Z7418,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4984 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z5798 u117 117),Z1823,Z1823⟩,⟨Z2505,(R Z6832 u99 99),Z2505,Z2505⟩,⟨Z3579,Z7625,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R Z7830 u99 99),(R u1 Z42 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5305,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u56 Z2047 56),(R Z6268 u99 99),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2740 u61 61),Z6968,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4322,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5526,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2250,(R Z6580 u31 31),Z2250,Z2250⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7210,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z4641,(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5668 u117 117),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2406,Z6764,Z2406,Z2406⟩,⟨Z3341,(R Z7494 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z779 u12 12),Z5021,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1842,Z5830,Z1842,Z1842⟩,⟨Z2566,(R Z6852 u31 31),Z2566,Z2566⟩,⟨Z3633,(R Z7693 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1078,(R Z5438 u96 96),Z1078,Z1078⟩,⟨(R u121 Z2121 121),Z6352,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7048 u74 74),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4374,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1368,Z5567,Z1368,Z1368⟩,⟨(R u76 Z2277 76),Z6688,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3071,(R Z7263 u31 31),Z3071,Z3071⟩⟩,⟨⟨Z635,(R Z4713 u117 117),Z635,Z635⟩,⟨Z1732,Z5693,Z1732,Z1732⟩,⟨(R Z2451 u127 127),Z6787,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3412,(R Z7571 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z823 1),Z5049,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨Z2620,Z6870,Z2620,Z2620⟩,⟨Z3689,Z7724,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4062,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z5469 u117 117),Z1115,Z1115⟩,⟨(R (R Z2187 u74 74) u122 122),Z6436,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u56 Z2888 56),(R (R Z7100 u74 74) u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4448 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),(R Z5608 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2310,Z6728,Z2310,Z2310⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7325 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z664,Z4959,Z664,Z664⟩,⟨(R u102 Z1757 102),Z5766,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2485,(R Z6811 u99 99),Z2485,Z2485⟩,⟨Z3471,(R (R Z7598 u31 31) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u90 Z895 90),(R Z5238 u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u102 Z1963 102),Z6056,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2666,(R Z6888 u74 74),Z2666,Z2666⟩,⟨Z3739,(R (R Z7749 u28 28) u99 99),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32384 ok32384)
