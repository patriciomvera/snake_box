import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s40488 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2007229) (lf 7674755351953225105444) (lf 90117)) (node (lf 10805829787) (lf 1035953267681312868) (lf 10805829787) (lf 10805829787)) (node (lf 12953526453) (lf 9150566961834990714964) (lf 12953526453) (lf 12953526453)) (node (lf 6107619411) (lf 7674512144379207122956) (lf 6107619411) (lf 6107619411))) (node (node (lf 1400971) (lf 3227943) (lf 972881985465417790) (lf 1400971)) (node (lf 12148121765) (lf 9150422824656682041388) (lf 12148121765) (lf 12148121765)) (node (lf 864796144030826654) (lf 1103489671851704356) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 990912328639266970) (lf 972854492306014220) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 14027071633) (lf 1116978477548142599) (lf 999917871512141912) (lf 14027071633)) (node (lf 97318390292621) (lf 8486340043499488362550) (lf 97318390292621) (lf 97318390292621)) (node (lf 954875284410613892) (lf 693635708220506120) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 134155788370084) (lf 720658410730946582) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 101165808402580) (lf 1080966172666970123) (lf 101165808402580) (lf 101165808402580)) (node (lf 3691405347) (lf 954868679756546112) (lf 3691405347) (lf 3691405347)) (node (lf 44535388921925) (lf 909820588183601160) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789796432) (lf 7674755346455666966554) (lf 62129789796432) (lf 62129789796432)))) (node (node (node (lf 1138823) (lf 3195139) (lf 891803992664358950) (lf 1138823)) (node (lf 1297071879269629980) (lf 9150359765465805717532) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 32438948806682) (lf 8855464095949909688410) (lf 32438948806682) (lf 32438948806682)) (node (lf 48384216432660) (lf 6493974566855176880140) (lf 48384216432660) (lf 48384216432660))) (node (node (lf 112711552835717) (lf 3350935) (lf 1071967774337515594) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 8486529189186280128556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744801) (lf 1103490772168654896) (lf 141300197744801) (lf 141300197744801)) (node (lf 6376054815) (lf 7305631310497920057364) (lf 6376054815) (lf 6376054815))) (node (node (lf 14161240211) (lf 1116987274648551468) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 1035927976699035702) (lf 7449485359) (lf 7449485359)) (node (lf 98530627489893313900199942) (lf 101165136265224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 8191246163922941165590) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 102815008792731) (lf 116557292929096) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996995749) (lf 8412697187890150195264) (lf 103915996995749) (lf 103915996995749)) (node (lf 936861435992506508) (lf 122058139484168) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 7305703374689027883040) (lf 811091) (lf 811091)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 7453376411968333201450) (lf 1409392645)) (node (lf 1319057) (lf 9150422815860589019164) (lf 1319057) (lf 1319057)) (node (lf 12685107373) (lf 16443179016) (lf 12685107373) (lf 12685107373)) (node (lf 65427317907527) (lf 7305658327697637818380) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 647215) (lf 3277145) (lf 909831585313407038) (lf 647215)) (node (lf 11812520100) (lf 8043645206227906461748) (lf 11812520100) (lf 11812520100)) (node (lf 6644342851) (lf 1103496271069052996) (lf 6644342851) (lf 6644342851)) (node (lf 14564335777) (lf 101165002719252) (lf 14564335777) (lf 14564335777))) (node (node (lf 117110136283283) (lf 1116991671687872523) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 8412697182392592056374) (lf 16040583343) (lf 16040583343)) (node (lf 44535120453641) (lf 936833390257324040) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454227529) (lf 7231862351899992031258) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 18143888187405) (lf 136348770959432) (lf 18143888187405) (lf 18143888187405)) (node (lf 531458844581576742) (lf 1080980466318344264) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14027448523) (lf 1071964470836232200) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 7453367399271520305184) (lf 2007269) (lf 2007269)))) (node (node (node (lf 581639) (lf 3326231) (lf 7305793455477668479024) (lf 581639)) (node (lf 1351717) (lf 1026906483659030556) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 1103503963892465676) (lf 4362592287) (lf 4362592287)) (node (lf 1794139) (lf 999900281742016524) (lf 1794139) (lf 1794139))) (node (node (lf 7600842271574581133446) (lf 9060401163) (lf 972885278631592004) (lf 7600842271574581133446)) (node (lf 12550774955) (lf 1080962874132316212) (lf 12550774955) (lf 12550774955)) (node (lf 46734412128323) (lf 675616911396012040) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 7969903248337021779988) (lf 15369789635) (lf 15369789635))) (node (node (lf 84023517546408279781031942) (lf 1035927978913873974) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 1026922976333332538) (lf 11879686289) (lf 11879686289)) (node (lf 50033081294923) (lf 891802890870751240) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 909828290133966874) (lf 7584211023) (lf 7584211023))) (node (node (lf 8117288054694580748428) (lf 1117009265149542484) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 135801968320663) (lf 8855392030659290234956) (lf 135801968320663) (lf 135801968320663)) (node (lf 101553901283135817486237712) (lf 118754235842568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 7305676355290286866468) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 155659) (lf 7919747166) (lf 972867686445547556) (lf 155659)) (node (lf 10671579287) (lf 1080989262411497483) (lf 10671579287) (lf 10671579287)) (node (lf 16711622837) (lf 8855473099850629562452) (lf 16711622837) (lf 16711622837)) (node (lf 14295916739) (lf 8781316788803793485836) (lf 14295916739) (lf 14295916739))) (node (node (lf 42334217805837) (lf 3162411) (lf 936856486981271620) (lf 42334217805837)) (node (lf 15369412773) (lf 94563771940908) (lf 15369412773) (lf 15369412773)) (node (lf 4362584112) (lf 1103503965503078436) (lf 4362584112) (lf 4362584112)) (node (lf 14832853197) (lf 7453160227091591118868) (lf 14832853197) (lf 14832853197))) (node (node (lf 1543675923) (lf 810742494416699403) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 7822284278442500816950) (lf 97318390243469) (lf 97318390243469)) (node (lf 1026937276964839556) (lf 882786895388639240) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731273482279) (lf 7453250300183650320406) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 118759605141654) (lf 105562176553024) (lf 118759605141654) (lf 118759605141654)) (node (lf 12148170899) (lf 1035933474257174592) (lf 12148170899) (lf 12148170899)) (node (lf 43985633099844) (lf 855780690384781320) (lf 43985633099844) (lf 43985633099844)) (node (lf 141303419363537) (lf 8781559990880253329434) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1204363) (lf 3293443) (lf 909818391173873702) (lf 1204363)) (node (lf 10805829789) (lf 8486313007608072929308) (lf 10805829789) (lf 10805829789)) (node (lf 103916399583387) (lf 8855473108646722584676) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510330671253) (lf 7305631306099873546252) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 7527046280383705464964) (lf 3227975) (lf 118759604682840) (lf 7527046280383705464964)) (node (lf 12282355879) (lf 9150666019036560490540) (lf 12282355879) (lf 12282355879)) (node (lf 106115288670369) (lf 1103512762401538096) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610177917086) (lf 7453223277486374420500) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 46731190509587) (lf 837768490630152203) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 8412634131997808754742) (lf 4228243495) (lf 4228243495)) (node (lf 127007486173379) (lf 936831191234035720) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720846502) (lf 8781559988681230073878) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 120407194820755) (lf 125351037042695) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 8855464081656258527296) (lf 101716973625493) (lf 101716973625493)) (node (lf 1695823) (lf 891817184522125320) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 882806692772347936) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 7674755355251759988778) (lf 4630814725)) (node (lf 2617548835) (lf 954848888547246108) (lf 2617548835) (lf 2617548835)) (node (lf 12953559197) (lf 134703730999304) (lf 12953559197) (lf 12953559197)) (node (lf 4353854988144777773126) (lf 7010528436916257636364) (lf 4353854988144777773126) (lf 4353854988144777773126))) (node (node (lf 1302673) (lf 3309929) (lf 7453376426261984362564) (lf 1302673)) (node (lf 1400875) (lf 954862082686779444) (lf 1400875) (lf 1400875)) (node (lf 13624713411) (lf 1103512763743715396) (lf 13624713411) (lf 13624713411)) (node (lf 999920078052524192) (lf 855765300040679444) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 12147925125) (lf 864791188308672523) (lf 12147925125) (lf 12147925125)) (node (lf 35737416605713) (lf 8855464076158700388406) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933703852101) (lf 765699900402040840) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040878283) (lf 828753601236353050) (lf 16040878283) (lf 16040878283))) (node (node (lf 17594132365324) (lf 1026932874287022156) (lf 17594132365324) (lf 17594132365324)) (node (lf 101717107957927) (lf 131948912230472) (lf 101717107957927) (lf 101717107957927)) (node (lf 13893198023) (lf 999907975236206600) (lf 13893198023) (lf 13893198023)) (node (lf 991351) (lf 7674737335355692335136) (lf 991351) (lf 991351)))) (node (node (node (lf 1188959098322862084) (lf 3277083) (lf 7969885249331675054128) (lf 1188959098322862084)) (node (lf 29140078338053) (lf 8855464061865049227292) (lf 29140078338053) (lf 29140078338053)) (node (lf 96111964126363120197550110) (lf 134700107366420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 51683154083866) (lf 7453340366678639755276) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 3288473613) (lf 819740903416971292) (lf 909835983359918150) (lf 3288473613)) (node (lf 6862972516324592599178) (lf 8855419039062914973748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 55531042054213) (lf 765688905285599240) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 7969930269934786052116) (lf 15504007331) (lf 15504007331))) (node (node (lf 100615985488019) (lf 1080963973643681803) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833297) (lf 7822338323837052616762) (lf 132503030833297) (lf 132503030833297)) (node (lf 12175256455500821782538) (lf 765703198936973320) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175194343) (lf 7231979445490303877146) (lf 16175194343) (lf 16175194343))) (node (node (lf 8117414157133615890572) (lf 126452897726550) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9076626847213796245654) (lf 8412697194487219961932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027448525) (lf 5534689831825006821388) (lf 14027448525) (lf 14027448525)) (node (lf 8121139304) (lf 7305703376888051138596) (lf 8121139304) (lf 8121139304))))) (node (node (node (node (lf 548883) (lf 17249018097) (lf 909828290939273254) (lf 548883)) (node (lf 14966579351) (lf 1117018059967332363) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 1035947767908483158) (lf 16711688377) (lf 16711688377)) (node (lf 981901281160872082) (lf 675616916899020812) (lf 981901281160872082) (lf 981901281160872082))) (node (node (lf 81000834017453136196747268) (lf 3309867) (lf 936857586492899398) (lf 81000834017453136196747268)) (node (lf 125905692565637) (lf 1116987273641525292) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421881) (lf 134701315325990) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810589) (lf 7231817312605183361044) (lf 1810589) (lf 1810589))) (node (node (lf 10134659219) (lf 837764098019508268) (lf 10134659219) (lf 10134659219)) (node (lf 792728653582860428) (lf 8486367065097252634678) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 56629748359235) (lf 972858889278226440) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808365607) (lf 101165136936982) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 50031738724379) (lf 1035933474257109003) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 8412634137495366893632) (lf 12550824099) (lf 12550824099)) (node (lf 114912724082829) (lf 936845484885409800) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753663541456) (lf 7453223284083444187168) (lf 140753663541456) (lf 140753663541456)))) (node (node (node (lf 1597587) (lf 3178761) (lf 7010555475006696325162) (lf 1597587)) (node (lf 1319071) (lf 819740898920677404) (lf 1319071) (lf 1319071)) (node (lf 102816351084699) (lf 134699569741832) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003002017000365523092) (lf 720652913172807692) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 253969) (lf 3162443) (lf 7969876249829001691198) (lf 253969)) (node (lf 127005875364007) (lf 8486322028001467220020) (lf 127005875364007) (lf 127005875364007)) (node (lf 9445602264933595545776) (lf 134703731900490) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248805081) (lf 7453250299084138692628) (lf 17248805081) (lf 17248805081))) (node (node (lf 46732801122309) (lf 1026919677798285323) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702695) (lf 954863182332723254) (lf 11879702695) (lf 11879702695)) (node (lf 126457663250566) (lf 1071939182068416520) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076870067985174806694) (lf 828750302701420570) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 8043492070650799079562) (lf 126452897726536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9002839869819446395028) (lf 112155958018120) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7449747535) (lf 104460584468488) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 972878685319921696) (lf 2023651) (lf 2023651)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 8781559999676346351658) (lf 11074183301)) (node (lf 11208532131) (lf 1080949679992668188) (lf 11208532131) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 16442523656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66526426882133) (lf 7010555458514021908492) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1433739) (lf 3309935) (lf 891820485338775620) (lf 1433739)) (node (lf 10994466657705893576714) (lf 1080962874132201524) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14161600707) (lf 134703462809670) (lf 14161600707) (lf 14161600707)) (node (lf 1153042465383121056) (lf 7969876226739257507860) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 117108525670533) (lf 918834388870463542) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795126800) (lf 864793387868880954) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933166948361) (lf 882793492458504200) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973761226) (lf 828755800259641370) (lf 15973761226) (lf 15973761226))) (node (node (lf 103914386186389) (lf 116557292945492) (lf 103914386186389) (lf 103914386186389)) (node (lf 101717107859607) (lf 1035953265466703944) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040714439) (lf 972888576092618760) (lf 16040714439) (lf 16040714439)) (node (lf 974951) (lf 7969903254934091546656) (lf 974951) (lf 974951)))) (node (node (node (lf 1188989885118226438) (lf 3211553) (lf 8191264192615101841456) (lf 1188989885118226438)) (node (lf 10773132750418740527108) (lf 9150666010240467468316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691372719) (lf 1103489671180615706) (lf 106115691372719) (lf 106115691372719)) (node (lf 121510733373595) (lf 7453376395475658784780) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 5435957257) (lf 954848892238331932) (lf 972886378143219782) (lf 5435957257)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289283) (lf 891789696731021320) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139264581) (lf 828747003898052630) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 14563860629) (lf 864793387331960843) (lf 14563860629) (lf 14563860629)) (node (lf 132504104607889) (lf 8412670162993851039802) (lf 132504104607889) (lf 132504104607889)) (node (lf 120410282221763) (lf 891803990382395400) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 7305793443383040573466) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228128799) (lf 136348502523990) (lf 4228128799) (lf 4228128799)) (node (lf 12416639157) (lf 9150611993433217990732) (lf 12416639157) (lf 12416639157)) (node (lf 14027432081) (lf 6124985642184786214924) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315284664) (lf 101166076461092) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 1138821) (lf 17248952513) (lf 7453367402570055188518) (lf 1138821)) (node (lf 35736342749213) (lf 1117019160754192486) (lf 35736342749213) (lf 35736342749213)) (node (lf 32439015923739) (lf 1117018059967332438) (lf 32439015923739) (lf 32439015923739)) (node (lf 48933972254741) (lf 7231817308207136849932) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 112710479126669) (lf 3260721) (lf 936859785516154954) (lf 112710479126669)) (node (lf 10846928735012479320070) (lf 9150539918246993887276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115691389089) (lf 1103496269324222506) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 693635713455046676) (lf 1826911) (lf 1826911))) (node (node (lf 10403111059) (lf 94567328825388) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 954863182198407222) (lf 1433647) (lf 1433647)) (node (lf 47834057990211) (lf 720658405899026440) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407143526599) (lf 882787997316579350) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 85232590831888008332066826) (lf 1116998269764829248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3557179428) (lf 8855392024062220468288) (lf 3557179428) (lf 3557179428)) (node (lf 114912724033677) (lf 108863999754248) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753663295664) (lf 747685506053357600) (lf 140753663295664) (lf 140753663295664)))) (node (node (node (lf 872488965) (lf 3293449) (lf 909828291207708714) (lf 872488965)) (node (lf 106113677893777) (lf 8412535038512355262492) (lf 106113677893777) (lf 106113677893777)) (node (lf 846779546229620890) (lf 134701180551176) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232775720983) (lf 7305649320498383061004) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 385035) (lf 3342667) (lf 7969885257028256448574) (lf 385035)) (node (lf 12416589991) (lf 8043618184630142189620) (lf 12416589991) (lf 12416589991)) (node (lf 9445602263833815416992) (lf 1103492972131467326) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17248805025) (lf 792714905257377812) (lf 17248805025) (lf 17248805025))) (node (node (lf 12147925139) (lf 1080962874132037639) (lf 12147925139) (lf 12147925139)) (node (lf 12819226795) (lf 9150539923744552026166) (lf 12819226795) (lf 12819226795)) (node (lf 57729259987013) (lf 101165404733448) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 7453205266386399789082) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1286173) (lf 131950724382792) (lf 1286173) (lf 1286173)) (node (lf 30239992635415) (lf 1117004865827602504) (lf 30239992635415) (lf 30239992635415)) (node (lf 6375989319) (lf 936856480001851400) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 7305766425083811184672) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1105927) (lf 3211543) (lf 972878686393663536) (lf 1105927)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 4362592315) (lf 1103489670241091596) (lf 4362592315) (lf 4362592315)) (node (lf 16711885013) (lf 855785093665898508) (lf 16711885013) (lf 16711885013))) (node (node (lf 1695879) (lf 3219847) (lf 7969930296323065118788) (lf 1695879)) (node (lf 102816082665643) (lf 954862082821095476) (lf 102816082665643) (lf 102816082665643)) (node (lf 8338874188302428700867) (lf 134704670769240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806307) (lf 7969885233938512265236) (lf 6778806307) (lf 6778806307))) (node (node (lf 1237015) (lf 100064886964278) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 9150449853951027707962) (lf 12953460911) (lf 12953460911)) (node (lf 57729796874249) (lf 972865486348091400) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857051963562) (lf 7010555466210603302938) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 121506840682637) (lf 1035944469373550603) (lf 121506840682637) (lf 121506840682637)) (node (lf 100617327796375) (lf 1117019159478976584) (lf 100617327796375) (lf 100617327796375)) (node (lf 62127843434569) (lf 972891874627551240) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 936836690403262496) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 352267) (lf 3195173) (lf 972874283515314224) (lf 352267)) (node (lf 12148056227) (lf 819749695013699628) (lf 12148056227) (lf 12148056227)) (node (lf 7084410014100092207262) (lf 1103489671583268896) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 120410684874907) (lf 8781541968785162420236) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 10805715085) (lf 1026906486276390940) (lf 936859780147445834) (lf 10805715085)) (node (lf 24741830492172) (lf 837769591081353270) (lf 24741830492172) (lf 24741830492172)) (node (lf 117111747289221) (lf 999876089398525960) (lf 117111747289221) (lf 117111747289221)) (node (lf 57181383442468) (lf 8191048005539336503318) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 12416458901) (lf 1026922976333217803) (lf 12416458901) (lf 12416458901)) (node (lf 3959857203) (lf 9150566947541339553850) (lf 3959857203) (lf 3959857203)) (node (lf 14698537163) (lf 91266444738568) (lf 14698537163) (lf 14698537163)) (node (lf 62129856913489) (lf 7453376403172240179226) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6375596059) (lf 1035947767908483083) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184567) (lf 1026937269984608340) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728595) (lf 7010429357724455305228) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 7453376408669798318116) (lf 2105589) (lf 2105589)))))) (node (node (node (node (node (lf 155653) (lf 1810621) (lf 7969903257133114802212) (lf 155653)) (node (lf 10805829783) (lf 1035953265466703883) (lf 10805829783) (lf 10805829783)) (node (lf 12953526453) (lf 8486529211176512684116) (lf 12953526453) (lf 12953526453)) (node (lf 5839151171) (lf 7969660049559096819724) (lf 5839151171) (lf 5839151171))) (node (node (lf 1663115) (lf 3260711) (lf 104465953521726) (lf 1663115)) (node (lf 11611185285) (lf 9150449846254446313516) (lf 11611185285) (lf 11611185285)) (node (lf 860289795624386718) (lf 1103490771363348516) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 999919527894007962) (lf 999876090070286348) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 1071975465952804952) (lf 14027202705)) (node (lf 103915460059301) (lf 8855274924974350483510) (lf 103915460059301) (lf 103915460059301)) (node (lf 1026932878448541828) (lf 720657306387382280) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099004218327990436) (lf 8781370837496880168982) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 118757994446996) (lf 1080966174479351866) (lf 118757994446996) (lf 118757994446996)) (node (lf 12282405043) (lf 105558888218688) (lf 12282405043) (lf 12282405043)) (node (lf 44535388921869) (lf 936842186350477320) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129789796400) (lf 7969903251635556663322) (lf 62129789796400) (lf 62129789796400)))) (node (node (node (lf 1204359) (lf 3227907) (lf 7674755353052736733222) (lf 1204359)) (node (lf 10625612834976808796176) (lf 7084360458003596869660) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105016045559979) (lf 9150612001129799385178) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311307530437) (lf 828750301761896460) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 112711552966797) (lf 3195205) (lf 972891881070067792) (lf 112711552966797)) (node (lf 11745419427) (lf 8855464070661142249516) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 1103496269726875696) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913148743045081579550) (lf 7453205263087864905748) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7748434236364146507923) (lf 1116987273641295883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 1080963973643829302) (lf 3154468903) (lf 3154468903)) (node (lf 98531217785703672605851654) (lf 882787994900283400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 891795196571336726) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 102814874558611) (lf 9060401224) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 8855419045659984740416) (lf 103915996995733) (lf 103915996995733)) (node (lf 990906280989769868) (lf 12348882952) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 811059) (lf 7453277327278972731424) (lf 811059) (lf 811059)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 7674737340853250474026) (lf 2483134469)) (node (lf 1581217) (lf 864776895194464284) (lf 1581217) (lf 1581217)) (node (lf 12685107357) (lf 134702925594632) (lf 12685107357) (lf 12685107357)) (node (lf 52232641372183) (lf 7453232280287582666764) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 81605370723245044590002182) (lf 3277151) (lf 936853183077679166) (lf 81605370723245044590002182)) (node (lf 12349391012) (lf 8412580087702768582708) (lf 12349391012) (lf 12349391012)) (node (lf 5033746499) (lf 1103500669115629636) (lf 5033746499) (lf 5033746499)) (node (lf 17248755873) (lf 7231979442191768993812) (lf 17248755873) (lf 17248755873))) (node (node (lf 10537312389) (lf 1116991672963498036) (lf 10537312389) (lf 10537312389)) (node (lf 8781505959783715651750) (lf 8855419040162426601526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57730333745223) (lf 972862187813158920) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 7305649328194964455450) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 17594132414484) (lf 954875280248963148) (lf 17594132414484) (lf 17594132414484)) (node (lf 531458844581576726) (lf 1117009263874179144) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14027448519) (lf 909835981346619400) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 7674728328156437577760) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1237127) (lf 3162395) (lf 7453367408067613327408) (lf 1237127)) (node (lf 29140078338083) (lf 1116978477548617756) (lf 29140078338083) (lf 29140078338083)) (node (lf 34638576148527) (lf 134699570495500) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 101164465848332) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1187857) (lf 126452897726475) (lf 999906876395864132) (lf 1187857)) (node (lf 11745452195) (lf 1116991671688151092) (lf 11745452195) (lf 11745452195)) (node (lf 55531042021443) (lf 693631310173929480) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 8191264177221939052564) (lf 15369789603) (lf 15369789603))) (node (node (lf 10671546515) (lf 1035927976698888203) (lf 10671546515) (lf 10671546515)) (node (lf 16174686381) (lf 1035930175722291258) (lf 16174686381) (lf 16174686381)) (node (lf 50032947060803) (lf 909817289648668680) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927759) (lf 972878684917268506) (lf 7449927759) (lf 7449927759))) (node (node (lf 8117414157133615939732) (lf 119855827861590) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7010591510958326464662) (lf 9150539935839179931724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12396716465226540220432) (lf 1071975465952673800) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 136356019617974) (lf 7453250307880231714852) (lf 136356019617974) (lf 136356019617974))))) (node (node (node (node (lf 286731) (lf 7919747134) (lf 7453250308979743342630) (lf 286731)) (node (lf 12819095707) (lf 1080989264223535204) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 9150621005030519259220) (lf 16711622837) (lf 16711622837)) (node (lf 14295916691) (lf 5682272791614206427148) (lf 14295916691) (lf 14295916691))) (node (node (lf 80999653353768227677749252) (lf 3195179) (lf 972885284000301124) (lf 80999653353768227677749252)) (node (lf 15369281669) (lf 1026915279751938092) (lf 15369281669) (lf 15369281669)) (node (lf 4362584096) (lf 134701181108260) (lf 4362584096) (lf 4362584096)) (node (lf 14832853149) (lf 675621314945531924) (lf 14832853149) (lf 14832853149))) (node (node (lf 1812111379) (lf 819749699241558060) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511117) (lf 864791189785149494) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 891794094777597960) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 7453277321781414592534) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 118759605141652) (lf 105562176667712) (lf 118759605141652) (lf 118759605141652)) (node (lf 12550856883) (lf 1080969471201968192) (lf 12550856883) (lf 12550856883)) (node (lf 42336164282380) (lf 882802288551657480) (lf 42336164282380) (lf 42336164282380)) (node (lf 141303419363505) (lf 936833391868379162) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8781559997477323096102) (lf 1335435)) (node (lf 106113677910173) (lf 8855247889082935050268) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911276715) (lf 9150621013826612281444) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003002018649834406084) (lf 7453205258689818394636) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 7527046286980976582794) (lf 3260743) (lf 7305793463174249873470) (lf 7527046286980976582794)) (node (lf 15503581351) (lf 819754093060210740) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 134702926594110) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967087321) (lf 7305658332095684329492) (lf 14967087321) (lf 14967087321))) (node (node (lf 29139004465157) (lf 864790088797028363) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449468967) (lf 8486421108292781178934) (lf 7449468967) (lf 7449468967)) (node (lf 113263053914246) (lf 972859988789870600) (lf 113263053914246) (lf 113263053914246)) (node (lf 1071983720075411622) (lf 936831192845123606) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 120409073901723) (lf 125353386082376) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 9150611986836148224064) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465227) (lf 909831583300042760) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 891813892027105312) (lf 2007267) (lf 2007267)))) (node (node (node (lf 10000375941) (lf 3260687) (lf 7969903260431649685546) (lf 10000375941)) (node (lf 2885984291) (lf 85767678918684) (lf 2885984291) (lf 2885984291)) (node (lf 12685058221) (lf 134704133701640) (lf 12685058221) (lf 12685058221)) (node (lf 4353854987594686316566) (lf 7305676342096147333132) (lf 4353854987594686316566) (lf 4353854987594686316566))) (node (node (lf 1433745) (lf 3162479) (lf 7674737355146901635140) (lf 1433745)) (node (lf 32438747504683) (lf 98961818452020) (lf 32438747504683) (lf 32438747504683)) (node (lf 14161584323) (lf 1103496271203270726) (lf 14161584323) (lf 14161584323)) (node (lf 1153043565163249824) (lf 7305793440084505690132) (lf 1153043565163249824) (lf 1153043565163249824))) (node (node (lf 14295408773) (lf 100064618414134) (lf 14295408773) (lf 14295408773)) (node (lf 62126769446957) (lf 9150611981338590085174) (lf 62126769446957) (lf 62126769446957)) (node (lf 57729796874309) (lf 792721498568917000) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040878251) (lf 7010510430214329516058) (lf 16040878251) (lf 16040878251))) (node (node (lf 88521223397525) (lf 1035940073541779532) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015777091751) (lf 136347495612488) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966972619) (lf 108858631045128) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7969885240535582031904) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 9740205138888510980100) (lf 3293467) (lf 891809490222497840) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 9150611967044938924060) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691405495) (lf 1103489670912180246) (lf 106115691405495) (lf 106115691405495)) (node (lf 50033282596890) (lf 855760901994168332) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 5435957261) (lf 864776894657298443) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 1417261) (lf 9150566944242804670516) (lf 1417261) (lf 1417261)) (node (lf 55531042086981) (lf 792710503452475400) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 936830093333495828) (lf 1859779) (lf 1859779))) (node (node (lf 819742003734659206) (lf 1116992772206690358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953460881) (lf 9150503897146556252218) (lf 12953460881) (lf 12953460881)) (node (lf 12175256455500754599946) (lf 792724797103849480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 7305766421785276301338) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302559) (lf 126450683002891) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651826838) (lf 9150566957436944203852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178595533) (lf 5682263784414951669772) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121139288) (lf 792723701350400036) (lf 8121139288) (lf 8121139288))))) (node (node (node (node (lf 548899) (lf 2105593) (lf 101166210678822) (lf 548899)) (node (lf 14966841503) (lf 1117018061242564708) (lf 14966841503) (lf 14966841503)) (node (lf 2039993) (lf 1117012562409111638) (lf 2039993) (lf 2039993)) (node (lf 1744981) (lf 6272586616372495335436) (lf 1744981) (lf 1744981))) (node (node (lf 95117487743109) (lf 3178801) (lf 972886383511928902) (lf 95117487743109)) (node (lf 8412526040113556504708) (lf 918828887755554860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 1103489672254357546) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832804045) (lf 7305604288900155785236) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403094675) (lf 864785690750451723) (lf 10403094675) (lf 10403094675)) (node (lf 846773498580123788) (lf 8855301946572114755638) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 47834058006599) (lf 999880487445102600) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 7453340372176197894166) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 32437673615379) (lf 1035933476740448320) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824083) (lf 9150503900445091135552) (lf 12550824083) (lf 12550824083)) (node (lf 112713566560397) (lf 972874282441244680) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753663541424) (lf 738678306798600224) (lf 140753663541424) (lf 140753663541424)))) (node (node (node (lf 1597603) (lf 3211529) (lf 7305703380186586021930) (lf 1597603)) (node (lf 12953329823) (lf 7822239228152575868956) (lf 12953329823) (lf 12953329823)) (node (lf 855787295844221098) (lf 134700106678280) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9003002018649834291348) (lf 828752500785184780) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 385041) (lf 3195211) (lf 882809987549134910) (lf 385041)) (node (lf 8486322024707295297670) (lf 8855256909476329340980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595545760) (lf 134704134553680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14967054497) (lf 828759098391920660) (lf 14967054497) (lf 14967054497))) (node (node (lf 10182836931262867980292) (lf 1035926877187244039) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819243183) (lf 8043735279319965663286) (lf 12819243183) (lf 12819243183)) (node (lf 1035941177349128326) (lf 720660604922314760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243941) (lf 7010483408616565243930) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 8043618172539944263818) (lf 126450682888203) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9002857884217955877012) (lf 1026932871938015304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5302214727) (lf 1071961172301299720) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 999900283084193824) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 936842187961401386) (lf 13221666949)) (node (lf 11476967587) (lf 1116978477548503068) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 134706147213320) (lf 1564735) (lf 1564735)) (node (lf 66526426882121) (lf 7305703363693911605260) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1695883) (lf 3342703) (lf 7674755369545411149892) (lf 1695883)) (node (lf 10994520702001000833034) (lf 1116991671688036404) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15235342531) (lf 134703731245130) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 882786897804951572) (lf 1859683) (lf 1859683))) (node (node (lf 117110136348821) (lf 954863182198259723) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333678096) (lf 7822284280641524072506) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 57729259970569) (lf 891800691847462920) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973761194) (lf 7305676349792728727578) (lf 15973761194) (lf 15973761194))) (node (node (lf 103914386186381) (lf 981901276328181844) (lf 103914386186381) (lf 103914386186381)) (node (lf 135802102669479) (lf 1080989262411497544) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040845519) (lf 999910174259494920) (lf 16040845519) (lf 16040845519)) (node (lf 974935) (lf 8191264183819008819232) (lf 974935) (lf 974935)))) (node (node (node (lf 1138699) (lf 3244321) (lf 909823888732012592) (lf 1138699)) (node (lf 10773348923200854310916) (lf 810742495758942252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691372703) (lf 1103490770692259866) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066955) (lf 7674737324360576057356) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 3288604689) (lf 85770967367708) (lf 8781623065464292442182) (lf 3288604689)) (node (lf 26941055082509) (lf 8855473082258443518004) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840311491) (lf 909804095508938760) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139264549) (lf 7010456384819777716246) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 12416458903) (lf 864793392365174842) (lf 12416458903) (lf 12416458903)) (node (lf 8855301943827497320592) (lf 9150539925943575281722) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13758980291) (lf 909818389160312840) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 7453367395972985421850) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375612447) (lf 136347495612427) (lf 6375612447) (lf 6375612447)) (node (lf 12416639157) (lf 8855473095452583051340) (lf 12416639157) (lf 12416639157)) (node (lf 132505178579089) (lf 6272559594774731063308) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445854497302812229816) (lf 7453340379872779288612) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 1204357) (lf 2105537) (lf 7453376409769309945894) (lf 1204357)) (node (lf 35736342732817) (lf 1117024657037197319) (lf 35736342732817) (lf 35736342732817)) (node (lf 34088820293674) (lf 1117019159478976598) (lf 34088820293674) (lf 34088820293674)) (node (lf 48384216547396) (lf 7305604284502109274124) (lf 48384216547396) (lf 48384216547396))) (node (node (lf 112711552868493) (lf 3309873) (lf 972888582535184458) (lf 112711552868493)) (node (lf 10847144907794593103878) (lf 1116987273641639980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197744825) (lf 134701583761450) (lf 141300197744825) (lf 141300197744825)) (node (lf 52232909938767) (lf 828750302298767380) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 12013723795) (lf 1026915279751708683) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 100061330079798) (lf 3288719403) (lf 3288719403)) (node (lf 56630151012419) (lf 738672804676943880) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143526567) (lf 7453376400973216923670) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 85232590957988797898440714) (lf 1116998268757737483) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3557179412) (lf 9150539929242110165056) (lf 3557179412) (lf 3557179412)) (node (lf 121510062301325) (lf 111063023042568) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 7305676353091263610912) (lf 974947) (lf 974947)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 101166479114282) (lf 1409359877)) (node (lf 10805813393) (lf 8486322014807327686684) (lf 10805813393) (lf 10805813393)) (node (lf 855786745484361882) (lf 134701314785288) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 48934106488855) (lf 7453223273088327909388) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 647179) (lf 3178833) (lf 891817186803892286) (lf 647179)) (node (lf 12416589989) (lf 9150422829054728552500) (lf 12416589989) (lf 12416589989)) (node (lf 1597507) (lf 134702925938750) (lf 1597507) (lf 1597507)) (node (lf 14832836817) (lf 891813891221798932) (lf 14832836817) (lf 14832836817))) (node (node (lf 14295408787) (lf 1080962874132037643) (lf 14295408787) (lf 14295408787)) (node (lf 16040452267) (lf 1026920777310191670) (lf 16040452267) (lf 16040452267)) (node (lf 40136939708425) (lf 855768595756695560) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243913) (lf 7969714100451206758426) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 18143888236565) (lf 136347495497735) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638307581975) (lf 116554004594760) (lf 34638307581975) (lf 34638307581975)) (node (lf 7449731143) (lf 972885277557686280) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 7453340377673756033056) (lf 1728691) (lf 1728691)))) (node (node (node (lf 73735) (lf 3227927) (lf 7305766433879904206896) (lf 73735)) (node (lf 12013887651) (lf 8412670146501176623132) (lf 12013887651) (lf 12013887651)) (node (lf 35738356211759) (lf 1103490769752735756) (lf 35738356211759) (lf 35738356211759)) (node (lf 1777877) (lf 891813890684928012) (lf 1777877) (lf 1777877))) (node (node (lf 1433759) (lf 100064886702087) (lf 8191291225207982391364) (lf 1433759)) (node (lf 11745468587) (lf 8855392017465150701620) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 134705073422430) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 8191246162823429537812) (lf 6913024067) (lf 6913024067))) (node (node (lf 10256632915856606773254) (lf 981884783653765174) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174686383) (lf 954865381221662778) (lf 16174686383) (lf 16174686383)) (node (lf 57730333745161) (lf 999887084514967560) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 7453277323980437848090) (lf 1957999) (lf 1957999))) (node (node (lf 103914386137229) (lf 1080980466318344203) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015642742935) (lf 1117024657037197384) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843418185) (lf 999913472794427400) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 972865487422292000) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 614411) (lf 3227941) (lf 882809992917844030) (lf 614411)) (node (lf 15369281699) (lf 8412535047308448284716) (lf 15369281699) (lf 15369281699)) (node (lf 864796144299327662) (lf 1103490771094913056) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 999920078253867210) (lf 7969903243938975268876) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 11879456909) (lf 1035913685262712860) (lf 972888577166475338) (lf 11879456909)) (node (lf 26391299260428) (lf 7822257256844736544822) (lf 26391299260428) (lf 26391299260428)) (node (lf 125907840311429) (lf 76972793364488) (lf 125907840311429) (lf 125907840311429)) (node (lf 55531914428452) (lf 7305631311597431685142) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 14563942549) (lf 1026922978950807610) (lf 14563942549) (lf 14563942549)) (node (lf 3557187619) (lf 9150611983537613340730) (lf 3557187619) (lf 3557187619)) (node (lf 14698504387) (lf 792726996127137800) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913457) (lf 7674737332057157451802) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4228112407) (lf 1080983766665396314) (lf 4228112407) (lf 4228112407)) (node (lf 1515703) (lf 1080980466318360660) (lf 1515703) (lf 1515703)) (node (lf 5839167571) (lf 7231790286609372577804) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 7674737337554715590692) (lf 2105565) (lf 2105565)))))) (node (node (node (node (node (lf 286725) (lf 140753864720572) (lf 909817291662245924) (lf 286725)) (node (lf 12819112095) (lf 1035953267949748324) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 8855464092651374805076) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107586627) (lf 8191020978444014092300) (lf 6107586627) (lf 6107586627))) (node (node (lf 1155085) (lf 3309863) (lf 891820490707484740) (lf 1155085)) (node (lf 15369347237) (lf 918828887084433452) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 1103496268921569316) (lf 1581121) (lf 1581121)) (node (lf 1810651) (lf 1071933684510949388) (lf 1810651) (lf 1810651))) (node (node (lf 936845490254913676) (lf 1116978477548142603) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 95119232770189) (lf 9150422830154240180278) (lf 95119232770189) (lf 95119232770189)) (node (lf 1026937276495052932) (lf 747678904554258440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134155788124324) (lf 7453223278585886048278) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 972878685320429716) (lf 1116994970222805003) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550840499) (lf 981890277923422272) (lf 12550840499) (lf 12550840499)) (node (lf 42336231399437) (lf 972870983906312200) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129789599792) (lf 8191264180520473935898) (lf 62129789599792) (lf 62129789599792)))) (node (node (node (lf 1335431) (lf 3252619) (lf 7969903258232626429990) (lf 1335431)) (node (lf 1297071879269629968) (lf 810733699665920028) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 105016045559963) (lf 9150621008329054142554) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510599237829) (lf 7010483400919983849484) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 6346382602072256233604) (lf 3162439) (lf 114361558171728) (lf 6346382602072256233604)) (node (lf 12282290339) (lf 9150611975841031946284) (lf 12282290339) (lf 12282290339)) (node (lf 106115557171361) (lf 1103503966308384816) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070927) (lf 7969714097152671875092) (lf 14967070927) (lf 14967070927))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 1116992771199664182) (lf 4228243499) (lf 4228243499)) (node (lf 98531217821735768226848774) (lf 891795194289242120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 7674755344256643710998) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 120407060603027) (lf 9328836680) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 9150566950839874437184) (lf 99517816152213) (lf 99517816152213)) (node (lf 990904631520952460) (lf 130854232637448) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 792721502327144480) (lf 679987) (lf 679987)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 7969885246033140170794) (lf 2483200005)) (node (lf 12953329809) (lf 864776896133988380) (lf 12953329809) (lf 12953329809)) (node (lf 12953559221) (lf 134703328296968) (lf 12953559221) (lf 12953559221)) (node (lf 65427317907479) (lf 747674510937079820) (lf 65427317907479) (lf 65427317907479))) (node (node (lf 1187979) (lf 3318163) (lf 8191327250706466537534) (lf 1187979)) (node (lf 12349472934) (lf 9150449850652492824628) (lf 12349472934) (lf 12349472934)) (node (lf 3615931174303144902723) (lf 1103503967650562116) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 17248690337) (lf 7305766418486741418004) (lf 17248690337) (lf 17248690337))) (node (node (lf 12147990677) (lf 837769590141796363) (lf 12147990677) (lf 12147990677)) (node (lf 1450033) (lf 9150566945342316298294) (lf 1450033) (lf 1450033)) (node (lf 48933166964745) (lf 84669374873608) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 7453223280784909303834) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 17594132414476) (lf 954875280517398604) (lf 17594132414476) (lf 17594132414476)) (node (lf 531458844581478422) (lf 125351037157448) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 14966989007) (lf 936857579513495560) (lf 14966989007) (lf 14966989007)) (node (lf 2007221) (lf 882793494874718240) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1368199) (lf 3195163) (lf 7453376415266868084784) (lf 1368199)) (node (lf 55528357404707) (lf 9150566931048665137180) (lf 55528357404707) (lf 55528357404707)) (node (lf 34638576148511) (lf 1103489670777962516) (lf 34638576148511) (lf 34638576148511)) (node (lf 50033349713947) (lf 7231979437793722482700) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1140957193) (lf 131950455947275) (lf 7674755370644922777670) (lf 1140957193)) (node (lf 12550791339) (lf 8412697181293080428596) (lf 12550791339) (lf 12550791339)) (node (lf 46734412161093) (lf 720652908340805640) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 909808495569223700) (lf 1892579) (lf 1892579))) (node (node (lf 12282159251) (lf 1035927979182309430) (lf 12282159251) (lf 12282159251)) (node (lf 106114751766673) (lf 1080966172667084858) (lf 106114751766673) (lf 106114751766673)) (node (lf 99739700883462732043010058) (lf 972867685371379720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 999900282681540634) (lf 7449927727) (lf 7449927727))) (node (node (lf 8117414157133615939724) (lf 119856096297046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9076653869361651925158) (lf 1026932871938097228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12396716465226540187664) (lf 122052770775048) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2039929) (lf 765702103586127908) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548875) (lf 7919616062) (lf 7453277330577507614758) (lf 548875)) (node (lf 14966579355) (lf 1117018059967332359) (lf 14966579355) (lf 14966579355)) (node (lf 1581241) (lf 9150666041026793046100) (lf 1581241) (lf 1581241)) (node (lf 14698569923) (lf 7305586270103599759372) (lf 14698569923) (lf 14698569923))) (node (node (lf 81000833945388945089052676) (lf 3244331) (lf 107764488405060) (lf 81000833945388945089052676)) (node (lf 99517413499013) (lf 1035922479140896812) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738289045536) (lf 1103489671985922086) (lf 35738289045536) (lf 35738289045536)) (node (lf 1810645) (lf 828747003763834900) (lf 1810645) (lf 1810645))) (node (node (lf 5570207763) (lf 819749693805658123) (lf 5570207763) (lf 5570207763)) (node (lf 103915460010125) (lf 8043645207327418089526) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435608825923) (lf 909808493555515400) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616103) (lf 882806692101259286) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269787) (lf 1026926274868150283) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 1116998268757803072) (lf 12282388643) (lf 12282388643)) (node (lf 43985633050636) (lf 891809487940616200) (lf 43985633050636) (lf 43985633050636)) (node (lf 132507191877809) (lf 972862188887408666) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597579) (lf 3326211) (lf 936839988938145830) (lf 1597579)) (node (lf 10805829789) (lf 9150395794262824747036) (lf 10805829789) (lf 10805829789)) (node (lf 105015911276699) (lf 9150666049822886068324) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003002018649834406036) (lf 7969714092754625363980) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7527046286980775231620) (lf 3293511) (lf 7453367415764194721854) (lf 7527046286980775231620)) (node (lf 15503646887) (lf 8043600170231632674868) (lf 15503646887) (lf 15503646887)) (node (lf 141300197630113) (lf 134703329247300) (lf 141300197630113) (lf 141300197630113)) (node (lf 14967087313) (lf 7453232284685629177876) (lf 14967087313) (lf 14967087313))) (node (node (lf 46731190509573) (lf 98965106786356) (lf 46731190509573) (lf 46731190509573)) (node (lf 7449600047) (lf 8855355989767643299894) (lf 7449600047) (lf 7449600047)) (node (lf 1035941177349128326) (lf 999881586956746760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108012517094375590) (lf 972859989864153110) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 120409073868947) (lf 125351037042699) (lf 120409073868947) (lf 120409073868947)) (node (lf 9002857885867424759972) (lf 9150620994035402981440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465223) (lf 936853181466918920) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 909828290536620064) (lf 2007251) (lf 2007251)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 8191264189316566958122) (lf 11074117765)) (node (lf 2886000675) (lf 1026906483658915868) (lf 2886000675) (lf 2886000675)) (node (lf 12685058205) (lf 134704670638088) (lf 12685058205) (lf 12685058205)) (node (lf 1777753) (lf 7453250294686092181516) (lf 1777753) (lf 1777753))) (node (node (lf 1695889) (lf 3244399) (lf 7969885260326791331908) (lf 1695889)) (node (lf 32438613270563) (lf 1026919677798449204) (lf 32438613270563) (lf 32438613270563)) (node (lf 15235326147) (lf 1103500669249847366) (lf 15235326147) (lf 15235326147)) (node (lf 1153043565163184288) (lf 7453367392674450538516) (lf 1153043565163184288) (lf 1153043565163184288))) (node (node (lf 14295670933) (lf 100060390408203) (lf 14295670933) (lf 14295670933)) (node (lf 62126769446929) (lf 9150620988537844842550) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535120437257) (lf 101165807435784) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040681643) (lf 7305658335394219212826) (lf 16040681643) (lf 16040681643))) (node (node (lf 88521223397517) (lf 1035940071326973963) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015777091735) (lf 1026940568519524424) (lf 105015777091735) (lf 105015777091735)) (node (lf 16040714443) (lf 1071965570347876360) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 891800694129475616) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 9740205138888510980100) (lf 3326235) (lf 7674755358550294872112) (lf 9740205138888510980100)) (node (lf 55528357404677) (lf 8855473069064303984668) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115691405487) (lf 1103490770423824406) (lf 106115691405487) (lf 106115691405487)) (node (lf 423388398255423514) (lf 7453367388276404027404) (lf 423388398255423514) (lf 423388398255423514))) (node (node (lf 2214731785) (lf 918820094950866972) (lf 936857581124190278) (lf 2214731785)) (node (lf 26941055131685) (lf 8486529193584326639668) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681079912863791333380) (lf 855760899175186440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 972858890352525332) (lf 1859747) (lf 1859747))) (node (node (lf 10805764245) (lf 1116992771199516683) (lf 10805764245) (lf 10805764245)) (node (lf 16174817457) (lf 954865381355978810) (lf 16174817457) (lf 16174817457)) (node (lf 120410416455883) (lf 855775192826560520) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 7453340374375221149722) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214846491) (lf 131950455947350) (lf 2214846491) (lf 2214846491)) (node (lf 9076653868811560468630) (lf 8486529206778466173004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16174948559) (lf 5903624713299868942348) (lf 16174948559) (lf 16174948559)) (node (lf 8121024600) (lf 891813892295540772) (lf 8121024600) (lf 8121024600))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018049) (lf 7453340380972290916390) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1080990363466727526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 1035953265466703958) (lf 1531963) (lf 1531963)) (node (lf 48933972369477) (lf 828747003226963980) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 112709673787525) (lf 3211569) (lf 999907981276201030) (lf 112709673787525)) (node (lf 30239724199971) (lf 9150503889449974857772) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115691421857) (lf 1103490771766001706) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832803997) (lf 7453178241490100633620) (lf 14832803997) (lf 14832803997))) (node (node (lf 12013707411) (lf 94567328710700) (lf 12013707411) (lf 12013707411)) (node (lf 846771849111306380) (lf 9150449851752004452406) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 56630151028807) (lf 81370839941128) (lf 56630151028807) (lf 56630151028807)) (node (lf 4353927054535982596166) (lf 8191210135125922136086) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 50031738740763) (lf 1080969471201902603) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 954868679890862144) (lf 1482805) (lf 1482805)) (node (lf 121509793849485) (lf 96764002959368) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124760752) (lf 7305658338692754096160) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 7453277332776530870314) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 819740899860201500) (lf 12953329821) (lf 12953329821)) (node (lf 855787295844221082) (lf 134700240912392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 48934106587159) (lf 7010501415318493364236) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 647185) (lf 3260747) (lf 7453376422963449479230) (lf 647185)) (node (lf 11879637157) (lf 9150404814656219037748) (lf 11879637157) (lf 11879637157)) (node (lf 9445602264933595480224) (lf 16443179112) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248805073) (lf 7305703368091958116372) (lf 17248805073) (lf 17248805073))) (node (node (lf 10182981046450943836164) (lf 1035926879402246196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040468655) (lf 8412670160794827784246) (lf 16040468655) (lf 16040468655)) (node (lf 44535120453701) (lf 747682203089190920) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 7231844337501482516506) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 8043618171440365453450) (lf 126453166161992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9002857885867424645268) (lf 1035940071326974024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6375989323) (lf 891820483057057800) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 101165808025632) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13221798021) (lf 3227925) (lf 891813893100847152) (lf 13221798021)) (node (lf 11476983971) (lf 7822338307344378200092) (lf 11476983971) (lf 11476983971)) (node (lf 35738356244535) (lf 1103463281961631756) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865737) (lf 7453277316283856453644) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1302663) (lf 3252619) (lf 7969903274725300846660) (lf 1302663)) (node (lf 10994520700901422022666) (lf 8412634130898297126964) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14161633475) (lf 134704133898320) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 7453376399873705295892) (lf 6913040483) (lf 6913040483))) (node (node (lf 117110136283269) (lf 954863185889493046) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 8412580091001303466042) (lf 11879702701) (lf 11879702701)) (node (lf 57730333810761) (lf 909815090625380360) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973564586) (lf 7453250302382673575962) (lf 15973564586) (lf 15973564586))) (node (node (lf 88521223348365) (lf 1026937272333533268) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015642841255) (lf 1117018059967332424) (lf 105015642841255) (lf 105015642841255)) (node (lf 1712209) (lf 111057654333448) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 909815092638990368) (lf 974903) (lf 974903)))) (node (node (node (lf 106507) (lf 3277089) (lf 8781560002974881234992) (lf 106507)) (node (lf 10773348927598900822020) (lf 8043591158634331406380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 105015911309487) (lf 1103492969715548186) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245066907) (lf 7969885229540465754124) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 5436088337) (lf 85771235803164) (lf 999907975907491910) (lf 5436088337)) (node (lf 26391299309604) (lf 9150620987438333214772) (lf 26391299309604) (lf 26391299309604)) (node (lf 125908377182403) (lf 936825693675814920) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 7305604289999667413014) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14563942551) (lf 102263641669690) (lf 14563942551) (lf 14563942551)) (node (lf 1466419) (lf 1116994970223034426) (lf 1466419) (lf 1466419)) (node (lf 14698520779) (lf 936839987327189000) (lf 14698520779) (lf 14698520779)) (node (lf 1080995317645164718) (lf 7674728324857902694426) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2080595991) (lf 136348770959446) (lf 2080595991) (lf 2080595991)) (node (lf 12953526455) (lf 9150621000632472748108) (lf 12953526455) (lf 12953526455)) (node (lf 16174948497) (lf 6493920523659648335884) (lf 16174948497) (lf 16174948497)) (node (lf 1121531563521802424) (lf 7453367401470543560740) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 7674737338654227218470) (lf 1335429)) (node (lf 10625612834976808796176) (lf 1117024657037197323) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 34088820293658) (lf 1117024657037197398) (lf 34088820293658) (lf 34088820293658)) (node (lf 48384216547348) (lf 7453178237092054122508) (lf 48384216547348) (lf 48384216547348))) (node (node (lf 95118293049477) (lf 3244351) (lf 999910180299456586) (lf 95118293049477)) (node (lf 10847144912192639614982) (lf 8486484153190006341676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691323553) (lf 134702523875376) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376087639) (lf 7010483405318030360596) (lf 6376087639) (lf 6376087639))) (node (node (lf 14161207443) (lf 1035922481355735084) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 981884780365283382) (lf 3288719399) (lf 3288719399)) (node (lf 56630687883331) (lf 747680004065902600) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 7674737329858134196246) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 85232590957989897410068490) (lf 1116998270033264704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 29140413874196) (lf 1026926274868330560) (lf 29140413874196) (lf 29140413874196)) (node (lf 121509793800333) (lf 114361557975048) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 7453250305681208459296) (lf 974931) (lf 974931)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 7453340383171314171946) (lf 2483101701)) (node (lf 12953329821) (lf 8855256896282189807644) (lf 12953329821) (lf 12953329821)) (node (lf 12953559227) (lf 134701583253512) (lf 12953559227) (lf 12953559227)) (node (lf 52232641470487) (lf 738667311682322444) (lf 52232641470487) (lf 52232641470487))) (node (node (lf 385055) (lf 3244369) (lf 7674755366246876266558) (lf 385055)) (node (lf 101166882275492) (lf 864790089333997620) (lf 101166882275492) (lf 101166882275492)) (node (lf 4765294659) (lf 1103490773510832196) (lf 4765294659) (lf 4765294659)) (node (lf 14832771233) (lf 909828289731313684) (lf 14832771233) (lf 14832771233))) (node (node (lf 99516339626131) (lf 1116991671687872519) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 1080963973643943990) (lf 12819226791) (lf 12819226791)) (node (lf 48933703852103) (lf 891797393312530440) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755017) (lf 720660609754202138) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 18143888236557) (lf 136348502523976) (lf 18143888236557) (lf 18143888236557)) (node (lf 65424633159703) (lf 1026937269984591944) (lf 65424633159703) (lf 65424633159703)) (node (lf 7449862223) (lf 999906875724562440) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 855771897110446112) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 188423) (lf 3277079) (lf 7453340386469849055280) (lf 188423)) (node (lf 15235113123) (lf 8855392004271011168284) (lf 15235113123) (lf 15235113123)) (node (lf 4362592311) (lf 1103492968776024076) (lf 4362592311) (lf 4362592311)) (node (lf 16711885013) (lf 909828289194442764) (lf 16711885013) (lf 16711885013))) (node (node (lf 1695903) (lf 112159246352395) (lf 936856481612562500) (lf 1695903)) (node (lf 102815948431523) (lf 9150539922645040398388) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336097181763) (lf 134706147213416) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504023779) (lf 891794097059708948) (lf 15504023779) (lf 15504023779))) (node (node (lf 10256777031044682629126) (lf 1026920777309929479) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607919) (lf 102260353335354) (lf 132504104607919) (lf 132504104607919)) (node (lf 1663051) (lf 87967909806088) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 882806692369694746) (lf 7584211047) (lf 7584211047))) (node (node (lf 121506572181645) (lf 1117009264881107028) (lf 121506572181645) (lf 121506572181645)) (node (lf 135802505322663) (lf 8043735291414593568844) (lf 135802505322663) (lf 135802505322663)) (node (lf 44535388905489) (lf 114356189265928) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130791) (lf 7453232293481722200100) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1155211) (lf 3162407) (lf 891817192172601406) (lf 1155211)) (node (lf 99517413499043) (lf 9150404810258172526636) (lf 99517413499043) (lf 99517413499043)) (node (lf 864796144299327646) (lf 1103492970118201376) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 999920078253867162) (lf 909804097522712588) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 14026940557) (lf 1035913683047514123) (lf 972891875701358672) (lf 14026940557)) (node (lf 97318390292645) (lf 8043618185729653817398) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377182341) (lf 1071933684510195720) (lf 125908377182341) (lf 125908377182341)) (node (lf 57181383196708) (lf 7453205264187376533526) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 14564139157) (lf 1035930175722176523) (lf 14564139157) (lf 14564139157)) (node (lf 3557187603) (lf 9150620990736868098106) (lf 3557187603) (lf 3557187603)) (node (lf 8043708269824413548682) (lf 855777391849848840) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856716849) (lf 7969885237237047148570) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375596055) (lf 1117012562409111563) (lf 6375596055) (lf 6375596055)) (node (lf 16711622839) (lf 1117009263874195540) (lf 16711622839) (lf 16711622839)) (node (lf 6107603027) (lf 7305577262904345001996) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 7969885242734605287460) (lf 2105533) (lf 2105533)))))) (node (node (node (node (node (lf 548869) (lf 7449862207) (lf 936838889426518052) (lf 548869)) (node (lf 14966595743) (lf 1080989263955099748) (lf 14966595743) (lf 14966595743)) (node (lf 1515701) (lf 9150611997831264501844) (lf 1515701) (lf 1515701)) (node (lf 14698586323) (lf 666609717644263436) (lf 14698586323) (lf 14698586323))) (node (node (lf 42334217707533) (lf 3326247) (lf 909834889216999492) (lf 42334217707533)) (node (lf 12148056197) (lf 954857684640268332) (lf 12148056197) (lf 12148056197)) (node (lf 35738356162593) (lf 1103500666968145956) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 7305586274501646270484) (lf 14832853205) (lf 14832853205))) (node (node (lf 1204243) (lf 1116978478823964700) (lf 1204243) (lf 1204243)) (node (lf 103915460059277) (lf 864791188845625398) (lf 103915460059277) (lf 103915460059277)) (node (lf 8412670172895966150788) (lf 101165002031112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7453232285785140805654) (lf 1892455) (lf 1892455))) (node (node (lf 118759605059732) (lf 1116994971498381370) (lf 118759605059732) (lf 118759605059732)) (node (lf 12148170915) (lf 1026926274868215872) (lf 12148170915) (lf 12148170915)) (node (lf 44535388872717) (lf 93465468026888) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129386946608) (lf 909811794104107034) (lf 62129386946608) (lf 62129386946608)))) (node (node (node (lf 1597575) (lf 3260675) (lf 8191264187117543702566) (lf 1597575)) (node (lf 1297071879269613584) (lf 8412526031313100505116) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 103916399648939) (lf 9150666044325327929434) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311307415701) (lf 7231844329804901122060) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 7526974222789667537028) (lf 3211591) (lf 999917876880851032) (lf 7526974222789667537028)) (node (lf 15503515811) (lf 9150620983040286703660) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 134701986414640) (lf 106115557105825) (lf 106115557105825)) (node (lf 14967070879) (lf 720657311219318804) (lf 14967070879) (lf 14967070879))) (node (node (lf 29139004465171) (lf 819754091852234763) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 98531217821735768159698950) (lf 909809593067159560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 909809595080851478) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 120409073885339) (lf 119856096297032) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 8486529200181396406336) (lf 103916265447573) (lf 103916265447573)) (node (lf 990906280989720716) (lf 882809985133166600) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 64877763379250) (lf 855785095008075808) (lf 64877763379250) (lf 64877763379250)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 891806191687614506) (lf 4630683653)) (node (lf 1335331) (lf 9150449837458353291292) (lf 1335331) (lf 1335331)) (node (lf 12953559213) (lf 134703462531080) (lf 12953559213) (lf 12953559213)) (node (lf 65426780905495) (lf 8781397853597086302220) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 1187975) (lf 3342687) (lf 972881980096708670) (lf 1187975)) (node (lf 12349472932) (lf 918833285130944564) (lf 12349472932) (lf 12349472932)) (node (lf 13356277955) (lf 134703328591940) (lf 13356277955) (lf 13356277955)) (node (lf 1153043565163249872) (lf 7453340371076686266388) (lf 1153043565163249872) (lf 1153043565163249872))) (node (node (lf 14295474325) (lf 837769595577647158) (lf 14295474325) (lf 14295474325)) (node (lf 62126769446959) (lf 8486529194683838267446) (lf 62126769446959) (lf 62126769446959)) (node (lf 57729259986953) (lf 747685501624123400) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 738675008263716890) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 15944663597068) (lf 981896878281670732) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015777091763) (lf 126450683002952) (lf 105015777091763) (lf 105015777091763)) (node (lf 16040730831) (lf 972886377069330440) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 7453376406470775062560) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1630343) (lf 3244315) (lf 7674737344151785357360) (lf 1630343)) (node (lf 55528894275619) (lf 8486529180390187106332) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341815) (lf 1103490770289606676) (lf 4228341815) (lf 4228341815)) (node (lf 51683154083914) (lf 7305766414088694906892) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 2214731789) (lf 810733704162213916) (lf 7969903275824812474438) (lf 2214731789)) (node (lf 12550758563) (lf 8486484157588052852788) (lf 12550758563) (lf 12550758563)) (node (lf 55530505183301) (lf 747674506507681800) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 8781559987581718446100) (lf 15504007363) (lf 15504007363))) (node (node (lf 12282224791) (lf 1080963975187660854) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607917) (lf 1116994970222919738) (lf 132504104607917) (lf 132504104607917)) (node (lf 12175202411205714526218) (lf 90166933094408) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503521126143398363182) (lf 101165405372442) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8117414155484147122316) (lf 125351037157387) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9076653869361651925142) (lf 1117004865827684428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12396716465226405969936) (lf 130849266532360) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 66528373178456) (lf 7010555471708161441828) (lf 66528373178456) (lf 66528373178456))))) (node (node (node (node (lf 286739) (lf 7382745150) (lf 855785095410728998) (lf 286739)) (node (lf 12819095703) (lf 1117018060974129252) (lf 12819095703) (lf 12819095703)) (node (lf 16711688377) (lf 1026940568519524438) (lf 16711688377) (lf 16711688377)) (node (lf 14698569875) (lf 7453160222693544607756) (lf 14698569875) (lf 14698569875))) (node (node (lf 81000834017446539126980612) (lf 3260715) (lf 909835988728627270) (lf 81000834017446539126980612)) (node (lf 125906229502117) (lf 1080958476085690412) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362469408) (lf 1103492970520854566) (lf 4362469408) (lf 4362469408)) (node (lf 1810637) (lf 7010456383720266088468) (lf 1810637) (lf 1810637))) (node (node (lf 1812127763) (lf 819749699509993516) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580123812) (lf 8412580088802280210486) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 47833655337027) (lf 936830091722391560) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273252903) (lf 909828289865531414) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 32437673631771) (lf 1026926277485690944) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388627) (lf 7822338327135587500096) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 909823886718533640) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419117745) (lf 7305649331493499338784) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1335443) (lf 3350935) (lf 972868785957175334) (lf 1335443)) (node (lf 12953329823) (lf 7084369465202851627036) (lf 12953329823) (lf 12953329823)) (node (lf 105015911211163) (lf 9150666050922397696102) (lf 105015911211163) (lf 105015911211163)) (node (lf 9002984002601856041108) (lf 8191075021639542636556) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 139275) (lf 3342663) (lf 7674728344649111994430) (lf 139275)) (node (lf 127005875298467) (lf 8412535051706494795828) (lf 127005875298467) (lf 127005875298467)) (node (lf 7121298999747529801888) (lf 134703463465030) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14967054545) (lf 747678908983590932) (lf 14967054545) (lf 14967054545))) (node (node (lf 46732801187861) (lf 954862086109429812) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 9150503894947532996662) (lf 11879702699) (lf 11879702699)) (node (lf 126457193447558) (lf 82470351585288) (lf 126457193447558) (lf 126457193447558)) (node (lf 1108016365720617126) (lf 999881587628425238) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6862900449933387776138) (lf 125353654517832) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9002857885867424759956) (lf 9150666030031676768320) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376005711) (lf 972881979022753800) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 936849888300892192) (lf 2007219) (lf 2007219)))) (node (node (node (lf 13221601413) (lf 3326223) (lf 909820590197129258) (lf 13221601413)) (node (lf 6644097059) (lf 1035913683047874588) (lf 6644097059) (lf 6644097059)) (node (lf 12684992669) (lf 134705073340424) (lf 12684992669) (lf 12684992669)) (node (lf 48934106603593) (lf 765688909446594572) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1302667) (lf 3285391) (lf 8191246189211708604484) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 1035926877187407924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13624729795) (lf 1103503967784779846) (lf 13624729795) (lf 13624729795)) (node (lf 1153043564894748832) (lf 7674728321559367811092) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 99516339626117) (lf 100064886849590) (lf 99516339626117) (lf 99516339626117)) (node (lf 11215908654132681342992) (lf 9150666024534118629430) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 57730333745221) (lf 855771894291628040) (lf 57730333745221) (lf 57730333745221)) (node (lf 15235375275) (lf 7453232287984164061210) (lf 15235375275) (lf 15235375275))) (node (node (lf 103914654638235) (lf 1117004867103031372) (lf 103914654638235) (lf 103914654638235)) (node (lf 135802505339063) (lf 1117012562409111624) (lf 135802505339063) (lf 135802505339063)) (node (lf 14966972615) (lf 936859778536783880) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7674755349754201849888) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1188989884648439812) (lf 3178785) (lf 7969903263730184568880) (lf 1188989884648439812)) (node (lf 55528894275589) (lf 9150620974244193681436) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691405471) (lf 134700241584150) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610379350171) (lf 882782499758440460) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 3288473609) (lf 954848891969896476) (lf 8191327255104513048646) (lf 3288473609)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681115943860034904068) (lf 882782497342062600) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 999880488116797460) (lf 1876069) (lf 1876069))) (node (node (lf 12416376981) (lf 1116992772475125814) (lf 12416376981) (lf 12416376981)) (node (lf 16174686353) (lf 8043735281518988918842) (lf 16174686353) (lf 16174686353)) (node (lf 13893214411) (lf 882796790993436680) (lf 13893214411) (lf 13893214411)) (node (lf 132507192058031) (lf 8191210137324945391642) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214846487) (lf 136347495612423) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719541) (lf 8855464088253328293964) (lf 106115288719541) (lf 106115288719541)) (node (lf 16174948557) (lf 6051198665889813790732) (lf 16174948557) (lf 16174948557)) (node (lf 1153058410315284696) (lf 909828290805055524) (lf 1153058410315284696) (lf 1153058410315284696))))) (node (node (node (node (lf 1106053) (lf 2105585) (lf 7969849215037097885734) (lf 1106053)) (node (lf 1318945) (lf 1117019159478976523) (lf 1318945) (lf 1318945)) (node (lf 34638576050203) (lf 1080989262411497558) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972369429) (lf 7010456379322219577356) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 95118293082253) (lf 3244337) (lf 108864000032838) (lf 95118293082253)) (node (lf 56628540203047) (lf 8412670155297269645356) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691389105) (lf 1103492970789290026) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 7969687075554907602964) (lf 14832738461) (lf 14832738461))) (node (node (lf 14161191059) (lf 94567060389932) (lf 14161191059) (lf 14161191059)) (node (lf 846773498580074636) (lf 918834384642572342) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 56630687899719) (lf 693636807732150280) (lf 56630687899719) (lf 56630687899719)) (node (lf 4353927054535982596134) (lf 7453367393773962166294) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 85231410240267290920763402) (lf 1080969473014235200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 29140480991253) (lf 8412670166292385923136) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510062301381) (lf 107764488110088) (lf 121510062301381) (lf 121510062301381)) (node (lf 1153054011731607728) (lf 7453232291282698944544) (lf 1153054011731607728) (lf 1153054011731607728)))) (node (node (node (lf 1089541) (lf 3260681) (lf 792726999885283370) (lf 1089541)) (node (lf 1319069) (lf 8043600157037493141532) (lf 1319069) (lf 1319069)) (node (lf 855787295844155546) (lf 134700912082952) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232775721031) (lf 7231862344203410636812) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 253963) (lf 3293515) (lf 7674737351848366751806) (lf 253963)) (node (lf 12416508069) (lf 837768491569725492) (lf 12416508069) (lf 12416508069)) (node (lf 9445602264933327044768) (lf 1103489673596534846) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14966988961) (lf 7453277320681902964756) (lf 14966988961) (lf 14966988961))) (node (node (lf 10537312403) (lf 1035926877187244043) (lf 10537312403) (lf 10537312403)) (node (lf 11745452199) (lf 8855392018564662329398) (lf 11745452199) (lf 11745452199)) (node (lf 48933166964805) (lf 792718200033984520) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498697) (lf 7305631313796454940698) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 8043618172539877081226) (lf 131950455947336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1499191) (lf 1080976068271767624) (lf 1499191) (lf 1499191)) (node (lf 7449731147) (lf 909834881834975240) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1071957877122252832) (lf 1859795) (lf 1859795)))) (node (node (node (lf 882795696851353733) (lf 3162391) (lf 909828291610361904) (lf 882795696851353733)) (node (lf 12013854883) (lf 8412634117704157593628) (lf 12013854883) (lf 12013854883)) (node (lf 35738356244527) (lf 134702523580428) (lf 35738356244527) (lf 35738356244527)) (node (lf 1549287205854937160) (lf 792710507210866700) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 1433735) (lf 3187075) (lf 909834883848290372) (lf 1433735)) (node (lf 10994520702000933650442) (lf 9150503893848021368884) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15235375299) (lf 1103512764549021776) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 7674737328758622568468) (lf 6778806339) (lf 6778806339))) (node (node (lf 7822230220957683957892) (lf 100064618528822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 8486367067296275890234) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933703852041) (lf 936836688792256520) (lf 48933703852041) (lf 48933703852041)) (node (lf 15168258218) (lf 828759098794573850) (lf 15168258218) (lf 15168258218))) (node (node (lf 103914654638221) (lf 1026937272601968724) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015642841239) (lf 1080990361923141704) (lf 105015642841239) (lf 105015642841239)) (node (lf 62127843434573) (lf 1071967769371164680) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798679) (lf 8781559994178788212768) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 221195) (lf 3326241) (lf 936845486496284720) (lf 221195)) (node (lf 11611185315) (lf 9150395803058917769260) (lf 11611185315) (lf 11611185315)) (node (lf 105015911309471) (lf 134700510019610) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245001371) (lf 891789699013197836) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 5436219409) (lf 981870490002604060) (lf 7969930299621600002122) (lf 5436219409)) (node (lf 26391299309580) (lf 9150666023434607001652) (lf 26391299309580) (lf 26391299309580)) (node (lf 125908377247941) (lf 972854491231649800) (lf 125908377247941) (lf 125908377247941)) (node (lf 57181383442500) (lf 7453178242589612261398) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 14564139159) (lf 102263641784378) (lf 14564139159) (lf 14564139159)) (node (lf 3691421747) (lf 8412697184591615311930) (lf 3691421747) (lf 3691421747)) (node (lf 13893198019) (lf 972868784883023880) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 882790196339834906) (lf 1974385) (lf 1974385))) (node (node (lf 4228112411) (lf 1026940571136852058) (lf 4228112411) (lf 4228112411)) (node (lf 12953526455) (lf 9150666036628746534988) (lf 12953526455) (lf 12953526455)) (node (lf 1080978823360118928) (lf 828743704692031500) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1153058410180837560) (lf 7969876235535350530084) (lf 1153058410180837560) (lf 1153058410180837560))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7969885243834116915238) (lf 1597573)) (node (lf 1297054836638056464) (lf 1117024658312331376) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 34088820228122) (lf 8486529214475047567450) (lf 34088820228122) (lf 34088820228122)) (node (lf 46734747664404) (lf 7969687071156861091852) (lf 46734747664404) (lf 46734747664404))) (node (node (lf 112710479093893) (lf 3309887) (lf 111063023288394) (lf 112710479093893)) (node (lf 10847144912193109417990) (lf 9150566939844758159404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197744817) (lf 1103489672657010736) (lf 141300197744817) (lf 141300197744817)) (node (lf 6376054863) (lf 7231844334202947633172) (lf 6376054863) (lf 6376054863))) (node (node (lf 12013756563) (lf 1035922479140667403) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 1026920777310076982) (lf 4228259887) (lf 4228259887)) (node (lf 56630687948871) (lf 792716001010696200) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941383) (lf 7969885235038023893014) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 87421711769747) (lf 112159246352456) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557064724) (lf 1116998268757917760) (lf 3557064724) (lf 3557064724)) (node (lf 990906280989769924) (lf 118759604551688) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974899) (lf 765699904562872352) (lf 974899) (lf 974899)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 7453367404769078444074) (lf 4630585349)) (node (lf 12953329809) (lf 9150404801462079504412) (lf 12953329809) (lf 12953329809)) (node (lf 12685107381) (lf 134701985955848) (lf 12685107381) (lf 12685107381)) (node (lf 47834326425623) (lf 6272640659568023879692) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 647199) (lf 3342673) (lf 8191264200311683235902) (lf 647199)) (node (lf 101166882275492) (lf 864790090273521716) (lf 101166882275492) (lf 101166882275492)) (node (lf 5033730115) (lf 1103492972534120516) (lf 5033730115) (lf 5033730115)) (node (lf 17248755921) (lf 972878684514615316) (lf 17248755921) (lf 17248755921))) (node (node (lf 117108525670547) (lf 1116991672695062580) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 1116992771199778870) (lf 16040452263) (lf 16040452263)) (node (lf 57729796874311) (lf 909811792090447880) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642341) (lf 828752501724708890) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 15944730714125) (lf 136347495497739) (lf 15944730714125) (lf 15944730714125)) (node (lf 279253416822489110) (lf 1035944469373550664) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 4058707078566841499718) (lf 107759119400968) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 2040053) (lf 7305793446681575456800) (lf 2040053) (lf 2040053)))) (node (node (node (lf 319495) (lf 3293463) (lf 7969849220534656024624) (lf 319495)) (node (lf 8338730055520019054755) (lf 9150539909450900865052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592303) (lf 1103496267310956556) (lf 4362592303) (lf 4362592303)) (node (lf 2040025) (lf 972878683977744396) (lf 2040025) (lf 2040025))) (node (node (lf 1695919) (lf 116557292929035) (lf 8191327254005001420868) (lf 1695919)) (node (lf 11611234467) (lf 1026919677798563892) (lf 11611234467) (lf 11611234467)) (node (lf 55530236715075) (lf 666609712007053320) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876195) (lf 7674755343157132083220) (lf 1876195) (lf 1876195))) (node (node (lf 10256777044239291965446) (lf 1026920777309929483) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953460909) (lf 981886979388538938) (lf 12953460909) (lf 12953460909)) (node (lf 43435877294147) (lf 882795691481792520) (lf 43435877294147) (lf 43435877294147)) (node (lf 62129856897103) (lf 891813891624452122) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 6936696433977169445004) (lf 1117009263874179083) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 135802505322647) (lf 8412670172889455689804) (lf 135802505322647) (lf 135802505322647)) (node (lf 12396576851988690042896) (lf 999917870841004040) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 7010528450110397169700) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1269899) (lf 3211559) (lf 909831590682116158) (lf 1269899)) (node (lf 125905692565667) (lf 837764093523214380) (lf 125905692565667) (lf 125905692565667)) (node (lf 864796144299262110) (lf 134700912672800) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 999920078253801626) (lf 936825695286984716) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 11879587985) (lf 1080949681536499740) (lf 999913473465630800) (lf 11879587985)) (node (lf 103915728511147) (lf 8412553067204515938358) (lf 103915728511147) (lf 103915728511147)) (node (lf 1026937276964839618) (lf 675621309442588680) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 134155788370116) (lf 7674566193072293806102) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 14564139169) (lf 1035930178205564986) (lf 14564139169) (lf 14564139169)) (node (lf 3959873587) (lf 9150666026733141884986) (lf 3959873587) (lf 3959873587)) (node (lf 1679437) (lf 891806189405683720) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 891797395594592282) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375858207) (lf 1117012563684425818) (lf 6375858207) (lf 6375858207)) (node (lf 16711622839) (lf 8412697198885266473044) (lf 16711622839) (lf 16711622839)) (node (lf 5704933443) (lf 7453151215494289850380) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 891802893152731172) (lf 2007261) (lf 2007261)))))))
set_option maxRecDepth 524288 in
private def p40488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480c16b52b78faa1e9a95ac6650f4d4ace02f829aa56303dc2d780c29097212c061524580be4912957c1030b860382956c1032557171407051c3a386023a954c35901c14a9e1ad80e0a54b01e48fb52a387764712950c8a510614a7e8d788a6a53b000c94dc05b00d14a664189252a45b48b41125297898615aa8e3d1c701854a56191919ca527040c9475291914e22ce46c88b2a51f020419780e0a51b016c061884511ae20c40368005233d4a2e1b480e0a4cf016c93351c9818647240ae48a98186211442488d711aa20c44549267a4ce1482944c06506620382943c54d0bbd4a1603891fba3f6089293ec1f700ee49f2941c00500d14a062e286a8a4ff0eec8d3527d821e49ee1dd91f6a4f30b5c0078196a4ef00e40475275a3f22232939c0ef0b66497a937c5ab00b6130c937527180b649be2a08522a4db03bc2dc870f24bd49ae45d85e0a4d303ec3cc522380b600f4125922305ad499e003806a909f213c061526580b6057292ac0c9019e4952931c455043949868fc88bca4bf151c412c05b1049497642280c2a33f467c14d52498776492292dc0ef234d49662cc84c70c4e1402928c05b24a1495e8fc8896a4ab1664053452b898e14aa929c05b00e1494601e8068a49f03b418e91a6a49b016c8dd521180b64842925c48706a5492619491a780b6475c46288850532003c00291a6a3af016c41c885f23ad471e8e3829ea48f06e410f5245821e07d403c84170776065c91a9243a396219a8d6c015018646b44105241918a224291fc20f07c922be45088aea387470c061523d908e030a89dc0c30bca44ec422523b866a1e4291cd1fb043948de8fc8840a46b043c0ad5233866611fa167c079059d48c622c8488a45f016c07681ef043a056c916d1cb10e548ae467888ea45322444628842a44f01f407d830923e1489612186d0905720ac45f522391220054910c8c51051465e061919700d5487e24b847aa43b472c446484d909a030a8b1c379073522264449163069d47b612691ed2339486e1fd83e4a4331174244521791aa20d403452158bde1e5a909c20b090548462a9803f00d9483e39a87e8a41b0dfc233841ca38303e48e0520b86f21072904c5fd0f4d481e2e380e0a32b03240679194a40b0de41cc5203818646b4445520191ae22228ffc48506a547f646a8880a3f721cc8fcc8d5106947d602f91f4a3ef017406191c902c1474e44591d306a147d601d8068907f236441f5199a3320d428f9c8451112030c0ca82d6a3e3013405251ef80f2017c12691dd23db0b4443f91eb91b2222a8e3d1c7110147a611e84b8a3cf017c8ee51e583da06f4061808d2387211446b883c905f03a417983509057030c417884e903f21f4442881f105620c445691c2a3c72124061482581862114424881f104a20c445491c3a38601b28f0c8d51151477e43e91dd849a0a6a8edc4c30c86149a8ecc10f2389475e034800302b5475641f91d391b222528e8c083239f170407051cda392030a8e2d1c50185472e46a885aa393216c8e3c8d510914716425915502b5226e415889aa387001c29151c180fa07548ca485791ae215a8dfc05d235146f602e803d01da46ee03491b98186465e8cb8830a36f233c43451b5876e11ea8d1d1a310f946ce0fa815aa363235c43e51af91b22192452c8d7114946b646c8846a357127423f48b590d2233c45a41b380fe06ca8d4c0c3108a207c437821e90bb21744678882a34f056c03491a590ae468e46b883090a7236442951a1905622128cfc885018620ac426519d849a0a628cdc34f2333030c449919791ae21128cac04b0149464e06480cb090546463e8880a836f01fc0db518f8f921fa223ec7c9101511ee23e80db08f5463606e847ea3171d143f3425984ae09643de51898132169a8c3c7cb0e7a1f9a8c2c1250305460e3e4880ca2ff1f148bf5181868a12228bfc383075d1fd63e8880c87ff1efc1ff87f4a2fb110c0a287bf070a102c1d7517b8c0219a28bcc7d5101945de3e18385029a0eba3f7c68910090dc63df87ee86bb0dc41ae80e0a2eb1a5c04c823b03c945ce19c82e8a2e31a4c27b859ea2df1a242ba859ea2db1f5422e83c0a2d7193c8b4c5fb0c35459e00d80310a014596129830305d144de267913697e71f14200844507592fb65f68bf30e661cfc5fa4bf397ee1cd45f94bed97e22fbc39c8bec9bb345946ec853f1b8d1fde40987f6a2cb456c6ee85431b89458e46b8892a2c3110421c515f80ce1ef438e8532a2bb111c402515b8aaa14f46e5515980ce14aa8abc8ab22ab233c42e5153887e0e141d6515181a6036401a514f80ce1724295514d8f221e6419a914b8ba603828a4c68f0b45451e40a87f6a28b1f743fa51438062132c2668157074a1ef28a0c7bf0fed44fe253913d81fe0dca89dc8d7117544e619a8774a26f020c2e4857ca26b1b1435e8804a2671ad43568804a2631f141448704a257020c264912aa25f170c896c067098e14b2895c58f0b8215f2894c5c30a55449e2278804a24b1a5c402512384aa0ba2890c7ad223f1a3c402511d8f761ecc1fd82ad07d1446e04f87fd0ff617c411d85a700a607a288cc7232211445e09081b0a22b1f3c3f551138c12182c01a51118fd6443e3cf8398a21b0d2c3c3510b86fe115420d510984aa0cdc15951078c02199a882c34b05e9) (ReplayFast.packedGroup 6 0xece3e283b2a0bb019488c42b380ca0aca174c08105d13ca604091228c5b1f0c316416b80c605aa053c07d014d029603e80a4815701f405546ff8f821bfa382c7c10e091c0e3e087028c671f0c319462f8f8618ba315c7c30c5518c63e18630875f1f141d743b58f8a0ed21d6c7c507591fc63df87f08fe71efc3f9489180fe445a0d8c07f036106be03f81ae836b01fc0da452f80ce14ba298c0670a61222e3e291529113133c8a7407180ca4422036c07100da405482e88911f763db481e8dab10c63b1c0b7907e90fb2224168486381e607b41268077063a017c08581bb007647d441888d7103a218c43e801511160782448c17320fd222e0cc91dd233a1b6c30284190fb21e9a034d23900d120d644688d5106a2192435cd0d037e33ca036c07100da3d6c806903500ee07dc20b8329049a0b5c44888c510d6415c0b98fa303c205bc75b41e180ee042c0dd819680db01c40368f55201636040fb80c31f3a121c0f08eb102de40e2440c557250914b6375803483c303bc0dd923923e9030e0b9903880db01c40f0852d00da34fc79c80c31d2a05bc7b0406d849a01e418f806303ee105c03682d7111623644388f2902de3eb44408d9a9e5307dc6868ea3110303bc423c487044914b618f8d731e9e3e5c07781f7082e121c7948ead02de4042061c48703e203bc8fd91f480db0c7c03c824d082e0b5c44588d9108e223446a8881106a208c0fb805f0216210c0dd8d5501de00ec06191dd002a01b42d48707097614442968fc69e5306ec295821c83c301e418f807103c209340b9816d1e52235444682d7082e3d82794c8351b363af4432c0ef23e9078603881732021077e0f0880303bd216e02f888d2442222a424c31f01e6121c1a7484380f207dc20b92cf032d14ae03c887510e2233c46c888f10ca49e2286c077082e0ca412682d7111a235442d829b83ee017c1dd923480e31434421901520ba3db481e8dab1e2641fc79481f501de093403b831d00be0a6c763884905363b1c02581f501de093403b831d00be06e40ea8fbb220e01c429580fd217a1564860510783ea03bc85fc83511aa21cc10f452b81de14ac1688533a20e222a295c0ef00d200fc856807100fa0bac054857f0b3242f44228541217e42d403385cf0a550a6e08780ef049a01dc18e805f007647d441888d7103a21f48f98015053616a425d851b216a019c2994f2983ea03bc1268077063a017c7948fbb23e206e40dd8ec7109321248f782d10e0e223444588d511b220d4423889500d201c40618351007e1454969484981de093418e805f00fa0bac1768ff3009a029405680c7019a03f41d490bd242e235442480c30b5a42d48b8853380be14ac29988310e0e235c8ef5171806600c4149917102ad14ae034803f0a5642b290bc05f106a2204038829b0a821c1c29890b4908b4ac42d7884511ae21bc45d82250696178a8f8c10f03ea01dc0cc8865220f2364438821e9e53043c0fa80ef049a01dc18e8f2905a2223446a883523ea05e47634f2981f203bc03b807d05d60bb48e08ff31d8e01348fa80a5106206e446b8863033121a603b92d090871434421900d201635cc7a78f0700f2105c07781f7021e21a40ce819703723ca47cb8487220e222c46c88710449441e077805b00f20c7c16b91ed000a03f48118069205220d43bf88d5112e492a794c1b900b601e418f80f923da223446a885b1e52441c0ae4f2981de016c18f8f28a3db01e403e82d705a6092c17591f11fb93ca6446888b11aa236442d884725aa0572434c0ef00b6105c03c831f10ce21a446a88cf106a223c94182d69087143403e805f0652210c96483bb1dee3c2c6938f0900ee07dc0778417049a0b5c446888b11aa236441a8881108e21c444a829b01861c1c2d491ed1dfa121c925834f0eee1d8417582ed1e523c143ba804d019602940dc8222a3db03bc0bc91f51d11210e19488431a7e3d6c77b80ef03f6469a421c32900be01dc96d81f70652496c81a450d8a1a47b49649217201a402c6b98f4f1c860c7c03c841701de00e417782d311222314421808b037a06fc7cb92d782f23ab290bc3bb242e3bda8f6c50d23da143403b81f725ae40348058d731e0e390c18f841700b60bbc169888d11aa216c91a52d783ee01dc02f832925ae363c81a8f0b1caa105c126810f01ca00e416b888d1116235446c88231102211c00a82a101864b8625d851b0e0e16a496fd06525bb019c29952d78652017c03b92d725b7105c12682d7111a2354440919ca5b3081c35452d7865207dc92dd25b1e114b5634d80c28a1b405482e8f6d207a36ac7898e6900be0c7403b824d01de07d4087803905de0b448f7888d1116224438388d511b223144118835108e2254421801500da030c1a8808f09ba1434969c5d9215a42d489790bca3db3d3c7ad8e1d1eaa017c194807505de47b2968c19d259f48ac16b525ba4b63602915d22b10d1485e03b805f06520eec7858d271e12383c0778417049a00e416b921711194b3608085f6913f231444f52cb8ff6200c25844b788761ee43ab44af896e1ff425752c9a0220eec78748b9914222e2963c83d258b235c43152c38b8e168a910c8d511b221ec440889504e60a6c3998350910b00549108884a58304240ad52bf8062141a95ec07f041a4ab295dc20301c14ae60b28122a407)) (q (ReplayFast.packedGroup 6 0x3eb49788f91009a03bc126805f063601e40b78efd03ea4b541db817d1fa24c141759309019203f47e785572606494c418920125f60b5a984c16f1dfa043c0fa805f00f2029405481b903b6077498482131fa618e40ae9155106e212c94d85af007e3f3c2cc8fc0a6134b541db810f03ea31f4126805f00f24c0c7e785991f82201401f849b253648e44188fd72362232c40e85bb23ce16a425d93079f8e1c1c96e5303821e07d42ab92531062215c96288cb02ba06642d49302a60b093402f807911a20b44383888d23d647e491e92530b5215142988fc6a6071a6c33086a91fa54c0620a922b832e48ac16b52ff882a065a97ec83510b64bc47c8804d05a6093418d806d1d46042c432803b106220cc8d8920110a60a6416882d7076e0bac97592fb882a06e48c980a4906b216c169883500d94bde8fc806a9dc71744896483581de093418d883525ae3b8c97b91c102f60bac168888d23f2494c97cccb1213644d42ab9098a5ef3b8c41a804d25e203e4126831b1d7a042c432803b106220cc900885305a20b5c17580a503724baa771c835009a03e4077824d063612640bc817302fe3b8c43f91a123d620e4168886524a64bcc1758ee10aae02a4773c5991dbd3b8e97880f9040a03bc126805f063601e414c91e7076e1c1c97a88311066480442982d105ae0bac20a80a508f206e41a08ee3021600ec9754ee39d123b9c0fa88cb0b6216f476f86b71dc54bd6077886524a64bcc77085570a8a3b7c8978ed4906b4bc47f792f101f203bc126805f063601e40bc817325de20d47548f0503720bac0858865007607d40528831103a232c00f804f236216a47fa91e7097a1c1c96e8ff8a5e703bc432929b007e3b32978c0ef06360bb494b52ef849a0c6c41a82ed1d52042c432803b106220cc900885325db0b5c975d205026520d6077824d06364a5c16888351d514ba687d870f21cd4b9e2e192dca5cb427c38690a1a4724282932ce2b05de4992971c34125b71744070485b90b635528e9c31b23a60b42271c24d06360bb446884e305a1216e169806d10b6366a96bc04d01f20c340eb80a490b7081424c817325ae349a271c24d0636223443d88552482017c03c804510b6138a96bd2d5076e48e43aa52d5a2a621748a7482986820382271c045105209cc09a86db09c61bda969c857229d409e20a848508f10b4e8138f9701e601b46b982d31c860bbc0de803925a3022c957d25b10810b4e1699010a50b47e4929525ba3f24a6a3edc1ed037600ec03442d381e60c6c22992851d5a012c0b78f0702fa409416987db05d603cc0f6883b220e22fc0dc80a5015a03f42bf90230aae22041a585e685a707b492d82d310621f6e957925285a7043c42b920111b20b4c3ed841907814b3e07e859901514b062ac9028a563131c28252af8ab640a294bc24b007a4a561689287a4ea4a6a942c0f303da4a0e0dd927d807649e685f929aa4ef010c1259229811648a4168527180f20bb4125887ca04f409c9385273876e0f348a78f06a4e3390c07482ef23e23ab40df8041011621048fc929b1ae549b68d2929aa4cb122c43e525d899a132c3de525ba3ae453c920915505a220dc002929aa49f4a6c8d2914ea04f409c808523986821202813cd7301de48e496b8fdd009a03e4647810b007605cc0bf929b1e0e409441881f5249e215c0dc815d014a029c31c830d0d1e409c92ac6b91009493e01d810b03ea4a6c418883310ae214c0ad813324970ddc1cc523981de0c6c01e82ed04960b4444691eb23f221ec44a806b04e60d443a09028a46b20448a0522390f62232910c1bf07d546e68dc8864a42f176c2c451f582f23ac28f9c1b901490fae085884287c70f8c3da83eaa3e305e4808484581ee21128dfc1f9237d220602d888090fb0c6c43e51c380ea470a8cfc05f233d471e02f91c6a3cb039c8f2514380a6450a8f7c0792445477e03d9272a3bb0c74936481f80c2207a8dec1ef2379210e1928842a3b703c494351b3863e492a8cec07b252d45de194927ca2e716d48ed517183de4b028adc067255d23660f7926491af07bc92748d58b5a49c2469c07524ed234619191ee919f155c8ad406f80b601ba035c05b00d5065e03b81968533017c14c408f80ea023a048c07501210b5603c82d485a301e4168419980ee06620cec0770339148e0308522811701d4045456780f6159a290c0610a41149e03085268a4b0184292429d80be0a72150c05f05410a7e02f829e82c301740b0415d80ba05720afc05d02bd056e02e815a8acb01ec2b2456980f615a2046c07501190b5e03c82d68ad701ec2b542d380f20b4a0cdc0770335208e46a882290f7235443d485591aa2152465c8d724b9207646b881c9193235c46548b191ae22c2450c8a111a5231e45088c6917f228445f48c5918a2342461c8c51191230646788c29147233c4604875919e21d2410c8d9104121e646c88a2905b236443c4015905a0052414c8290029209e41380149047208c00a48219042005240ec81d002901a6076805b00d1459602d81ed01de00ec0dd8068a2a7017c94a514f821e01748d941e183da07828a3c04f24a9451621f9176a25302048b947f78f7e1fda891c7bf228944660409164a22f1efc8a3510980ce44a22bec0830af902b603e80ac815301f405447018f821c021d8c7c50761) (q (ReplayFast.packedGroup 6 0x41ca825c32300be46c446591e70b5216b4383912d20c92206191824d00be4a6c41891b1119620748f385a90b5a12ec44044ed9eb640d40b981791e163adc01d84ec8bcf455441344ed80ee07d427684990bce41ca440c70725bd179e07c8205064601f42f3806f106246c498191e701ae49aa2f3c55b0d8241ba276c49901f2081403e906d09c703c4191805f253620c498188cb01ae41c224dc06d0936402c7aa8d8100be0c7403b80ef0bce3ac40b78f0903ea043c0bc8f9d11ae0edc271904911023f8c82783a9009605bc78480ef063a017c8258831106620e442b88cb10f2226c0ae85a921aa091c009800509da43ec820863b21ad13b607e80a9052615fc2cc86ef207e154c27650fb85d60d443bb877b20a24c0438c8756a1ab16a48d8805f25661c1c28f904125ba44bc25d903f007e2072825c04b24a648442ad8547207e412c92c90409103017c1249251007a46f44188833104216a442b91b109760574959851d0e0e4b7482044e382de3c247aa81f500ee01f486a84e30196032424084851102435e0be904aa1ab232c41892530ab2413a2f3cf5508a6042c01d85e71f3a06ec432883110664b14429907583c204cc7c1c3790835179e2f3904900763d540778077063a017c102849902e63c240fa924f10ca0edc41888cb247241442de86b72099179e0778f5500ee0c7402f807d0bce3e740f6916510ca121441892c51196078427184150e13032c064847e8bcf03bc7aa8077063a017c03e80f909c605cc78481f52371138e27185ad00ce410224dc5e701fa41d4126831b00da114c97680f3093634fc98d8e95009605bc77b88d703de0ee478b82eb015216647b9803f253620c4900841d05ad126e2f380fd25da41d424d87091f053c5e07980fd049a017c18d807905a223448e9888d23d61c1c3bb91f9247a4a6c92985a9007e14542fb85990a624322384c16f009607b407980fd21f60bac05280a9037216643848f171e4e42fc9084709809605bc87d82eb014a06e407990d50e12435a923c03f2535435602582eb014a06e4079817d220e494c908855b21a943ee0f680f3049a017c18d807905a24a14468888d23d63c9c38391cb247a043c46c85a90a3e14c48744f83a5de01340f680f301fa4c4c94282eb014a02a40dc8599217e4bca2f3c5e720ea01b47c18d3f1f0247fc7c34f838bce03e47c180e320ea0c6c036849b03da491c0b7817d25e247fc07180c9019643ec990932311014bc618d8f2521ee043c46b83bd077218d487c4709807e441c94d46358ab6494c4188857236223648f386350e121e9a923d24725e14c96440855726471214929931fa60620c298ac4c722b14bd62638500a48f4c4c8ffc0e30192032c18d85590efe494c41891ff10713e0e41a8f388bcf41d4126805f00da114c97680f30bce34fc7c0931b1d2a012c0b7817d1dee3e0c0f78557262e494c1758837014a21d492345e7a5da41d424d85e70096013497745e7a5ea05bc0be931d05d6029405481b90afe03cc98a8f251e4e4c843bf925324c2179a98ac0f3263e4c54990c5590aae43ea98fc0f321f243dc883855b24a54c760f680f3049a017c18d807905a2234498b888d23d61c1c8fc923d24a616a428a853121c94bd60f680f3042e093402f92ef25e24c5c17580a501521a5c0f1844d1fa14bc64318edea5db41d4126831b106a34fc79c92f102f205cc0bf8f451d2a3bdc97a804d0076219408482eb106220cc052920110a606e4976531b849a0c6c43288312362480414c82d726330dfc20e5317863601e416891d3111a47ac8fc923d0bb2494a977d2f125de06ec7545315a20e494a989c8631dc94c460ae885710a141d61698f4ea0e316bc83a821320e14c2e3218160a0eb16a42d880e1068241d2935c70d0e1e41d4971906489c716bc2718213209947ce465926a89c716a42d880e10682414224dc2d300da126c06580c924ca1034240449b80da0b4c41a84e302de012c07981ed049a017c18d80791892349c087817d1ba247cc6e7849b109a478c92091cb05a205741758639014a374c0ed9132893749940b78d27021e3124025824d06364c2c17580a50372076c0ee922b100a105424d847aa61716a412688d123a61c1c3bb875f1bae4c061a08774a3e701f403c8829109a232c920886f05a2087c17591f2905316a42d785ad0b62374c6e18dd70426019c41444e383da093418d84e31a1a06ec08593012615138e0798217049a0c6c68681bb0216138c6b1804d0a660b4417580a501521a5c0f1844924ca0c6c1268d0d021607b40dd930fa456105423d530d82ba490c0cc453383da14ca42dc85b04394c2e06480cb090649961db83cd25aa349a8ffc89b23fe4c0a7e8c7570dbe1bb4149485b890a11ea41ac2d3049a01e4036845310b603bc41a8fd124c94c260bc8e5ca60b4a6c01c8e5ca60709348d8920125fb0a6416b83b7252b105423c4fd1906a216c07782d3049a0c6c7e881791cba0bbc01c9294a50b03bc126831b11a20b448e9888d0e764a127e8c83510b60b4c7e880ef049a017c18d807902e605fc97a82ef1bfe383c73d810b007621940fa88311196215c8d8881d0b5205748f384bb0c764bee38392dd1ce14bd6126831b11a20b44383888d23f24bd27e8c24d0636397475e82ef10ca49d41684835906a216c169806d25fa) (ReplayFast.packedGroup 6 0x110c87d4f4f8646093403c805f23c621348fe924125f914ae102849d06660c8c12681f5021e48ac20a8479076e4b52165c1dd064601b416580fb01fe34fc6d58d5519e6323c20b81bd0a550b2e1658d3e9d5b017c8b8885f2342454a165c1dd06460b2c7568c8f1f2e06f46aa4ead849a3ab46d59221248a3d3a756c085064609346d5886b082e0b5c44691cb053605b469342cb83ba0c8c75682cb191e3e5e6d58d55082e14ae295821e9e9f349c0b68d0c9d5b0774191824d1d5a0b2e16581dd0646093403c805f1b5633cc20b81f700fa0b5c44691eb239648f414d85a91a4e018c95d4f0783ee07d47894ead9b56355420b81bb05ae343444691cb0536349c0b78d9a991f07dc0f68fba85ab06e40528d55009606ec68642cb80da0cd43aa41dd9e9e35cc0ee8e4305aa0b2c7cb81ed01ca00e493c42cb80da3d3c8058d7303ba390c16a80e500723ab464780bd253620c441992c5107e022c1658197021e05b47834c8f80da402c0ee8c8f1c853f763c788049d5b3d3c6b982d501ca00e4756810b191e02f47ee929a991f3d3c6478d72a02303942764fdd906220cc962883f032e0b2c0454c8f85aa03948318fdd0576404216ac1bd037e3e5c8f88eac83bb01b407d8d7300b63d3c03b900b191e406c7cb81ed01da0b5481490150666452c01b803d007e00ec7ee90191d5a489c18481dd03b602a44028599093e408c1b992c10f16494c8158831064e16c4465514b81da07b493c51078d262012814d02910624a6c0018005108540a620b8325258a48048b2800f05ad0b5607680fb037206ec9138ead1fba012c125803d014a4a6c1758831252e215c9008319064a0b5480a841506be11fc1078f07236a453a80dd01b20214096102849d06664b5c883501ba29601f46b9900b1e9e01b481281d51d5a042c01d91ed10624a6c03780f1204647d44219015066608148ad901b0a8e40a28fac24b05763f728f6cf4f021612a48058857258a459480a8333040a05cc9398f0708f207d497f5165882e07dc0cb514b83724044812c06d1e9e402c8b29015093a08141998d73244e3f7401e807d02e605fc783902503ea043c8f680f12046452c8ad806f203620c431d885702b947b692791b9876e12028b2cd73244e3f7401e80fb064a105c8f6888d23f201bc808914ba052156c0bf9024a20f11fc24090fb871610e285fc46f01c1428619982132559427e109887ca13b092c168922304e5426e3ba90578dca1d5a24dc76b01c101b624d806d20ad41d6088816a91a30c8c46891e705d646840528839006e01ba825c03122b140d610f808d201b20fc438406d893601b481c4fa3a4ba14127adc039037a01a278bc5d326013c2e1ef83d70f793ade2e792dc9cab0c74386877b0ecd21f61a0914a908b173c29848358dbe1d5a3afc85510810b4e372872c80db126c7b082d3049a0c7403682ef05a2223c43a80e9106a07b4271c1bd043d01b624d8f610936397441a82d3093601b46cd81ed09c62114079831d1e1e083c3af80cb01fa42649928eb68ebf083c02580f3049a0c7402f8e5521321d7c05280a903721664843803f00d24a6c24288312362454c8f383b725c91d7e1268079063a017c17582d110fa474c468888d23d612148fe923d22a61d7c1db90a09cab012c079931705d602940dc8e551d6f05c484d4e558aae42fc9294845908a03f484c91ff213d2116271804b03da03cc4228f1705d6029405481b90b32441c9239086908b07b40798079063a017c84c931d05d6029405481b90afe441c422929b24a6427401f8541210e423c440c4c710c7173c8ac4635a10e166484c44e390c63af224dc49b09c640347ad90351caa01dc8258fa303da039c6c780390c6a3adc0b788811e154196073883710ea122410e506385e249da825d0351eb639546c7863502f23ada31ac1bf021600e4072824d06464a6c41888332402214c16882d705e24baa271c49b00da0b4c18e84e301e618d47aa8e1d049a0bbc8254635a0ca18d47268039037a07b4079845300d24a6c4188833258a214c8318eb102de3c2408788d72216065a831c10b20e918d618e824d0c6a00e4831463590c637fc0b7817d1cf60c740798e0f021e235c1dc83bd0c6a39f286bc5c326294356126805f253620c442b91b11196207446c91e70b5212ec28f92faa0cb41946c050738b0e0232838c16f1bfd41be1db8478a0cb093418e9064a0db39c43878e7ca0cb03cc67982ef037a14cc168506381e606f4177922889c70b4c18e849b09c63d5470e824d05de03a4825c2d1111a47e469f84ed80724a6a271c2d3093601b441a8e4d1f3a3604074831d09c605cc78444e380724a6c41988531062215c24c820500ee017c0fa810f249e057446583b70772138c82490d5049247d40df83990265138e2d8923920a10b4e7a782d32015126e036849b201a3d6c81a8d8f09da3e8c271906d01da07b403b8323049a114c825929b106246c4900915323ce0b5c1bf87d9078601dc440c10f1101412e07e8323049a017c01b803f20c6166405482eb05a2234444691eb0e0e47e491e912f24a6145483248818646093402f929b106246c4465881d25c2479a271c0ed03da01f44408f0b041e05bc75b803b01da07b403b83230fb64a6c242883109c6032c9814881821e01dc440803f20c6412c41892530ab2)))) (q (q (ReplayFast.packedGroup 6 0x21d41388197082a11e4102821f1f3909c60dc80a505d60e6c138439780764a6c419885310624b147aa810b05763f8c2328133072e127c7848173202a3e7420a81e0893f00ec94d8831258a042c22981f50836065a232c03b092e0ccc24f81bb1e123e74927820523710b2e0c79039031e07740ea806d1eaa40f41658e4d00724a6c4198853107e07dc02f8077065220c446591b124fe3c2415d8fe304924acc28d8464859740f41658f548983092492891a30531127e0b98f9d037611960b78eb0859703ec03e832903ee49fc784806300ee017c15d8fe3209e092401e9251106220cc8d888cb105a4acc2d487070e1a1c3c8289041066a038410182111f3a41342d790490f1a44bc81f86f504e60bac1b9848500d21f6c0dc91951d6109d63d887f083b70e0c1d641d59b02063e0ee806d0596063c0ea81db1c3a00e4191824d253620c4900827483b707547b080fb06660c8c24b82bb1e8a49440ed883103d64c0a0edc333064601e402f929724a20bac418837311964c0c6eb82131f0907560ed81ed03d60ccc191824d08ca07547158039253620c48d8920122a60b5c1db84150905075623281d503b607ac1998323093a127a232c1d503b6119426284c089db409480044c181f601f40fc81ed017e07ac199832320163f4c03184e310fa42842e78fd71f9e3f1c3898541103e479a232c1ed03d60ccc191925110624c0c24e8fac83ab076c0fa81eb06660c8c24b93031062494494d9253006e00fc01c803b03aa41c470741db83b613042328453068a39747d684891eb513060ed846506660c8c24e8205093f4c0c418930488cb0934191851505ae105480a846505760934191851505a213b424f883710ea3e44260821e89db0c8c03c803d05e2383c715810f21a9127e928929b007238ea232d015092e0ccc1918205260611e415d8831076e494496a8f0483b7119419181db1062093490082d105d60b5c20a883710ea46c48a983b7093e3eb427692831d7913b607d804b014a06e442d44e380c6083c070449f83b620c48d89153076e0c8c126920105ae105490f41dba4a24a6c9298037000600fc01d81d501f60ccc191824d1fde489c18481b9015248ac34b841509c6076c276849f06e61e3c23f847b041e0edc84c92d50ab23c9a276c4ed19a62012276c5590c69138e7728ecd0ab23b9a0eac2bb03aa3fd47549005098e156c2ac90032002189c2cc850088cb0ccc191849d040a4c7c9288465098b40947f74465a4a2081424e80fb00fa0ccc7a792530b52038403381d585763fe42a39004831f0b2c0ee806d031e3db40ea84c509c6119441844e389da3872262c2cb031e01b40ee81d51c3a0c8c126851504eb0b441788f4505763d820eacf6d04ea07c479c84651062494494d8f450076489c0ea8e9488cb0c8c12691b12402454c23282d684eb3db42628f391ec20c8c126827509c620c441b91b1240221d48a9926305ad138e92882bb1e8909d607d8323049a06e49138f45252e494417588330156029441688790afe012c0278e951ee609d47c344e18946201213ac03d0dea154c13a812f09dd13167b08f6d064649fc0b98ef6898338ec0de8f9088333c4c72e41939c1e4884744418f85960774191824d00f2017c0368f0702b2138c0fb8c8f083239a401c929b106220cc8d89201107e214c8f382d7031e064c0b6808d103a3b1c36d81350bfe1384262870f218110660fb8c8f0646093426091c11d8e00ec20c929a89c701b40ee82cb1e0e0c8c126807900be3e2428a82d7082e39a401c929b106220cc41b91b1119620fc429887523ce146c763816d09c63eea28dd2c50a351456191807900be22348f591f923fa48f494d925323ce16a401f80390a2a1c1c736912d1ce13e2603681dd05963c1c7c4907f1f1205647f98323049a494420cc831236248048a991e705ae1f6420c83c29f130c8c126807900be105c81482d7037222348f5922723f247f491e92512536494c8f385a9007e14543838ff5225a3fe228dc10b037e20740cc808d026a1b6c28d860509c21312789d2211d793c1e191824d1e0e3c4c20b902905ae06e444691f924a24a6c78280391f113c1e1918f07234e0eec83f810f20363fce15d8ff2a0370c8c8d383bb049a01e402f803d24a220c442b91b1119620740ae91e70b5212ec28c870725ba42d27c4d2271c1d13061758309252e3fca165c1dd00da0b2c2608d3e9baf16f42d78f890f1a3e02260c323049a130406480fb01fe33cc6aa81bd03da375c6938d9b02de40546868415021648aa6ebc1ed06660c8c126810f2456105423f84971b35223e19992d5076e366c24b847889830c8c12684c11053349c6cd860382de4054686841505ae223c8db81e102e63552260cd9b0646130467985331aaa06f483182bb1ac514ce295817910d5130624b810f03ea0ccc191824d00f2406c6aa84c12456105429982d105d60dcc93284790426374c8df85bd0b5e375c3c68dce8983125c80d8d5500fa043c0fa8323049a01e402f81b905aa06ec91382eb1a1a358c168804b111a47ac05391cb247a453c0ae8829077a0ee46e785991b6e0124411860309821e9a80dc1f50666081429581b91e9e081403e8c49066616a441480e11b9e005c89a830b0149406636f86fea02b083c1998497079a11e2805c1ed03ea3bf27cbc47f0902) (q (ReplayFast.packedGroup 6 0x194488a4ea38882201274ac66b13f13a268b589ea9cfb1f343f54e7b847608b40704e718cb61b1a736c64d0fd539a60a3862c9cbb0d2c17b4e4d825e071a71dc6510fd532e603b807b0d0a1a3465c4e2b85c21d4a707c6df0e01375e221897c9b570b842194cb993b2223c4fc4cb192fa24dc64bc3790841323e20083b498eb0d7c25848d18b8a17d4070488f8bfa19aa43ec339085e484a43dc05f115a47848d091e300164aca43cc6890d0121ae02780a690d321ac0fa886890d721ac77981fd1edd21ae0fd81f703fe3be2434c1f903ee3c5242dc4c30a8e1b222ffc201047617fa414c20702024aaa3edc05d0c8645cc8ab81608f1f07040454469863e121c234471f807e03bc2a9806a8e331b943a846db863e121c426889f08d11b3e34881e88d93148c31ad2a100d51816342868f0362006c0534603841204640d745ff8cea2242299c7790e161d9a296c6cf0ff61b22295c08b201a087a28dc3fb02d514560fd83bb02b514360898201039606ba277c1af0366048433d44ed85da092c8e944c5807a01aa24fc2d30ee91066376852c822f00c408a811725ba0e5e38c871f0f790b5634a880484e306f483141dd89a613443de418f889a0eb2061c079064a105c90140af8d1e167a036c06d03ba063c05980af192e360407680f101ca3e748248e4d04e23d540618fe3057640e2061ceb1007601f412480c3066608148ad9041209e151c387806f03ab468c95940c3849240f40c980c31e11064e1dd829b10ba0a62057c18f016202cc0ee806d03aa03b407880e5015e31d479c8f811c3a064c74a8271a3820c2c89a419380fa00ec0c98333093a08148ad93031ef220c403785471f0d064e7b6816f1dee05cc7b0416f877604248a9885d02b502be0c781d501ca03b405981dd00da02bc71593091bfe05bc7348205093a0ccc01d9303106201bc72e8e7d0ab605fc73d416f849a105c16b888d23960a6c0c98173083102be0c781d501e203b405780b10166038c0ee806d04e20e5c24f8fcf1f5a093424b816f05763bf47c8810f25aa00f41db82d503724c3a24fc333093a08148e0817926060c2c1848fef106205ec01e92f900dd0e5e138818f03aa03b40ee824d01660e5c7dd841705ae22348e5829b1dfa05bc7d64397849a470417582d1111a47f48a9816d02f20b2e964907e84e3063c0ea81dd00da09c407880ed015e02c405980e305963a8c7e78fad0076042c199824d092e3f5416a81b92456105480a8efd25aa0edc23c80dd072e20c4428806f026a154c2a386131f823f1c027859925e90e5e126805f10ae46c440e815d23ce12ec28e930685ab0ccc24b8fd5072e01bc16a88311dfa083c981439780fa154c2a38fc11f8e451c8ad42d5849a017c03788d110621c1c42b881d2606057425d80dd0a3a4b747e342cb81e202cc1658ebd21320ccc102807d22b602cc24e9303106200ec037810b10a2093405882d5037214ac91581351e1e1054658908f0c2611e429d83df07ae131484342d5866601f407186bd0d8a1b040c384e30bd202ac1858396859712741998205260620c403e82bb0596042c01d806f05aa456c24f817f200615147fc44c5809e1664253d25d0a01127e199820522b605fc102849d066609341fd8479082a0b5c8f7888d23fa479c97485110ab643a216ac173040a1274199824d09da3c9496a83b708f210540bf82d723de43dc44684bb0a8a47f487291e70e0e14ba165c20506663b7c754915b007a3b54037854502fe3b82138c18f03aa03c407681dd049a02bc059805f04e23eec7518fcf082e042c01d82d7111a47e48fe8823097601bc8f385110e0e4b9c7e34271831e075407880af01660774036827105963af4085803b05aa41fa1f5c4ad094e201216ac24d00be105c16b888d23f247f4411806f23ce12ec288870725ce423a165c173016603c413880af0596042c01d82d51fe6093405780b300be43041f5801f009e42b42a9806f106246c440e91e7097a1c1c97390b487d732e41f580b301c6029405382eb0b32427437a90ac87d7075c89a42d5849a017c20b82d7111a47e48e591fd104601bc14d91e70976144438392e71e350b2e763850d1d1109c612690bd082e0b5c44691cb05363c940b9909883ab34fc0c781dd00da0754165827119e6039c6aa8d9b02de14cc69342718596366c025812502de349c0bc8d5501ea373c08784970576358c12680b10166038c93292d507724c3c0dc82d5014e0bac2cc82d11b6e2234024887b04e10e5e65888048597093405982cb10d633cc0738d550a5620a2165c0af016202cc68683970596366c05980b1015e0e5c6aa810b049a48ac20a84970c06349c8da8eac872f366c8128d63008a081408581731a4e093402f92d5111e0ef41dc841505ae21a444691fd1046479c36d86050f4d07560ea81dd031e02cc6cd816f072d07560ee824d03aa36ac1f58d0c872f09346d58d27082e0a6c90e82d683ab366c0ea82cb9a1a06ec6aa41d582e636ac2868d26831f0774036818f03aa0b2c1cb903888cb17f43334397892e0ccc2298f55068a0e5c758816f1e1207d408784651c9a00e494d924f10620edc962849f032e10548328479040a3e7224fc1bd02f23e72232ceb102de3c2408781f5092e0ccc07d82bb00963f8c124803d24a2493c4188833106e0edc1dc92c5105a) (ReplayFast.packedGroup 6 0xbbc178841d1eae3cfc1dd82b51e9123de487866524ee239c1218f33081a196c72f89e50ca6269a473d2590d1a1f0c402844511ce0dfc3e7920507364a143f58261024a23e4326862d0f6e1c02478c24309711996487840d24ee199447888f511ed271612184b291ef0dfc3e7808300fa020403f87550eae1d6c3db86d30d0227140448e1503223a7440548f58106020441a807d005a006495d48f191e21f3c71d88f48ccb243c20692770d1e1a14401837f0f9e23dc746866491ef020c04088f1245623da332c37f0f9e0344041807d010200ac03f88350eae1b4c37282b300da271404487a71c2a19944e989fb13ee1cfc4e3c4eb0ded27164e287a70bfa271a915c5fd24561d5a972c4eb0c354b86041808110694b7e34b85a2a5af0db43cc52d58d32460a964c75b10154b06233880a9d1b103406880cf10320db424184b092331da43c949159d363a340de8df6921f243c3e787eb1232194c48a52bb8a0a1692955c7cf0fd14a86223807d01020d9c189529786ee0e6a93bc44900fa01fc93b5291824a079a945c8c510994a1613592048ac315842b191ac9fcf0bc41768e509c6b38d41778fe6a507020c03e85ef0b4549de348823d03c93cce041807f0d0e3cca921c12507353cce30386809c4b112c7124e9d88ce256a42dc5b310b5389614083149c2f385c9218e9d037e389270bce171e6549d63e28f26a4e701f403f8691046e0792935c4592305499622a848aa4c700a4067816aa4b3034c068808301022064923d09b0ea93f5e2238fd69ec717f430e4e8f900612e272fc07d00fe3d8c72f81bd1f61385e74781c11c2d490e0dd81bd1bf138b60df8e2ca4571b4c3d35229a34a056a911c04f0151096e12d825d0f7948867ce844f014d487e2d984c30a4e4876948856a903b017c124881ca42716dc26187130a4d480e0879086a3ff01ec2da88caa3eb0ca40ff91e2a3e303a40798ce4a3df05241da51ed81f60c0405451d3841610bc0d751cd81fe472610280e0a38303fc10380e0a37f174429851b9865e0bf48dac25305d142f67e590b920d246d410290bca36b12a424c905a97af1d0c39f8bd6a2cb1ce439e873517a5452e3ae8bdaa28f17f433449c9a15a038403f8438933f451c4cf84e91391451e27584e51355445e2c185811bf543ee1a584888c6b18d429050f7820203e470043c58b5a150431a8524877f0efc3cf83c4a1cb1df427650d58072160c04650c18e460aca0cbc1f5021e065a85ec33308f142b6040833901c14266084810f1bd5423e4108832a10f01748e4507f821206fc0fa819724860572838d275059d41961779063849a0b3a828c0550069413e37387e10f7941361b2844701360c4a168c31b04960bb416850498b761c2c291503f8efa0d4a81ec209023205aa49bc5c9126d057e0f791cd02bd40e61c1844d075d40ae105842f067211e2814c42f22514096044858ca047114c80dc2c90865405607d80a8a01b11ac1c58432a0171a5c05181e8a00b17dc36650038666120a7facff5097140062e991389ff3197c3fb48fd84861a3447e4ff5a1421b427f9c6d50f4d3fbe36a86f89fc7197c34886ca9faf0d7c25c4fd5881e445a7e9c145075d3f3e14083ac9f8f053420183ae9d1320544024cb98d1a2012658c68d0c55142608981ae82a7054c2844a178f6e1bfa0a9c1530cbe285a4f5c33909012766303862a93670cec88c450982a6285c4098508926f133c96e48fd8da21b2c25c90a10965142665c850902a6285c3df88048a13142447e81251366200c49b87b30c5627ac4ec8a038bf6193c30e493782a60dc450b491f81460c5a284c509123e32e40a98a170f7e204c65888048a1326cc26d8509126e3a244ec493782a6285c27b8a031f8e24dc4098153142e10248a04fc780ea01e47e0c26b05f127363d186fa8a13273426d807b00ea162a27fc4ff003e14227ddc5930a113e7607e80a89e8b013c2c98e95899214026ebc2611c1d23f60a98a17102626cc74a89d919721efc40289eb0bf6193c30d861d09b613a45018153142e01d403c8dd7196223f448f812f05f224dc130840b07621ee43814e958d1a3a520a9c1531e8a1a344ec415382a63d144ec8ef90c9a3a5674a862c9f231a1c303862c9e8b1f247a287ea9f131e8c37b4f87870a10e2336c69d0cd93c6e30386309baf3c6c6eb441f88b2107a7c2c07500f239727c0c28907613dce40c836d0f253dbe3e48e6c9edb206c3634f61902e20127aac69910113d3e1bb845d0785132e3db87010dfe015426585009e8b19444f54f27888a20124fcc3830761258e27b870282a7258c4fc812500ee01ec03a888f0cd6071c4ec87a502a623f24b1cf27024a258a4bec2e122c1258e342807700ea071c47e8f1b12fa258c0d391830d3219f279cc73f0fd13c9e09285f90c0e27644f58f258ca218724c8c6df0ea1258e22986850886069c21a87af071620144b1881b08ba264278dc07700f21084906841f06f2258c2298459126e26441f7844d10363c5611e84b29e271a242ba867a9e1f1a2c0d3867c9e130dd41cd4f078dc600d2782c7fd0f213a5603b807b0bf2181c74a4ef98f921faa779c81906da12e2773c33908fd3b8640c88049d8f18743ce87ea82a7054c1cd89369d7b1b8c3708034996301dc03c8441089632c2758c40d095d3ab61ab928a9d53))) (q (ReplayFast.packedGroup 6 0x31c9938d3725d2364c1b982ff01ae0354032805907f611e49ba936f1aee35646e88cf71aca350c8f28daea6eb019c03280631a4a35c46a98cf11a7a35fc6d49373837a49129b7c06500b2150c6bc8d5d1baa33ec6b38d451b62479619491e49b27019c6c94d3781ae031c22083731a6d4c9e0329326a3cb01ec2d991e4a6cf019403185431a5e35e46ae8dd51a8a18ec18e81ef00f616cc9014d939b2a36342a18d929b13111c18b4d3780ce019403180591b1a35ac6c98d4b1a3e363c67581ef0c7601ec2d980e702be362421284231a6e35ec1919202a6bf009c00b87c30f8214129aac0671bbe37242a18de49ecb009c00b85970c5214026d0cd031eca4d54357817d1b414d566818f6526aa4d7c0be8da293ab144c48b49c3834e0e2c21a499f933e270c27389d4a6bf14fc9af53559eca4d9c6814f659a063d9429d85530a9a136c03393550d5e43d29aac06702fa4d527b2cd0300ce3d94357817d26de42449b8c54721494dbe033854126db156484b4fb38ab243427b2cf6502fa05ec7d94f6580ce3d940be90949ecb15042a390ff0d761afc7b2862721c53d9687180ed004e005c28285010f8215fc2cc880502fa4abc7b2933d1cc14dae6d185391b2d4da62a990f0a6cf019c0be8d988f3f1e7c1cd4edb9db6155c2ac90f09db743ac2ad90ec9a07019c6818d0b1db63b5c777c5591db93b6e68180671a163b6c76e855b0d5e3b62681cd030a82151c2a28eed1dd61abc777533d837a3cda689cd110a7a343a681cd131a0e4cf4681817f1a2214f435b8d0ea67b344c031821703061abc99e8d0ea6cb22ac8f0915523c600240ae53638a7236e26e0cde70a7237029b0c6dd0e01479602191e494031cf43a18a00a6bf05f46ce535d880e055a397c81925051cae39787b10e553b0675d85471d814d6e0339359a6b2156c2a29096a6b3424c2a390a8a6af4d5c2a9853b212d4d5e842854721194d56848853b21114d4e0068526a55f0354011801703a24ba421f81569e6f00e4957808c8ebf07043af4e1b9c363cdc0df8e289c3707040dd8e1aa6a3215c0ad534f8f8220129a6c7c910114d2e2ba875082bf0eec194815ea693028c2d3534784924c6a9a2c44308fd4d0e0fa9202941f17f430d493f81ae035424884809243248449f826b141d34066998d0319be06f46804d33a68633940df8d32a68707040dd8ce2a68309ac37e475f811a1d7c09a533f80ce366429f8da2a67b019c68a853f1a151b2600980050d914cee03380631a5e14fc692533980ce357429f8d52a653110c99448db888e0d9c25c43f98fbe0fe446d4297a4a220c414b88caa66f495c1a853358fa21d744045333854221740b053318f1a0b12997c06700ca1f74169532d81ae0354032806307c61f7c1f488db071611fa995c45d22f1402e227900aa6531a2c0d381e2a64f0d141605325887e2012991c43d09694c863458804a63f1b743965267906e22ac2a09266a63b1d343a7872688d307c4234531b863a467a40fc81f25654c161c592c7888210d2839c0eb03f206fc3319073258e4c1298bc4bd0a6e1482989c24925ef0cac95948bda5ee22f2987c5d125b94c363728758a613164c983c4c90af94c1608581bf033119d633a81b6916f159c3b388c5116d4c0e05280a9224b110c89252ff8cc6067297ec1f5021e058297dc4d70f794be633b9136a5eb0c8c15052f380a6140a978c11d02d54bbe33081b9082a06440d98d40a5db07d408781bb26194bae4508766a5174a2c3b352e983a21422806c43d20194b9e03192bf8486060a95dc1910cd14a0e21e8804a4b31cfc8c7515d90364572915c6090a05415e3d1839ca0731e7430e4fd58d221b327e8c3f320713e2639f8f5b8df21e6c3f4450d8c0e1adc360867d0a1a3e427abc20521593d463e487e69e9307940f1804b015126ce36f883513661d427a3c6dd0dfd3cfe39b8f278daa1bda74ac7010dfe015474a4ef19f120e6a74ec7fb0ade168a746c01b257d397e22e848a9c27196c7c84e0b809e02b24fdc0830102415a4fbc3450f0527961af831293a704a403e808106be0a0418849a785020ed2094c1290bce261c47a894713061f3c04180810fd21cfc41a897a83ab075403548f581a20db420680cf0906090c25745e7881a179a332c65f1fa904a6206881b0ac649dc3328129081a249448389a70d1e274c4ff8f3311e9274e93b890703221a3c492881b01060064040802b00fe20d447a8a130eae1f0c372880513822864222873712860a4c1358f46934f020c03e808100fe273c044883513a6269c4ff49d39426273c06880cf00fa00b400c8f3313c2141c24184eb08ce39924d3c1911c29256e1b688190f3125562ed878092a3020c03f868b0cfd243e0f68f5a91d3130c8d648e7881a236e40a87f08ccb04a4206896f0bcf20542b1c7f1059b020c04087b10ead04a62069263010601fc48792770cca23a447389550252256c342867f0d02256434c85f90f661edc3e686510c9220243f3850b0e161d6c39389648253255446d807d00e6020403f8191111e23e44a880890ac6384c70581c7038a0b3409681290bce45c247cc68f11e923de347928291cf206c3e18f330d1a256c0c8808300fa0064040807f1ea238541788f3f1e4e3f42332c90f24c6103493b866511ce0dfc03e807f11ee06442108e151de2) (q (ReplayFast.packedGroup 6 0x1e241de85470a8a340c47090789a07019481743bd8f12019c03283bd203e156c81043bd8f12019c03183bd13ab3c7c2ad8f22877b1b143c48067077a20b6834855b20d50ef618e878901de07440fe882d0d32469c93f83b7077a27542ad863908261fa44f849d580ce3b6466690b913aa201450ac0d701aa206c24048e18b7201640fe864311c227b6077831d1196421c418929c93d320c494d482da6b61e26033882d03a2019c4f68dc700c634ac32180651aee313434c8a1513aa378438789e90e5620143c488131b0927b60e88699142a275469b935f13da20144098d0293db34dc9af806700c634946e588050c72204c40b89ec9a27150c2a78db493ab1ff44ea4a1580ce344a362c0670d8a2854689cd0b1a22150c68a4a158d8a28542a385451dd928560338ed90ab63b7247dc06711f6285476c85571dad28562a285411dd123ee0338d131a151b160e886c500ce23ec9ac87fd0d32275247dc7fd0d3223ec4eac1790d9523ee033882d9b32367c2a18da28d8b018c362826326b6310489a818884c7019c131882d0a8a1504851482da126155c84846c58d8a09ca314c06711f618a2362c1d1105a12ac3fc80d901ae031c7ee85f705760dcc40986c50afe0bac50a8d850946151c2a285991fb640244ea8e809b0b07440318d031a56378432189ec9a07074431b8543231e27c250ac0c701b217dc0338063142a371c6928dcb0c7227b64f6874513e128562bf8067123a166450a855b1ffa3f2c4ea8e74942b019c7e68fff1cee2756076803d24a248dc047491d923a43342ad90d0923b15449b4482d80ce20149af93270d6b128c66685511979128e29d85470a8a43821d3cccb0a9a32f2139c06704e6233c1d3891d1b890e9e2a185451bb909ce139882d123909ce0338dd91bc107466818da103a209cc2a0853b0a8e15141d38a1521fa150429d8545074e27542a386b500ce20146c2935901ae0354063806500c6128c15d90091fb640bc796803d01da07bc94d8831106e46c443a821f1b260dcc3c691030e264c4a6c9c44106164ba474081bd1f190e9e1d390df0d5a436250ac1d104e615142a08d031b421ad450a90a302f21b426c3c24d233d28566818da103a209cc2a28a151b0a151c033806500c64d647ed902f1e5a41e407681ef11ae0c7493f83b7127e431a6c2c6b702f2429a6b2c26b073d285629d854513aa1ad440249d5a6be330a47dc545105b151c2a090fc84e736840e880671db636840e888fb0d6a0354033806500c61ab435b89d521263c7c80f8fcb199a03b40f790f1100a09cc834831d11ae49fc1db90b9092248e43c9872b21e61c343bd8a1484e7019c25182bb1ffa00f40338065203e035c063929b106220cc8d8882d04e60dcc3c690f30e1a4c4a139c24905d60bfc13990450e6e277619191e693ab36840e8806726b207442ad8da111f61adc35686b500ce3f3466883fb100a275449f90ba93ab018c0338f2303de03b403292492041272e329864f13b923ee03389ca8d6b019c47d891d0d6a272e877855b21e924760338eda91f715042a3854522021ad487e41d19b42019c0e88dd91b96019c314cdd91bc2019c6ec853d1bb90e9e01380170c520c0e347850084c7019c6cc8d9f0a7a36720e8cda126aa018c35b81891a0636849aa86b70d6a1ab406c80d5018e019c03280270046005c18185f704c60e9c2a1854f188e35c46a98db526de14042818cf1226607443c6872b1b9a1c344e5814711f602240de891d121734f414dc441035d07460338c4722661adc6a980651ae2018c69280d50046364c48b840d050a0a6c69e81d1035e10a42128d7f07f636a417783bb12150a6e073806700c634940f780651ae2035c06a81bd043e21cc43891cb235e0a6c0cb8da9082a11fa48bc06505810e9e13186b50d5a019c1d38917264e4dbc678853719dd245e9af936f19f50e9e0328d7904c6019c4ea8dcb26be031c06c85f7226601d435b806300b234bc6ae863b03de039c48b878d1bce0cac2dd8713074d245e35b8d5d01ce018c697863b0d6a1e4c6ca8d651b0a361c17789169b0b035c01282e908521d349b34d658d6e35740318d2f0c760354220844f25d235140de88f29ab30bcc8cc49d580ce24d66e585371b7d0e9e84393650022149a131c0671b8e36ec35686b5018e03642fb8c4d26de33dc01380170a06378435686b526ea0e9c35b8d5901ce018c69581ef01aa098c175844125d2350c0de852b00860a146b2426380ca35dc0338dc70e1e1ab435a93750d6e3564073807500c634ac0f789d51b261e343958de30576247449a832b0b763594131919e93ab01946bb80671b8e1c3c073807500c634ac0f780d7004a0d1418e879313aa0bbc6c282e90852110c3b48d43037a23ea4eac77700b227548cc5375989a20129b7c0c7002e488440243039b42019c181936f26e7371c6ddcdbb0a7237829b7c3031a6f019c69b8db50a9e372a993c067189a311c29b8c44a3cb31342a18c469a6f14dc2a18dbe8607340c6d093550d6e03540118017004a163c2cc935f22660e9c2068d370576364c993815709ee0a4c181844125d24792993c0d7004a113c0e8844305d247968f880d701aa019403183fb08f24dd49b38d2b1aee356467b8d431b0a4dcc6d74d379a0636849aa857f0b1e16649af840d226617bc35b80d701aa) (ReplayFast.packedGroup 6 0x22e0338027002e022c30986190caa36d428081d910a21a3c0338c470122201440989f08123019c0318d25021201946b880d500461294438815d10b247ac0488d3d035e20ac20a84291b5235fc194824d05ad024603380631a4a04240ae885910a620fc01380170a0215fc0328d71018e01dc0488cf11e8a16640528dc31b8a0c1c18585ab1b1a341c07b920281230424020907f037e0244099841505d60e5422841d98116184c013801700ce18646da85010d2e076411b806719e204946a981e901ce07820ecc027002e14040338599119e3712045c06700c6193409280d50046242c0458cf103b234f40d881cd0305076603380631a4a0494485808b19e219340848c4701b2031c00b81f502ba21648d781d9014e029442888f310aa27444f1863303224c244bb8dc308824bfc40286b91b912156033859b0b3a37142a48db490a3018c326918483b3019c0318d25021207d40ae885910a646bc0458cf10c9a049406c81b9026a06640238db52612370c3318dc90306019c62381d903ae4952045c06700c63494084808b1a7a07d498888e48117010403380631a4a04240328d7101aa008c0d881b7037204d4428885510ae210428a815d1b5202c4217808b1a1a35fa485c64d1f222742322c06712ce371432288cf1b8d239602081bf026920ae06a8023105521c603380631a4a035401181fb03ea36a469e882b839e10940d74303804e005c34683028c8b019c4b38dc51b32057c06c80d5018e009c01180170cb6197c0bf864510e21aac342868f0d2237240d885010afa029c69e8db51b8633c402390728c8b057c0338d9912ce196c0bf896b1b8a354c07a80631a4a07bc32f864d021201946b880590d62372432285af1056087c43991cb22e214541db88e49057206c03380631a4a07bc4b38dc500ca35c46cc815f018e005c0dc81c119e2029c052857f105636341808d7f07f605bc472ca151b5120ae07a831d10561df43f58999090e202a415c05911ca20aa438c15f00ce36644b3896b127d078603380631a4a07bc08480651ae2035c06a80591216087c4398871239646bc8b88515076e36a42488479082a10940f08d3c9217019c485496b80ce37146a980f500c634940f78c47102e25ac34788050f221e642558d11239621cc10f890b8382242c6784d1180ce018c692810900ca35c406a805922e214541db92391b51242e06a80c700ce008c00b81b90376242c0524a07838240d24b5c027002e14040bc496780ce36640af8125004e005c68886bb0d7e196c32f893f0bde14046da9019133d24fe0338dcb00ca35c40318d2512d61d0c3a28a0707f64d3c49f896692d7019c0328d7100c6349462383fb12d6201449fc3bb127e36a2688cd111a2b018c0c14d1180ce018c69286b70d82372431c8dc69a171edc3184cff8d2613dc50b863084e71c3c18e80f310f6149c0068013263505e6033827302f236d2139cd091b7e14d46ee41799b8a152c6e5415f84e6057c033817926d636620bcc27302f2019c67f817d1a15343e35f88049a1b0bbc1788d8d05763582683c31d1a0d342629f936299ff057c1398cff02f1341e1918d7a99ff33fc29c817d1a1133fe0be8d14939735c46b785391af113861dd88d684e733fc2a9827309c2272c0338edc89c3057c2704d0585e6023a681cfb3219533fe033815f04e642140bc817d1d95165e03390d089c3019c9ab427382be019c9ab817902be14ec2a3817d1da5057e0bc815f04c7009c00b88e082bf09cc0bc817d02bd074603181f303fa34620afc57f03a2165c2dc827326be05e434c80d701aa031c03280591a061a3c27081fd0c8633fc2a38eeb1d5e163c2cc85ef0d821afc7728e071d4e201403d80e504c627b40af8e991d723b2421284ab06e6402c2774cff8afe16e403280591a1e341468a858f0e1e34348b984c31a0d13860318cff0a8e3a2a255c4ab09c1341e45388b30acd340e2cb85410a7e3452415c82b0bc5165e03385971a063b5c7778d0a9a0709cc4e5c17d02f123ee3ae845d2321165e139817903a205f435d806726be1afc40286c1004e005c750859711c3196c28046c5888606c22cbc0671a16018c74380ed03fa1a6406a857f0b1e16642f78ed51bfa01ec2da803904c63a4c2cb84ef037240d22cbc0671a1603b40318e8700ca3aac06b80c700b2105421e8441084a0dcc7628eb507761b6a1dec7430fd909ce9af817900ce009c00b83bd0b2e1b14280857f0b3209cc75d8e5b00ce366407286c10d7e3eac40292af267a3d7a139c597004e005c36285010b1e0ef49af817903a21a6403188e11a0e34846cd86430d7e20149578d390cfe09ca470c1d102f2018c2a38f110c86193432f87898fda27c2362c17900ce189c7608d068b2f165c36293711b391b162cb8541267d165e0338d9926da42421dec179004e005c312830284e7198c4f14179804e005c1398179077a1b143c485970d1a14023c4c0670f1236642a890848f13151429b8d968d8b0ef40bc827300ce3afc6cf90931eca14ec84543bd84e6009c01180170d1e1a4434685010d8a4d741de46c58046005c36281570816272c4e8865513e11b1603386c51a16154476546c58a8a14dc68443bd80ce344476c853b1da1098e076933c82f3074434c826311f605e4296427384e6018c3c483bd0a8e151479681d10d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x205c181880489bb009c00b859d0b0512a604585470a82019c9ac90a50d8221c209ac1fd0123190c0ae408b8952022c03381350122425c2ac86c1212112a6045806726b204d6048808b02be019c09a84dd105a1374254809102be022c2cb80ef024a019c03280591db61894428855b204243a418e886510621adc30990f490a303bc033806500b2407c873831d10ca20c435b861321dd189601380170b1e44ac7c885008c2707f48ff459780ce018c4ea44dd82fe0242254c0910116019c0bf891c83c30d2c247413583c204d2183cd030a9a154c876413580ce04940138017026a05fc76d891d0a02140c35e862d0f6e073e15d8700826b12a409a8345042e019c06b80d500ca018c011817f1db644d40e786b70bde44fc17f844107f606bc23c830710d2156c8108f23208e05bc85d41cf889e06e40338edb09521a3c09a8345042e035c06a80c700ca018c01283731fba073c22183fb05d211e4183855b20423c8c8238f7f248a42ea183c06700ca018c78f8e75217a407c0728648826b019c09a817f1db6166448e41e180ce4d7c6688553197904d60638067002e029c054844f026a1f0c3e0935f133e32f209ac067226a05fc76d40918116057c03380911f560c1c7d0813503c20c2c7e6806718f6156c2ac8fcb0c8a3f220f0c067018e005c05485971f9904d603380631df604240328f950076016401380171c5201d4072862503c22104046857f05763e3c92882491066208442984dd026a3efc309850083c3019c71480e503c118960338e2901ca018c77d80651f2a00ec0dc8e1b0c4a3ee4324c1fb2491189601180d5035e105403391d31f36189417882bb1f1d189603280671f2a093419180e5250e0b3a183c15f00ce018c0488efb021201947ca808b01aa008c432831d1062480442b85151f720c1c0dc86251c52386c8e981af1f361054832462582be022c0488067060e06e40318efb021201947ca88651062215c28a883911360c7407780c7002e0294175848b069d165e2ac85531f9216647df430780ce018c77d810900ca3e54432883310a620fc077803b026a184c1838fc90b2e3efc2a98fcc8b2f019c01380170a0215fc2cc808d1c510c1e03385591f990246048808b0ab20c1c0af80ed0076239403380631e45024618380910116057c03180671e3a0c360f780ed24f90c1e048808b02be03b406a80c700ce01940318023002e06e40e081bb060e407478e8e731ef607bc05281af05d61054186922706023fec821925104920c8c838430d804603540d7841500c6019c78e8065203a419c324886524fe20c485b920123a6418c82143078116019c03185591e46022c2ac806700ca40840af81b90116156418681c100ce0c1c73b45838c4a14021d3c6890b450c1e06a802303620c1c048808b02be031c00b80a7014a0e9c91383010ab2153403388510b2e164c2c18fff208e01ec4b345978ab215342cb485180ce16bc2d585830b2619dc867458380ce43a21d3c1ef004603540d7855901da019c32483a710a2160c2d590e8874f19240638017014e035401181b10d1207bc2a680ed00ce164c1d39061100a235c93f83b7142a42aa428c07900f64104217927f216919260338023063a0ca4191905b23a640ca2c1c1ef01da00ec02c91ba861b06ec0338f7e860f0244045815f00ce031c0328063002e160c42881b9037624fc2a685590c92386c7a68f71014e02942c98307061a3de47a98f4300f616ac77a8967864646f249fc0671ce6074c7bd48518122022c0af80ed0076019c03188511e3a23960f7927890a3022c0af858301da00ec03380630ab2192494d883710ea087c0f781ed1de9192603381d31ced160e04888030ffa1b3434c86d10116057c09280d5004e008c00b80850382192422181df036e19dc8a488510a9a23840e080ed00ce43242c18f3690a3019c03188511e391926326865b0cbe23bc47989030bf61f3432448cf81ae0354212847890e3057c092885580c60602428c06500ce40740f780ed01ae03540128443089e11241749043064649fc8d3906f216d0a6e0f780ed24f1074e06a80c70046005c0e9829b0149024604881ef00c6019c0f98f2102be0494415c6af0305078601d925a8123022c0af80ed0076078404846458d76343a0f0d25b10e50246045815f01da0354033806500c6008c10f81b9038202447208e1b1c1a06bc0f084250852399c0b78e4a83c303540dc802300ce057c04580911c3606c434281c1024a018c0338c5b0c8902460dd81b900ce049406a80c700c6008c00b80a70d1e16642c8809103c206c44158cbd0c8920ae0638017014e164434780670aa220ac3d68ccd0d5e19ea415c0c7002e029c347812500c61916687818283c3019c6398f711a1e15447be4091818e06e400b80a5037603b401d80d500ce0194031805900460c1c1868441035e3de47a18f531ee23d3477a84bf24a2042425288328117019c0af80d7018e005c6238d990c8a022c6e380911aa620ac6e286bb03c2039c0798cf11b1a343c255830b244217bc1b941e18d76019c62381e11a1d20ae03380631a4a07bc084815d239621cc43088c7188e0354063802301ea087c0f081b9038206ec6788d3d0362181433088050d6237242d786a28267070409944a580f2093441041d9808204ce073808c8123019c045817f1b8d) (q (ReplayFast.packedGroup 6 0x39c309813282df05fc084806502de160c6798ce519ce01ec2d9817919d60c7446e86430d5e33e20bcc4c30b66098c2bf80650b06339c9af851119f61ddc3c6870f0ebe33f20b7c17f021201946e78d751aae33d42d984c303de05e46c8816f02ba218445785270e1e37720b7c6431bb613740bf8d5703de01946ba935f01ae035401286b1100a12ac18588df07f60ba423c8d8302de36b20bcc4dd03de373c2d9807b00ca35d49af810900b203cc18e882d238a0edc1dd8dad142a087c11281bb090a20144678d4081d703642cb8027002e23842cb80d902f2023c254817f02be0424045806500b215fc2c986ab061a03ac6ba8d5703de070407381d90c27210441f91cb103a0574060850f0c2503ae0af8041011e165c254817f01d64ce40f78a06861b023c186808a8d5701d4186ccf50a7e33ea0bcc58f04c5036604785970952057c04586ab02f21e3c0bf8865061a208408486af0cb620f425e8047108e267c06c87c10c89211e0f7857f0b22211c05a85b9140e33e2423c06500b2211c6b5861319d5211e0f7810900ca03cc5038ce710d233e206cc0c7002e488406c483d83de01946b78d8b1b7a0c7407986430b72421a06cc0d9004e15f42488801133e221436f88cf0cf20f3c1e387bc9043042402c883d0a72208406080bf016a20b46d88d95108e357241ec10900ca01646b78d511b16369c18e81ef01e6121c41682248f1f022c2cb808f02f2219435584a902fe057c084806500b21e3c43885b3104235bc6a88d8b1b4e0c740f780f32545208629c8d5d0a72365429c80651af203cc0f7810900b20c748e283bb1b611e3e0458597011e05e443286ab095205fc0af810901ae019402c8025107a35546b98db71b1e07bc25e804701e60c7440e91af107e208425282491b02358c3c7902905d234fc20a81bb032d1e3e17583050f1e33ca439c423223120f6254808b0b2e023c0bc86ab02be035c06a85b310e6124445b883d11bf20043fe80c7002e110498148b790ca05fc08480650d5e196c45b8d6f1b1636f418e86431aa223760f780f3210d22de40185a5092222141fd88ce910b049469981df11de13944764873811612a42cb808f02f22194355817f02be16cc08480650d5e19146278c37187630fc434c1fd0c8603cc18e908690cb219403d88690b2221c66db85391ba921a642988dd0cb6191446f84e51889219603a8cef0a7233ea429c07700ea01e406b80d5004600944298ce319d210a4174844f035d214e03b807b018e005c0e992210b2234fa40ec859103a48f20bcc08f02f121461db902a907b0fec23c482d90e621bc8e588cb103b144c0ae46ab811e165c254808b02be05e435585110f1a370403280670e56104c084806500b20d8c15d84070e0a20746bc8dbf1ace1c4c25e80470492238c4429312903b14e450089211abd14460bf86bb0d5e1afc32f85108d57314429c8c448a23035c06a80c7004612ac4028373089e0c2c22081af1a66240c47988ff0c861d146f2430d9aa214e46ae408f8b2e12a40bf808b0a76151c18686ab011e160c7e2408f8d56022c2a38597095205fc0328f990d56022c0af803b0b2e12a4084808f0a8e05fc02c8e3101ca144415d8f92811f1aac1868597095205fc045815f103a023c07280ef1c41023e131857f02fe042441e88651062215c09a808f0d5e38ba047c865106620fc01d882d011d20f62a38fa4905b0bac08488651062215c28a8833107e151c01d8025011a0bbc0df8f3d1f7a40a47cf481d8d56022c2a3853b0b2e12a40bf8fc48d570c3404585470a76057c35585968ebf0cac45b46ab83de03b401d8109004e005c357865b103a1d7c280857f140e1aac09a8e828ebf07bc084875f239621cc10f81c11cdd2076076858324da1d7e09a90e28b074d7c2c146ab81da49b2314c1330ebe16cc261883d1162283c2b2430d8116057c2cb830d0951144603a82490a224944287908e8a23092403a80e524a220c442b91b1103a057428880bd25650c362a0853b02fe036406a802700460c34342868f06061a4435581b10afa3f0c86d8f7521a6190c33192ec861b196c29d85410a8e05fc314907721ba15042a380c700ca005c8168fd9061a06e40e08e7f1e8a029415d90f90602401c03d85b312ce414a314c40d01de151c2a0803b02fe0424032929b1062215c09a902d1fb2335487f851503de235c93c86b1100a430c1db81bb119e3e2a2cbc08b0c52057c09280630b2e060a312c1c10376387a2cbc6b70116165c2a28547095220b43f68624905b022c2a3854522011896321882c8b2f022c2cb863b095220b404585970a6e14f43128db90606057c31d81250caa242c09280d901aa031c0318023002e27444f18183046e18b447981b125de35044bb907f19ea4c2405280a71b9e110433191210d72376a312c15f0b2e022c31d84a9024a01940318625042e1af4973898b082627c432a89d10c5a1ecc3dd848b08a60fb422e8956905b104c4f84625824a34522cbc15f024a018c0c1808b0c52022c0af810901aa031c01180170d6e377c0fe85b90c8604d44308237118e23cc35186610362350c0df866319ee37442c880a6895312a42cb933f1b39184e0208075021207bc09980e7108220f48e5882311960a540ad459782be049403188710d82061a2c1c0d9018e005c2cc85f72442) (ReplayFast.packedGroup 6 0xddc6c14d8b9b160e726c8c2ad0e59363e2758d8d825e24ba6c5c7a50c3d361618783130f320a0c07e80a69b0709841cc4d818b8217343cb4d7f84c21bf2497c92f0c3d35ee2fd861e9af304bc7634d778bf64b926bac38b209d35ce142830e933f13244cf4d71871611dc2194d6fa2c235ae219820b0361359e32987e69ac7020c889862b0c5a132409f80349ac31a743334d5f8e7e1d0c5684d5d8fa61a7440643ff8fbe0ffa6adc73f0e8629426abc13b2571355606e84809aa719743164d518cb618aa6a7c65b0d9526f600a89bc931300544c44d4b86723526105847e9a8f04948b14d4388b2106a6a0c02f036d34fe2ea87869a7b085c2454d398f7e204c4024d378f4a0e62699c363062d34c63ea8d2d88ba202a695c7c90caa1faa694c1a103c9349e0c88c969a3b04bc8b144d789ae3472678c25d19e134963a287e89a471ce48c74d218ca219545e44d1f841204640d84d1d89921bfa68dc4531015346636e8d089a2f1b5439986f69a2b04bc688c5fd0c3d343e15982c29a1b11dc1f34d098fba1c9a683cabd08ba2aaa682c743231d340e07b91f299d717ec6754cfd902e1b3267dc5fb1e49160e2c1818899f31efc7444cf788b22dea67ac4e922d533ce2f7879899e3094c3804cef8ca239f2675c12f1e4933a602a85a699cf04bc94b4ce5825e1872671c4fb19c30a443814ccd94e204bc6064c7384861b325ebc75d2321285610080e0940f09841cf4a01825e0e6a4f1c75b0f252756097839e933f0a14381499987ee0f8a4c5c459091524b600a892c92ef0a14382496b850a1c024b3c0151341255e3268620927f1874497c7a507352486108816a818707dc061412b8e6a04aa047c0e7011d2476078926692173f9c71a48ff89ce3cfa479c0f7207d23be02f91f4878b03c41e247db83fa1f6a299c5bb0a65064e1948192822f174408b43d98baa0f62476c0431a09129602f84a491cf151c68444a389462472472c1f925fd1436346850c91c708dc7f148e18e6a2f5a46fc3332399181634886048cdb180433648db81e646ca469c5b32339233e0309172907b1a2c41e4133889a3f4a020c041026522de34b9348916b206446d48b1888a3f1a454c7331fdd221619f90c090ef084c91c487381fa4882438c0e511a50a56106829490d30ce44394865828a3f42429c3371e51211e026829290831c4c288483d834e19fa416c1a7104319f43dd8438903f01dc03c8c96903b174c19d80e08f97051c318478f84861b2a3c4c125073d1d7e11e8fd48d930e2c1f246ab8826450233ac7d31011191e3ee88e68c8322a4000800d0c6918fe364829c8c531ee4396462581de1442309c7bb07d1178e8d2806a8b2f0e1421f84348b0741d40c5456581fa02aa295c2ed10911446364881e8a1f093497a44dd80a2055a255c6251c5a3cea254c68d0c59102e3a0873b0e8a30aa1ecc541060d0ee65668bbd025e29321c0cc0b09d62fd2186c7330e821cfc5ec430397aa45945e842238072088a14ac1210ce909ce303867c84c7083428442598dd200d2127c483090210f421c422381ca4b420ecc40b0fe1074e37585730ea10746348844f1ec10736041806307c20f6412c87bd09ae00d20bcc251056505be170830e82bf1d74405412d809e0292095c7cb0fd1022e1bb87a6802f1c4c97b401580c6022c00a8017025615142a38f2c8257018c69585431a5d016634b81e8802f0054045815f0256005c2a386af0d82018c02c812d03e63cba096c0631e0101662a386c100c63c042a3853b00c6016478c80630b06384202cc0ed0076070493c401782561abc3608063002a022c0af8c351a3234b40e88645002e214c02c8ce0802f16e403180c7002e160c91081d31a4615fc2c88d17097a349c08581bb0cc6159445a819880b3018c00a812b0d821abc69681d11a321aec0af804101ce0704697805905d614aa02cc01500c6019468e808b0e1e16e461a84a901ae031c02c8d1b04924d1c8cf8d1f065612ac1b9878d1a61016600a806300ca3474045870f0b7212a402c82bb1a3e09cc18e931b0c82212c8e3838110ea088c24383c28257018c00a812b267634a2095c08b002a018c2a085471e5503ae349863081b30734053408f8082281a013c87f25650056045815f0952165c04780d901d605bc29f80651af2057c04584a90b2e023c06c80eb02de05fc99c80d9004e005c2cb865b0a02057c04584a9011e03ac0b785d50606168c32f853f26be19343c485170c86191c31f8015025604b403d80771ba634fc35881d3100904b607a81ef0b5a042402c91c507724c6c12787a68257057c04584a90b2e023c06c80eb02de03d40f7853f0b5a042402c8dd500f620b48e282250776122200ac08b02be04242cb864d0952023c06c80eb02de14fc32f8027002e196c28087890a1e03d40f7805901720c74195817910c221dc8b8821f052a0054096812b080e24ba0bcc08b01ea15fc29f85ad117e1e0c2f1416f82fe019402c8027002e05bc0ec8d751aae05e42bf88e083b305bc9af84db02fe098c2bf81d90bde1442185c8b10acd0766020864d021201940ec8d471ae6039c31441d9810a01640bc8d4b1aaa47c418e85b3098607640fe86af1ab5076602c81790082021403a81090046471440e83bb107e12946a7808d1a9206e48e98d3282f3010403a810903de))) (q (ReplayFast.packedGroup 6 0x3ccc34a90d324760384313899f034a081c0ef52ffa5ce490a97dd1af106541c63e49070a5ef1c843de52f58d321b2a977c17d05893ae675c861aa5db084c23f4ee188923b82974c7e10e5946167a99184a5cf1f0486752db9dce081410581e4a30b1a54889918500694b4601a81a31ec94b3e0a382370cb61b2c0ef82950c594ade5c6864f173d4abe1c1904ea54f1db43a94b95972a194432a8b829fe33fc473182f12075433e22190cea5470bb4244529d89ea182431852918ed21d4a8f8c2ed1f05135e8d991f109ae094c8fa4fdf90a63b62724c07f010210e26a0cd4105d1242e48590311c920bcc7ef523b810648ea943c213086949f622c841ca4f31ecc79e499f834a267a936c32f066a1d4a933ce951321490e9218e0ea4b70cbc174525580aa1bfa922c385075d490e36f8e95236548ee2648034a4431324901cd810af947d606f82e8a3e704240ae51f18dbe1d4c3ab876b09af135c2be51e789aa15f281fc0c9207d41c63e99070a3b317bc7ce4f4f8faa3d3a8e6c643268546ce36f89910eae094c8804ec18ae2167a75ccec11d7146267608eb918014616869813f0886068c091817503c543be0b38214a1bf1f8487787bca17f42fc86f517386621ca28b8c45915f124864908180a2d72e6c22c8b72a2cb0fa489fc11d0f79448629f85591b31446638087b90759440e36f875719e244063ab876d05d104f609e8034a1ff0e1c1c48034a1df0e3487750f9809e4b3a879c211031143be1c78034a1d32df422c8bac93db017c4f650e7867e0aca86fcb5908ce2c5286dc3e907ca0ce4107847e845305941f1419f833e04dc11481dea1a71a548898035027e18b2867c6911ec1432e0f481e7045206da864c0a325bd420634e8b5ca0b308dc2964fb1a10241642438fb08c83018432050c18fc61ef25a9cb5308ce2c2285fc45d08b22c125b7c21107c52db65b6869d16dd42f63488d38a0831f2482050b58fba1cb2853c6970b49428e36f896aa1270934061508f88b22f5a845c5db0f0d267e307867c9043113c36f82e10ea6422c4cf81a70d16208421b834104263e5a4cfc99f05c2113c05182850629422e3e0907e933f0b8436f87570ea617344cf857ca10b11b485f507f8d22457283cc44f012e0d94189507795c2194c5685045a08a2b225cacb810ca62e5283ad03d03c52bce39a873f15e541ce0d38680a0e31f4460d506b819603242405069954e09ac57a50678b3e02a2832c4c70a5d27262f685f51391418e57b874115a5418639b8c2ea0b71004779505386661202823cfff075940d62759034a08b370c58c5043955209ac57b50418fa61f5459f503f819a1aa281ac4e917713b062fe8ec0a05f17c42f480e0a05b445459a50218c9a445212cc6e704b13e4e3748f92a03f3bbc01a501d89e218c2733c8191ccd406e1fd82c2a01309ac803c39f073204943d18fc70c613ffe13c828700693ff62068ef29ff7445473e8b3a976f13ac2748bb69fc7114c6ae4fdb831a18047d248c1909623043514fd9813e01627e9c26b11513f4634c880c9f9706340f14fc789b61bea7e1d24303c51e7e3cf880c9a6f34dc3344fbf80ce4b6a7dec1dd25b93ee6144840711153ece1f883ae8267101c0994fa58d3a19a27d0c04f03cd3e7e3da87f093d710e44f584349f371f445e34f9986961e0a7cac4e522d53e4e153872c9f1f0ddc1e14f8d83c6079c07c80a89f17007401985009f130a2c3824f7d86ee1f3c1e04f7b8e264c6a010c07f00423d927bccf5308653dd60808eb49ee308140f14f65886a10dc0408f529ebf01fc04084369ea70e441c980349e9b01748ec4f458fc20ab436e87289d071f347414dcf8fc2373a33ac69d0ce93d0e0928a069e7f0e2c80d4f3d8e5a1ca479dc5d122b13cde3a2918e9e5f1a744044f2d89ee3d1a795c34b1ce53ca604292909e4b1d147a84f2386961e12790c6dd0e053c7e179839e9ac318046b04f1d84d63e2278cc64d0fd9072e0e581b09e0f13dc37f4f01968a3bd66e18a9e9ddf1f8437487bc9ddb012c07d80a48f971a543e54ee98f6e1ecc7744eeb8f861a4c3974ee9855e1cc22aac5550a9e150c8654ee58f7210ca76ec6870c0e18ac7c884c925e53b6e371827b0e013b66444872a9daf0fec6db4ed5854e1ba412f4ed3871611d42194ed1a52e4454092864d0c593b2e1a292189d931efc1c587df0f793b161c5843a9c1b0d147064ec18c022ff275fc4e70ded3aee2fe8eb98bf6304a75ac69723113abe326861a9d5708dc7ea49cd939a0e62753c0550a0936de1568db69d3313ac30f4e8b9ec6308a6f0c68f1bc13a263da87b90e4d3a1e3218e049d07194c3f54e81a52e2d2a739c48f1ce60bea73fc7050e0213ec7834e7588a64602739c1c1073d399e1b684b09c6b48ec3cc4e318fc20fa2717c2610e0136463f08d909c5b19e43de4e2984d62752710c8111bb1387e2f786cc9c230634229843a9c1b085c2474de38caa0ef26f0c5ef0d8d377e32a91149bb70dbc9534dd98fbe37426e9c5ef0f2137461fe87f09b9f0ab490d4dcd809a02b26e4c377256d371e3ad8d309b8709ac925482d8d16110c4164dc189aa4bea3cad3610e560ad43ca4dbd90221e426ddc75b0e4d36e621e838b08d610d26dbc7e10d9136b60928ec68c3b17e430e4da181120be26cfc0890b15365602680a69b27) (q (ReplayFast.packedGroup 6 0x18662a88cc681cb4ffc9f9804127f627c403788371146331c30c865680834fec26d93fd008205cc35b90d701ca500c418854510ae31b48f98cce80831f0c3e084ff0b3215fc26d8c5d0a8a435c0728c7b18b620cc41f804098bb1f0c3e084ff0b32163c2bf806f106220cc452883f21ae31740208c7c98bb316c9ba8c5ca7fb4ff42ab940128071f0c3e28bbb159608dc0978a4aa80319343ff87f90da14ff64f88cd481cb1f043e1806f2536155c2a280e5199632f49fe8c5aa7ff27c462853fd8b3213fa9fdc9f1007631429fcc59910d531f663d937518f94fde07888d89ffb090c7fe53f58f564a9a9f9c9f119694fc63e087c325614fbe5de873f17814fb63e087bf0f86301c606873318154fae1309204a7d31f043e193e90e721cfc60153e98f821f0c602873518114f3e537873314e127c609287bf0f861f149f48ae317fa04bc4f88a6286b70d6c15482c493e31efc4f887c1183227d432687ff0f561ea43fc8bcb046e1cdc3a086cb0da24f3c60d8c1d041a2344155876f0e514fa632681250ffe1f0440087f90f8a4fa430c8655178a2b2c39f812f1792292c11b81e90da202142ea85ef0b1a2ec29f4c7c10f862fe43a18bbaa7cf1da43c853e58f1e1e421f6c7e107d94b063ea92c0a0271b943a94f11a0263c441dd9082a7c7100473353e190f2098c33d53df809602b26c4c2851b114f7634984f70c551e3e2e9878e907b15d441e53db8ba6172c38c5287841a4a1a92bd25724a1355e303838b035a355a533c73f14cd4f663e1868710094f5e32d8632a7ab1a1434881b0a79b014c315529188ce0dfc20d4e2d9c5a10e270ac6e5252107060e093cd1c294f4e34a863083b70fc40ed40af8bde02ba9e8c7690e314f3e40087ff03c507060e08e14a01f41f4387900e9e6b0ca414f4b5796ae119c58848418b762102752c5c30a613a8633e857c9d3f204c32c83709c4f0fd42574e199c3206fc0dd8e269c3338640e08f349d273a4c6fe4e979c063a5c0de8ea49d233a440de8e9e9d273a840de8e929c2b388c0dd8e14a79b06fc79853cb942624941358942913321d444c53c9805a140a9e3c10f02b94f163b982e30ea54f0e81f80e0a78311240f2425b84b60ba2277c20b085e13ba9dfc48500d14ef62e59306a77719840d853b984b644a292bd257069d4ede08185f6a76b130c2d98522a7671f3c3e68b1aa763032406e85f6a7531a349d453a780364e9a9d7c20d035d4eb602a803509ea4e5a9d5c3db07a212ba9d4c65b0da1009e1918026a4e337d46f792711be54e9e0188502a45b07bc916815a811b06f4021808ca74b21ec29193a3801a1296009919e804f129401353a18aea21e29cfc14d07694e761fa83e507d20b14238836b09c54cde077933700d54e6e19f8178952b4e54542ca95150a3be2549c23508923ff2542ca93272a2a543298a84a73316ac2f0539780aa0a4a9cac4131ff14e4e32f914084eb10241449393075a1ff413a8700a7271ee438044cd880e13329c8d0ff006a04e41d7538f887e0eca266c2891db644c438083b1099a014c09c8034a71b172c2be52af8f8a4aba9c5c2ad0fc24e263728728a70f0b247c14d819b021dac3a85385845e11cc25743ef888a0fba9c1c57b0cf54e0640c836d12314dfe323840f07f24df603882bea6f70fdc11a84ae87df0fbc0ed537981ee16bc8cd537780aa48ea312c31d0c49473e100807f0202473a8d5c2052355465e02d9196a3e707f431c91f2a62f16b431d9316a6eb16cc26185208333042c0f6819884bb0ba412e8750894316442b280a7009a05ba24ac4a1092a2012985c1fd26154dce36f875284e71a1c139537185260b029b7c0ef00d5115e22b8488a6db1b94715536b888610d29b4c55d0ea139a634a8e68a6cf14ec86e5365881a06229b1c06500c64d7e3dc87b107d14d7640c83670f2536ae2208daaa16b1b7403380652169491671582e11dc93ece22583831f6523ce19088f2a14f028c853505b888a416a839c68b20e51d7e40d875e82df11040b748ed81d223b2471c81311c5267e345899ea38b10fc92249d98d0e27626e8c7df102637428afc1dd22bd0a5e02f82968ac301ec2b0491d80ba471247ec81b11f91b6e0f886da91b3153401f806a8c6b24742a0915511b2004400186349e3f3c7c247535b850a4d827e7c44b1f9d4c9e2258804a207014c2804d338202481a4bac65b09511e3e19a91c08e63196c3c741a58ea6214c398419f833e113414484072231067e0d2819f089e028c1428d32833f06943e08817219e17bc99387910eb640640cf8989137a00544ba87c908b2202a0cfc1a50d2e17bc47b8f891db613cc01a88170f320dbc3c887c1219e08dc67e914d0ba6067c353930922054d6603e80830b494d5e03f80830d014d562519372a6931ff43cc534387ce0adc1f6533f82ca0fa299ec3e726770aa46a453398f661ed40914f8989f63e22993c6970f823b82010c44300fe020406780d11f2e00820d2d0a303494c6e3f082ad1e794bfe37084f50dfd4ade95b8b9aa5cf1c1438086e10a0106960d288170f324bfc34a931325ce4764967531389fa3e22988c6e304f60a941c6825ea6070f8c15a870124471ee43d883e689af0a9412f41a586b60dbc97f92e70dbe1bfc38084f509fa488c130827b09ae46cc2bc81a5125a00549028974834b) (ReplayFast.packedGroup 6 0x14126c4c769271135b68b0820b08653176118852c941708c4365466f841a19bc0d94a058f721d2c12749e5823e06ba355c45d22e10dc640883710d5e1aaa4e9c8110d5526d6936897f8eda1e4a1b8c8110f22197c1b887c712fd1c263e98f9a884b109438449939ffe0ec24bfc75b1ea925be2a085351b7d25962a590ea928f3a5427f406da5c2251c0408e1500d9146e37987a6896f062c28d818280db01b425b89af0e7a28124a3d2e1128e01b43a187451415251e03689b90e7e26ba485c083010201fc21b843b10061eec340487980fa020471244ab89563a5a2f3c69309ee4d6223cc019005611e22b1d1350f3112de03687430e6a26d223cc36305250ffe3db8756844701f404087fd062901b603680d304450f9e40b82cb86c61e4a111c02d22b101b6036822307ce179c16543e7a5c227eca038a1885970e0c1f887df1bb20ffc6b683e70ffa05c48bf422393f601b47c380d1019e00ac15982cd08f2088c4c3897312fe10244a3900e844701b416689fb0596088c4ce42cd9f0e274a165c9fb01a200ac159806d1f0e033c03f848508f20b34111896f06fe115470d840712de1f6406880cf00da3e1c242847913f600ac1599263010601fc16182c5059609841448281068a284c49286d5256a27fc3d385f905f61bec43c89648447034401582b3018a088a166c0d100da12144fd802b0566031450c822388120b0c162828106e620442b1412981060204986406d81a60344166806d0252267448584b70fc20ab4111872b06da127a25bc2cd121601b4094899d07ea006401584b706da3d2c16344b7859a286425b8a1e921701b41668129133a0fd403e835f254236241628a1f14260ab43998a18825301b4166894300fa0204094890b1a760d8c7498986921701b400c802b12161f84156931f0526406a485c2cd14320b340368083010201fc3aa875b1326261c62e8ec48253121403682cd01a2031450f812906e6088c50c84b78e664b845094223803200ac3f082ad263e4dc2094c2cd143e01b49708a130e66286415687e10c5204a4229921a82530b340368d3b130e250c03e8081091248141a28261062101b625b82cd025226744858a1f12de0344067898708f21154036918108aa250c03f822313ca3d62111c07d01020d2c749892480db01b41668129133a25bc4c3845501a2033c23c890b143e250c4838dbb04460d2c492844f24e5088e03e80812062492c7288fe7044536ee4ce84552301242e1668943121625bc1b1892525c2370c50949e5928606444ff8f3319ce278225bc12901a2033c2408083010201fc25b490b859a04a44ce896f08ba0b344f281291b7611044b780d1019e12044854dbb928625bc4ce80d1019e01f4040898708f236ec749d3eb062136ee22a890b9286242c49249e5859a04a44ce896f128603440678e93124a27944c3847908aa242e6c9890a93cb020409480d1019e01fc2408436825310344f282cd1b761274163802b025200647498f4ba5c20a4a749c07d01020c4a6ddc1291de636ec50f4129888e10f40944dbb93ca114c4b780d1019e020403f824f0faa1ed43dc8bd7101636ec50c494788b2251a70dcf6b0e1e3d2a6d9c7fd0fe10c1e2a383069afb19143cc4d6d8fbe034406787f108fe1ff46b448e98b6623a26b4c38b1c9134ee040807f07164582036d2e100d934d670d8e92921701f4040890a99db10f47fe46298f6a18a24cbcdef0dea37ea4c1c6850d0125ee06980d10106020492342d38fc20ab416949658b0a273a036c06d13f6034c06880830102259450c8e210eea1d524b2c96500da27eca02801900561c2c4bd87331306287c4cb836d07ea4a841638293088a31747334997930e26744c9c4592321260e1fc8e2101a2033c23f80d30eea265c4c184591b6525ee06980d1019e284c4bd83f908fe263c22c8db31c421dd24b2c06d13f60e2c72487fd12ca264c6ec8a12932701b439b8dd9138125961c58e490ffa376450c406d93f6501469a870f28222594068802b0566034c067808300fa01cc040807f0eea503c03687b90b66093ca04843b132625fc22e898b19da34ec6be81ed01ce0c8c6c34d3581a200ac15980d3019e020403f8d691a6a50443ba940f0f72093c6b694090876105c4b9894788ba251aa08c08301021d52a07c08301021d5aa04d40911e950363f0940c93cb01f404094090252111c4f25409810201fca044c75888e31d2a06c2ad0e5a1ee41f2540b810201fc2208436a81310f421b4f87810201fc21f8f86a53f233c94f88e4a80b27eca029407059b104c166540794261cdc4e042cd8102020c06980d1059a1fc44089246a80b28642098d989a171a4c27b8d0b12c54ebe018860d10f24ebc33d540388820c04199843904160382760c60709e232c435f8ec09ecb00d40d68f64a8031b7c01882e1072638ac41a91610b9a06b42be4ce189fa33829ffc2e1088205bc9fec31501f6029a371c6e304fe258a093c37d024e0e6a8f9cc5123e6335291bc5cd260121c691b8870a01b403456e40e58a82153407253fb8d323c4a9f9c7f90f3103960728cd0a3e715046684af395e62bb439c8aeea01b13ac56b4c7d81e203bc651429d84920a72636c7a307313176229919093e3164407e85c10bed228e11e86ca8caf0b8480640e5998e01549f84041a7fe4fcc02089f101ca)))) (q (q (ReplayFast.packedGroup 6 0x37f2a0ccdef283249c244bc2030402225aa0cccdf007a0edc077929b1062215ca298df707a2381c6f4924f109250646f55453841e082c44bc8971bd15146a0b8df8a89b084410982071bd221246f654338d1a18c2971c5bb0b6e50ca7abc6430a490c9e7ab8205064e37b27abd2e300ee37ac1008f571bd94b8e66f8df9065a3d5c6f68201040e37ac70285bd289a00f46f782b525c603bc6fa544d840e38142de832d00ba07ac8dd80ef24e3513c6fa4f579092381a193c2131c0a16f41058deb00ee07ac06e8cdf01da0c9c7ab4849a89e212244bd14f1bd5212644b8e0919be03b46fc81eb01ba036c6fa831f090e495c1db91d7113e226c234884906a61054175877710a61dd46f98723082e37f49388deb289a0834702525799be37e4243831f01da4ad46f7803d24ae0bb46f9905d00e237f4383874d10b637fa44bccdf01da37e4a278df50ef6236c44b92b523f249446f7544f857237daa26c0ed03d6151c32185b90c820c7c15a8df4a8971dec1a952e380ee07ac971924c9eaf4734a258dfc864f037406480d5064e0cb41908df31bf237d47ab820f05720602a25c077249a00fc743d3151bf539568cf89e9919600144f442a180ce01b407090ad06320cf41998df31be237d412682a12566221c4508e54898316a42e18e010ab203c42f2401184aa37cc1288def00560094260872300223a1c6fe44c184aa37cc1288def006600ac012930f1bfa190c31d8e051c06427c26086b30d5e0412a1ac723261d50461938e09063637d400884c0a5fb151c06080b30632019403684c325fa1c1c03882b302f237cc0178def063600f46fa806b1062229429093331bd2190c260909f1c094cce107816aa5fb02cc42d92e3807a50fa31fc5470e1e18fa8d1c22508b6122289fc44b22fd3ef62a992dd098e37ea150c06d0e1e1c346fe92e31c11003e0fd805d07763ef48f191f723fa003c1504fbd8012002c9994d03867a50446f8499786320cc41998df11bf209341dd88c38542217497e47478efa340a1e2c1ef03e20c966f483db1bf1004666f87231bfa381c071803d0a8e01ac418920100220b446fa40118206380400885ad0b6237f43918e08802303fc6f681031c02038c0648857114a00f4383807918aa1d1c6fe8541078a2354a108011106e21d446180bd064a0c9c6fc8e090e361c844cb8de90c86056c70283b710ee1214112499787b605ac08d913e9187016c8de88cb1bd207b40f88deb1bf20f6c81e474782063804066803d1c0e1564a10870704c220c441c91b111863ef46f887231c12381c2ac87790e8e4c544cb4fbd84960c8c95944c5a34601aa260c1031c02512c0718cdf0206380407f8ded098237c403c80cd019631542628dfd289a0acc8de83251bf20f541ee8fbc898b03fc6f68cdf03de01e402d81031c02038c2a086350c8613147028831107647e446588bf286a0c9c6fc8e091e2e1ddc2f2544d8066033496e544b8b5616b4a24cdff126e37f2260c07903de0c8c26091bd24920edc2d785b11bee37e47028e09204f125c43b42cf86360bb492b9027059d511e3219422a85307cc6f6942919bd5116452941720ba01c46fe87070a4a510e2a38e06a27716bc89d54418426260e3a689830d51457e217829504260ce424185cf18aa0f541ee915ea87f37dc15b8deea87b0044009815d10ba4aca456c8ab115a45548d0815d001e4acaa1dc415287306e40d7543783e20c7c465543580f20c948f144b7a86a12dc0b9c1731bed50d60bb8df6a5270c741918df5252637caa19d27f1bf94e2687b85ad0b5616bc2d88dfd1bfe38147049389126d12de0b28167096d414692e9050a863019462a9251253637bc01b8251007e00d492e8dfaa85f37dc1e88de8a85b148ca15c70f1c0d50a6a0f8df501ee00f40358831114a498c70485d30b9a38146ff93750c8618dc6f481751c05509e87b8cdf283e00f4a105425807a216aa11c16b1bd13a1e84f8e86a84303c4035541f8a82337aa0ec3d11bed506e7de8dfca83308046f65417879637daa0ac05f109e467c45c80130ad5361e03c8d86a82737cc8158deaa823501c66f54098026005aa03c0f7065615044205405a13e4fae0368e06a7331dec386831d27d6002c9cc92b2a7d70c7402f928aa7334bac44341d58002002c0ea5389840e173c0338e0700da1dcc12080e0a6e301ec2d5928ca61b46c494c527f911237fa464d25319bd22ee93f8de88a671df419080f70a7e16b429988c911761792931cdf5064203dc2a088411be2498c95ac2b71bed498e6fa85410efa16b407b8def007a3a5a923cdf7230305dc66f85451c0545c62dd87491c1143ae87581731bd943ae0f6903d1bd540c600b8dfca03701b43bc877b1c0237d4199915a897b1c4c25e85bb0a4d108e211844f225133de227809703d12d5e1b782c6922b070448a4b5599ee2eaa587cb57161e119c5aa4b5788ba116457f4b0196ae117422c8b009eb303b410e4d6d888235b276fcb9b148e04bc5624eb38d2e167a74dce171d66070474d4eb3890e07047594ecfa22e3b3a2c3c5871dbe161470045878b0e16046ff48bd81e222f47ac4fe78ffe1fe43664fbb870230aa7cdc04f0f821f0c7dd4f6b80a6055a7acc58127313d2e23c83149d2f22f42f24e938416048a728c04f27e138968f9853f1c3715646234dbb8992) (q (ReplayFast.packedGroup 6 0x3adc6fe8df706ca37c4389805f023237ac03b831903ee478c8fc91e12302514297bc5bb0b6e51228e0ce0906ca37c402f81190062470490ec5b10b7638048848dfca38338246f581f700ee0c6442591b710ea201c70293db03ee041c0118029002203843548661048206746f6845904490d96a0e8364904b16ec66f8541104a1c963858e0686cb047408d802f18aa0acc1b28dfd0e3b1c7439287bc86cb315408e811b005e0acc38d8e090e0e04646f583190a160d9466f921d238207e470285cb0b8a37fc700942524c548762dd8f351c0217042e28dff1c0a381c26186630a8e487429151c198aa1c6c66f8e090b761c1c03b91c086cb337c0148023002203840718c55023a046c01782b30e3638242dd8707023237ac03b831906ca4706a21882486cb00a4011801101c207e40f68e051bda43dc8e09262863300bc62a831906ca4bdc7049441056650d46f4811b023a1c6aa1ac0290632008c00892f71c1200bc1b2944105661dc407094351bfa02f4083945328ab04d40ae8e050c76380c35986af289e0412a29ce07286a37f40599155106e5132a28c523000e01ac66f544d99be151c929544186ca513c6fa831f28a150966fe82b3056a1c1c6f78cdf284a381aa1ac365286a4bdc7045435806250d297bc365064249c28d5c8e51bfd455e0b0915726e91c6e38d92f690db1aa470243659be20c8c6f983291bf20d9421791ab06563824008886d285b3814949d4410c1e1aa2436cdf1064637cc1958e090e9a37fc1948df906ca10bc6f584150182041c018866311ca21b445c856b09863cec6fe43659be20c746fa801100520c648d583291bf2008c07083231be600bc89483651dcd46ae6f883231be60c746fa83291bf20cac70480b30632041c0088c552526120c8d5847f076e0e3c6f68485092e1d2c8b283df245a37a2949c32b1c1217346ff85d11bfa130c2e98e0500464a4c70083231be60ca46fc80c1020e10542178deb11ca219c8f0941f28594a4e1958e090022171c949543983fa07cc6f4942382e637b2260c70d06564acc44388bf0981237e017801128461c1c46f82a71be1237e46f8f35048e0caca1c80791be6094c6f78cdf256646c44189250a8730cac2d88f35048e467a46fc02b004a07f40f781fb1c0a37b46fc85cf11bd3ba61c68ee91ddd230e19586430e26230aa0cc5b10b7616dc7008dfd1bfe020c8ad529983de041c0019099287201a2946c1fb00ba3cd4418800911960ca418f92711be14846383872311aa37f2903c03d22ef0ad46f7513b8b620cb48f14635866a481a2f1c75b0a161caa28ac887236222bc4188523000e01ba287c6af1c05080e40b879881234684287401199be00440488e01040637f406e854d1d0d00460488e01002216ac6ff8203041322246fe401199be02447008f35002237c431a8077000200246f58209041637a46fc85e30a2918d689d8ded0122380479a8635002237c40f5928d06520c74929883710ea122411245df917e177a89dc0911c023cd431a80111be207ac100820519be37ac6fc807706524a3279ac0f119bd18d638382031bfa03742984203802237c431a8de9041e37e419480911c02080c6f680f519be15042d685110e2638240488e010c6a37a41018ded01ea08246f5807703d600446f8805f041e37e419482111c0a337c2a0913b0eee037406d88968c6b024470085ad002237c40f58f351bda03d431a86431c0a084c1068df91bd6426419483bb00ee247231ac0911c023cd46f685ad01ea18d466f4f35812238042d680111be20804103820519be37ac7028df901e2190c8bb40918122337a44bc7070ee9116e6ff8707126d064e2988dfc8123381c0088df1012203b46f68203040208146f48deb1bf20eec44b819310be455400291a1106e51543838f348123116c0088df103d648446fe870f0a8e4e941948df9012246949295211911237fca0c8e0508b6037494c92111d0d4a6603d80111be2017c0f58831106e47e442b92c523fe21d447783231bf20814107820b28a637b46f48deb2132198c0ce910b04491a6e372874d0e51116e06e80c9016a1a6c70494191c0a16e42da8dfd1bfe116c2a989371bf6163c3b485f688b71a6c70480b5283238142dc8dfd08b64a62a0cc0111be207ac10882131bd221269248df88d3702d406080111be207ac2de8e050422084c45d8df888b746c406080111be2116c38389dd053e37cc34d8de9077637e41098e050b6a49fa34dc2111c0a16d4295c74d1bfd116e05a80111be207ac2958df908b6381410892491bd114ae1098e0508b716d449b8dfe802349c4008832781de337a008d45b03d637dc15b8cdf1c0e37bc02d9459289a20e4702889b002237e418f91ff1bfe0c9c6f482031bda121c295944b1be61d3470443279bee00446fc831f19be516441c889b1c0e513470291f900b6506415b8def28b64b1442b8327109238246f6820108b642641a7813505da37f482e8df28023516c42b941903d6083c10580911bd242646fe832702ba3824008888488b707ac1018201040a225c6f48deb213237e422d845502ba01dc0ce869b23c502460f5820f0416084c6f4909901223812a2dc83128b2337aa25c32128955166703927101ba03bc38f92531bf6151ca2bd3151bf9506695a9418a8ab4a6c03780f10aa6151c7008dfb225e) (ReplayFast.packedGroup 6 0x8c014801101c63cd40708e010b8a170470287db1bfd0d4e1e68dfd00be37a40838023005200bc0088353104a038c79a83271c0237d419892890c6a4ab415985c11c1238141db8dff1c0e1c2c3ed4825831a0d4c412805f1bd207d403b83cd1bfa0c644258e091c0e337c385925e909701dc02f8de903ea0c6402e818d06a620944259155020e00bc19f82b3076e056a412c3cd1bfa017c0118029005e00442d485bb0b723824702833f056603841c781230c1e40fa1a9c18d00be0f3444a83531c02063445c833d1822017c6f481f5079a37f40838023005200442e38e0701c25134418885728a90d4e156944f1bea063445c833d18221c1c02f8de903ea01dc1e68dfd00ba0c642d68825109a213c704889b115e381c29f877f1eae0d4c702848510ed30461e6805f2302225245cc8b91c0d231602f8de900ee07d40838319123922e60c683cd1bfa017c6f480230052004444a833f230222e42d485ad01c2380487b944d020637b44188df510ae453c1db92569173017c1e6818d112a0cfc8c0870700be37a40fa8077079a37f418c925f19bd225699c8e890e4e1edc09143cd80be37a402e831918aa225445c8c11079a37c43918e091c0e40c46f5807703ea412c426889b118a37e4a278df508ba512a462c05f1bd201746088c5511720f346f890311bd607d418c8077209621344628e070e463824383801120361d9a825c8b9079a37c41558023005200440718f3501c2170c7005031823e048438e43cd80be37a401883cd03fa218c70243cd80be37a444a83bb1bf20c6445c870718223adc1db80111bee0f346fa849709010f360188f3b064e30441e68e089d6f0ccc19c8df51be60c9c6c34c11806216a48ac4a0580be37a40118029002242840818df925120eec6f845e1807e3cd445e85e11bfe15fc97c4983885e37ca472c31900e237cc03c9196917300c42974895a096173c702805f1bd216a40fe85c31c023cd408383190b9237fc03d891c82eb05d470448678ab2381a420d44f1be1178e4038e088ad7219c8fe824d06cb0eec14c405f80620d94704856b25ee017c1b28e09067e37c419d8df3049a0c642f1942b2565178e02f83651c120cfc6f881191bd60d046fc833b1be6105c1268319286915ae02f83651c120cfc6f8833b1be60d046fc81191bd61c1ca20436580be0d946fa832f066237cc6f8856b10fe178c38389dc8bc715ac43f805f06ca37d41988df1065e37cc126903100be037c01892dc8ad704646f5805f06ca37d41998df9065e37cc20b83311be2093418c93da86cb0d946fe856b1be2017c06f803105564b721b2c56b1be2337c02d81191bd6017c19e8df9064e0d9403b83190b76213444d85e3090e508a2f1c3272896381a2b5c031243a0d9419383cda732381a1b2c05f01be032c08c8deb0632008c01480b1017e07e40fb8e051bf2427c19e8e0919be37c41508dfd28862102150c01102eb0a84703405f806205d402f91591bf9017e02f8e090052008c008817501c2038c1b28df1023237ac18c87130b760f346f681ed0bc50f3607190f706bb507c4208cde80bf00a4011801102ea038407189831bf20d946f8805f023237ac03b811d02360c640188c55182237fc45c835d23821ef43a58a051be60edc126915310fe47f48f588b323c60b5c0ca856a86bb05d445c87750eee31540088119023604744c18df9182237fc014802301c2038c6f58319020e0f7c1e6848309021054242835d1bea0d4c44a91af11ca50b245ccc550022046408d811d130637e46088dff0e0e0e5c45c8dfc98231d243a683cd0f7922e60148023002205d407080e306ca37c408c8deb063216cc2f181ed1bda43dca0f851119bd178e92393a48ad71b94a0e43cd87be093a0bac3cd06ca37c408c8deb023a3cd48c08e011c12170c2e285c11bfa38143418dff0e26198c66f80ed1bda05d470186370bc630421e6c9831bf215ac6fb83cd21d515ae2d483651be2017c08c8deb00ee0c6442691e3109e46848f088b91d6e38242b585c90b8237f470087132812235466f456b823237ac03b83190b520d946f8805f109e22e475b8dff1c1216a403b831900be213c45c91e323c2213446289910ad6198c70285cf0b8a37f4700871309861d9c29185db0acd15ae2d48031003615ac2b484bf0afe140c6fd4eb78b5217442e985cd1bfa38148498dfe93070d946f8805f023237ac03b831903ee3adc8c089830b5217442e985cd109e37f47028dff1172424e331919c93073adc8c081191bd607dc1b28df100ee047408d8319002231548498707072e37f4a208df313061d347028dff0b72198ca0a54418632093420b89dd286b21fc9edd1eb05ad424e01480230022038475b9181023237ac1b28df1006247049ed90931bfd4f6e0188eb727b64c3c6fe9181023237ac03b831903ee0d946f8805f0052008c00880e12382213c45c84c3002215aca12c6610d514f6e75b9181023237ac03b831903ee0d946f8805f006200a4011801101c2470442788b91c0a4f6c6ff8663283b15ac26192f6a7b737ac849c05f0e9a424c6f952f7a61e37f28e0d30f1bfa16b470085f50ee9460601180290022038c79a80e10b8e380275bc023005200447048eb701c63cd40708e010b8a460275bce0923823ada252c4a50a4d3ade75b9181900e381275bd2f70062))) (q (ReplayFast.packedGroup 6 0xf346fe805f1bd218ec7018895079a37f402f8de90c76380c2488e050ad6001c6f883cd1bfa178c6fc805d06660ce41a08df51be6382403c824d1ef501762ef80071be2143c1db85e31bf20f346fe942b000e37c40ce8deb00be37a402e8319005e361c8cf8df3049210bc814902b1bde46e41758485233637d2287c3cd1bfa001c2878df08bc70f346fe805f1bd2001c6f883bb0a1f143c704852128560c6400391c71be1143e28780071be20f346fe83190e26471c2efc4911c0a06746f580230052004403d8dff0b9619dc9e1450f892238140ce8deb0022037c287807b1bfe19dc354450f800e37c402f8de900ba0c648f191fd0a1e382419d91531be5143e1e68dfd06321c4c14f4007800e0cdc6f9807906320cc46fa832700be37a402e833d1bf207ec465886f0a1e37b424381fb044914ae0ce8deb079a37f4330867711a637fa287c05f1bd2124470283cd1bfa143c31d85278d66380a287c007066237d4193805f1bd20cf46fc81fb066e37cc03c852a800f1244702819d1bd6048408f805f1bd20c640838023005200bc0088c55094a001c2878e090e3614842e982b301c20edc8fb81ef03f637b46fc903f035a091423f450f8a1e337c1e68dfd289e498a003ccdf079a37f402f8de90c76380c28784911c0a129418c8107005e149c003856b83de1acc6f64527879a37f42a084911c0a06746f5803100f600046ff806b0b9619dc2be883b0afe177a003c05d123a213c92683b7115e001c159870711a9143e2488e05094a0f346fe805f1bd2008c0148e01105237b40f78cdf0a4e18ec2874527892238140ce8deb079a37f402f8de90632041c843864100f614ec6ff8dfb0cee44aa252c023005200440718f3501c217147004491892237c4252832724e112960ce8deb094a149c1db887d1be601e402f8de903fa0f346fe86430a570c6408390868a4f12446f884a5067a017c6f481fd079a37f4321819d1bd6048408f8319020e00bc62a930b10c222bc29591f700f201ec0068df31bfe149c38382b30e9e0f743de452b879a37f48c0856a894b12446f883cd1bfa008c0148011094a14ac0718f35064e38046fa8635066215ae70487250fb514ae6fc83cd1bfa041c02f8de9094a07f4321831923ee14842f144a5892237c402f8de903fa0f346fe864306320edca278df51bee0c9c15b84a519be37bc01e806b107623948cb88af0e0e4d4a252ce070a8e337a248c4911bda0f346fe852b1c121c4c02f8de9063212940768cde894b07f4321824e892314ac70484a51bea124419988071bf112461e68dfd0a563824389805f1bd207f4321819d1bd60c6401184911e6a38048e78dff115a233a295c4a51bea017c6f481fd079a37f43218319020e0cd48c090870a4301e403d852b1be51296193849180be37a40fe83cd1bfa190c18c8353a856093e43d93a30a4d06761e68dfd00be37a402e831900ee07d41a98df10a4237d412783270e0e067470286430b72213c45784a4833b1484127835300be063499c83cd1bfa06742d98dff22e21cb20cec8251bf200a42908df50ad6008c00883270922038402f8de903ea01dc02e8319020e48f48d7884b076e120c20a819d0cc240fa425c07706a637c402f8de903ea14846fa8327049e1c1c18c91c6904b14846fa83531be2017c6f483bb109514864128e0906a637c402f8de903ea01dc1e68dfd0632041c011802900220cd48c0849101c2040c70085ad1bee473448e8e05076e0eec8138df889232094704805f1bd207d403b83cd1bfa017418c85a90b9a174c2e3884f1bfe381470088af0921093e4128e0900be37a40fa8077079a37f402e83191bea0c9c45c884f115e093c2e685d30b8e37fc7028e010923130c321941f0a41093e6fa805f1bd20d4c6f8886d077637e41db856b031a00c400d802300520044127805f1bd200440c688251c1237d42b5886d076e0d4c6f883bb1bf237dc2488e05064e07d418c807700ba22e491e91af020e0044241874d082a46aa248c029004600c400d8877090612447a99293087122e602f8de906a637c443683bb1bf20edc6fa856b104a38240c683cd1bfa00c400d8023005200442d98dff0e9a093e2418f53049d21b66fa856b06a637c41e68dfd00be37a40118029002221b42d485ad01c243dc66f88d71bd921b66fa884b1bf20c9c4128e0900be37a40fa8077079a37f418c810723ee190c31d8e051c063c5c35786b10f31212e2b5832706a637c446283cd1bfa017c6f48023005200442d485ad01c243dc66f84e11bd915ae19388251c120d4c6f8805f1bd207d41e68dfd0632041c00880df06820cec6fc8df30776105c2b588c5033a16e4330886c904b0d4c6f8805f1bd207d41e68dfd06321c4c2dd8825117237d4193884b07763adc6fc48b9904a0f346fe83531be21c4c02f8de9065e0ccc6f98df9049a265c1dd88c30c76212c7028e03112b3cd43578e00904b0f346fe83531be21c4c02f8de9020e008c0148011104a22540718f35064e1f6c0708e011bea0eec2e285c11bf237dc7028dff092e4a5494f4895879a37f42dd83531be2017c6f481f500ee017418c884d2342005c4f48cde90970f346fe85bb00be37a40fa831900ee0d4c6f88713238d20961e68dfd0b760d4c6f8871300be37a40fa807706320edc8e387db879a37f402f8de9020e) (q (ReplayFast.packedGroup 6 0x382438985bb02a6395209ac013016637c418e8cdf064e381c387854723be37fc3a68df3261a277205ac013016637c418e8cdf064e15042d6942b0a2102ce05983371be60cfc7048013064e381c3bd92b509da37ba059c065002202cc70091d11bfe04d405a8dfc826b02cc70080650022170c09a40b5816638040328011016a38142e28135a7d6038205ac0b31c020194703801319be004403680e10b8e382438583212872477a059c06500260d1466f80111c0e01b42ac80e1016a0f146fe85331c120f342e985cd056638146ff83b7064a50bc321915726ea000c457883b016502d666f8e0700260c9c0038011026a37f439185cf0b9238247028dff055a0a9c0b580b506b904d63838cdf0ab2004c19385331c12173423440b583fa37a2009c0131be902ce2a094208027004c703406f8baa15342c384bf28420c2c41840139082004c03680110e1a1c3c7048dfd066a3efa009ccdf00de018c03280671bd202cc6f88dfd0a8e02d409a8961077637e46fb82bb1bde092401e806b106222948d880132566382406090271eae381209ac06f19be019c6fe854700ca37c403180b3076e04d46f782bb1bed02d666f806f00ce37f42a380651be2018c0598629016a0edc3f083e9057637bc09ac29d007a131205acdf700de02d403380650e56337c6fe854700c637a48138e050b7204d47ab40b599be01946f88063016637e4194817280df1244704806d19be00440fc806f1be21cac05a928f01c237cc0b0833300f227746fc91fd236220c49298cdf0aa637ec44092e311de3812037c1f9092238240368cdf00224a241578dfd0a8e0cac70085c11bfe130c04888af10760ad46f7803d00dd0cae79a832b22ed0abe2d4833100da001c008915b0a52380425e803722a20abc46f44bd99be0cc4036801122b638042ac87791e6a3a5a0fcc1f910810cae66f8547007a16a4003801110b601ac6ff88310b96229470285251eae50bca2341f9892238240368cdf00220cac05a928f01c237cc0b089dd236220c40fc8dfd0b7612920fcccdf1f7a232205ac32b00da337c00880df0b5202d42528dfd22b6173c2e48e011c0a37fc3bc855926e213040fc81ff049a37ac6fc8df3085e46e41248dee894b151c28840b599be02d4059449180da337c008805d066a38040708f350ab217442e68dfd08d337fc93788af10762322127c24f035d0f361a28e090b9a37fc2e98e0500f6018479a85a904a209546f78df3063650a4426924105a10f166fa877f064e0f1412882551bde13b46f943c58b9237fc2e78e050ba23824193800705660c9466f835d8ab20d72192c1fd03fe0c921aec05b00f60c842d48747232e445c01b84c722a10d4e3bf8e06863322044338dfb126e00fc6ff8e07289e37d43bf88bc849f1054234419d878a085c1db8df5064e001c00894171bf2121c127819d1bee0f441e983c91bd250c494c9228849f37e46f9807f1bd63b1420b8e2712e506761e283b7064e001c20a838b08d2227444f91f923ae50c41f08de8802f001c008863b1bd20f6c0b54013a362229400b8013209105ce6f481fb117505668e98dea816b03b4a1140b380da0c9c6fa8f351c0200440b0915b1bfa03b46f68de9016618ec701817f1bed02ce6f4806d064e37d479a8e01002205848ad8dfd0a8e02d405880b302b2381495680651be21c3ca1e88ad0a4505666f4806d064e37d479a8e01002205848ad8dfd0a8e02d409a81591eae01943878df0826b151c45588af22aa20ec09a800300dd058666f83271bea02d419a8331065e38246f88df30e1a27740b08dfd0a8e14520b0ccdf01da37b40b98de9064e37d41988df1066637e41dd83351c121c341978df313ba46c4418888322aa3cd470080b102b6000c037855321ae37ea0acc01101c63cd4700806d064e37d431a8e0922b603846fe85c10122130c6ff4107836e37aa048c5472091017e0f991fe80bb040c31a4023a49237c2007c1591055001e0088029004600c402f8de9079a37f40ce8deb000e16a42dd85b90b6616b47048e051bfe380433b857d0d6e37b4817833f066a0d046f88df51bf2138466f4007833a37ac02f8de90632041c011802900221244702805d001e024470485210ba603840038e0121ee4af46f688dd1be9001e00784911c0a129402e80071be20f346fe805f1bd20c640b08ded03de0d4a0b0c3cd1bfa001c6f8941f0052008c0488e09092238143c78df519be50ac3124091801e12447028023033a37ac0488df5257a38041e68dfd000e37c4252831906b902461e68dfd000e37c438984911c0a003c252805d00be37a418c80230052093c0f78ded1052337ca038e00801f01740038df1079a37f402f8de90632143c048852b1c121c4c0078df906660ce46fa8df31a0627747008887115e484c25e8dff225637ea048c0df00ba001c6f884911c0a0f346fe805f1bd2041c0588f35064e38046fa8a05066a0cbc0b08e091be6217c38980908a5701740038df100be37a418c810706820cec6fc8df303f60eec952450f80ba001c6f884911c0a06746f5805f1bd20c6408386771bfe01ec287852b1c120d046fc81fb24f514ae0ce8deb0922381433b8dff0cc201740038df1079a37f4389921e8a1f037c02e84911c0a017c6f4810701623cd41938e011bea28140b08859116614aa02ec4911c0a) (ReplayFast.packedGroup 6 0xe1c2938e800304d46f4800302e6000c05a8831114a480409a8de903fa38140fa8deb001a00146f88001004637d4003803707aa0f740358dfd00de37bc1688df304aa474c8148423062d01be00990f7026a37a406380c5000e31540598dfb262e149a035c01321ee04d46f481fd1c0a07d46f58cdf18aa0c642ff871c806f004c00180b51062480409a8de903ea37ac00680051be200040118df501c6032c66f8007002201ac6f98037287d01ae8e98239205500de12582ce800700340028df10002008c6fa81351bd2004c0718cdf00b646ec01b8003007e00f448e8dfb1bde0edc0b04001826a37a400980e30196337c003801118aa01e403d8077016e00040048df31bfe37ac94d8255085e474c4189029036e215c338815b19ee12548374005801a04d46f4801301c6032c66f8007002205d46f78249000a20c441b9201236221d414c83b71bee01ac6fa82cf1be601bc24284991bda07bc7ac91bd037201dc0ac406f99be00440ba8def0492004c07180cb001a001441891b105320edc900806b1bea0b3c6f992b3026a37a4037902b052e07d46f54175801a04d46f4801301c6337c02d8175090a00144188837032621d46f681ef1eb2232c03b81c6800b004c0718cdf253602d40008004832712646fb417580d637d400681351bd2004c0658cdf002201bc00281f503fa07bc6f58e051bda43dc05a8831107646c445f81751bfa501c7048877076e11fc8a9898282eb004c09a8de903de37b487b81fd1c0a07d46f580cd018e031466f800702ea064c6fd83530bc1064e02a84c7006a091c9598707225905d600981351bd207bc6f690f703fa381466f854d110237ea05ac013026a37a40f78ded21ee07f470280e319be23649298dfb283e22046fe400580d637d409a8de90026038c0668cdf00b6232c8f191bb13da20c48fe800524a64acc28b8707032501be09a8de90026038c66f807900ee02dc6f98deb10a2469a035c00d026a37a400980e319be03fc6f681ef234e37dc1db8497004601e403b9412804704d46f4801301fe37b40f781031c02038c0668cdf00b6232c8dd8831007e494c6fd854128ad003609a8de90026038c66f8df903f6008c938801301c6337c09a8de91bf207ec011806b026a37a46fc81fb19be016c00980e3001a232c418806f1bf602d401b803d1bde058612880130196031c0628cdf000e0acc38380352476131c6ff8dfd23be381a05ac1351bd237e40fd8cdf00b6004c071800d237501be66f803f00dd00366fc81351bd20004005800d1bde01bc41891b106ca4ad46f8406f8026038c94d8cde801b0d1413082c1002637e4035806f1bda43dc03c8df300e2337c0068009026a37a40fd801301c6494408388311072229444d92111c121174479406f99be04d46f481fb0026038c24391fb24a101ae09a8de91bf207ec00980e3018e337c00383b700de37c405a807900f600246f98dff04aa01ac6fd93771bde041e0ad91a524a101ae05a800900020edc09a8de903f6004c0718cdf020e37d40818e010a9a48a40354107816a01dc6f58009076e04d46f481fb0026337c0038011020e43dc6f6848702b648bc42f81b9113e093a083c3b7026a37a49a88cdf10624fda05ac3b7026a37a40fd801301c6337c02d88cb23c620c443791cb020e02d49fb8dfa820f04d46f481fb0026038c66f805b000e004470090f7020637b46fa914f090e1b6c6f5943b1eb102d609a8de903f6337c00980e3018e03140038c551bee0f241e980b31bde00f4433919681670944828406f826a37a46fc81fb0026038c9248cde802702d46fe81950026173ca1c8e04802702d46fe8195002637a40fd8df902c200440fa8deb00fe019c0fe8e05213e05d2009c1071c02058405a8dfd002602cc6f8831d19be001c008816b076e075441891b105320a7c0028707126e44b46ff806f1bf507560838e01016a37f466f93f71d0d06560838e0102c202d46fe8013016637c418e8cdf064e06546fd803f0a9a465c0ea807b08b5065605a8dfd098e02d46fe9159016a37f42e48dff00f614bc38382a0820f058405a8dfd00ce004c0598df1063a337c193805b0022170c0838e0700da038419d8df300f206548f18d8723f21c1c38f912f1bf5065608380b51bfa019c2e180111c0e01b4070834103f1041e05a8dfd055e041a0b9c1ef1bd9041e0b98dff1c1202d46fe85c30022019c18581f9215a37cc0598df1049a0584009831d000e277443f888723d622cc45082d70ece10543bb85f70afe15a43308195020d0c2e0b98dff00f60a8405a8dfd055f1c1c75242a182c2004c0598df1063a337c193805b1ca907e66fc81ff03e2381435b8dec82e702d46fe89370166004405a8dfd00ce474400983451c1207e41a18df91be20c7466f8327000e05cc0b587e10d3507e605a8dfd0b860a840b0c0b51bfa058470485b724fd05860b08e05002602cc6f8831d064e337c09a81731bf202d46fe80672809058600980b31be20c741938cdf026a05cc6fc80b51bfa019c00885af0b7a16d47008e091bfe0d048e84135800e00440b040b5800e004409a80bf016a058625b816a826b337c0098327016637c418e942b094a381a05ac0b51c02004c0598df1063a337c1938de9026a1c1c70384a50b72381435b800e826b004c0598df1063a337c193805b026a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c621a7c277050600d2112c0f3069e2264112485fa2ce3daa42ec21725e9216e22a931890b3357c83148518376262a426c45924151b6e6ad8a6888374c6420d86db10ba277208dc11b2665212e0d78680823f047c0da484988ce45e22d7c7b90ea104ee09d814b0069040608085ae86cb10341b248418a7e25ba41cc571275d0236073808c894303f425047318f6e1cc2415c68d1aa50c963d583248ad7206c2b545df9036177a195c81906550046081801090531a4c80e48258dd24f12407d3e927d906660dd81988fb70fdc9c24021805a00823c7c0fd27f11e2e22192d08e9f0e3c8b247478cb623f2398c60d24f11c9634892ce8e431a546b140218032008238fc38d1ddd1c6e44490d70b4503e607c886a81b303e406c46db83ea4f1a362c04f0992164c281469b81d23562309c7b30c250c963d887b90649190640b8de08c7f19448b4463b868a34fa292d35d0a4a0a721e6c449079918d640d869108923fd40c946258cb639a22ffc1251f95178e15689988bc311646ae45df8d22228a2dcc75d0f0116de10581b28b5f171c01145a98cbe274a2b5c68d0e610b463e182d08ad3205c3478e1e8a67111c1af8d7282eb111c40c81748a570934038843287e70fcc9c8814922fd149e04482fa8a4b171c2238e671de6040401145238eae1d4419d87748a43206c93a41618eba058228ad3e50f311446349862a8a1f0b9c12f44ed86f20e72270c2bd049b0cf41594027849a009a262c3ad0f6a1fca260c2b50f2512fe3ae880e893308fc24c44bd98da1be2252c6d30f36125e9648752892b13a4310449188321d5a012c4a50ff200942488691092e0d0410984950892084c1a0903f034e120c1fa8498896f2edc5e084e717c1129634884970937112440d880489330dac25c40258682084c3488495092e084c2e9881b0d52019c03280250892084c1a08677034e120c1fb84b926c64ba478b83672201125e1a082130d2212542e9847f034e1aa224ac1e527824d12248c2130682174c84f90ad00fe49dc7cb44698f16201222dc811059506be0d781b5041a19ea211c1dd22b1105e01780331f1639fc282440b80a63e8a1eac0f901550f4e0278fa2879f206c94143cd87ee3c521e4c5c10af90f1e0f2804b03c50f16028804d03cd0eee03d88e886cb08fc0c4435d880e1a340a6862d0f761824305899286a711041709401104235ba19bc383255e407a195c44727b10c9e08981b0864b077429743238eae0c542e69308801f003c20583190e861cf46144319881630b4377840b20c10c2e01982e90676074a181c2e108820c5216ac817223d0b4640b8cb8859f383c02a901883f3053c0fc42af8c124c6a150c1670716343214fc76926d90a7640c83670f310a663b6849a81d713e40754297888a323a127c7fb0b4d09261c183f302920ec2123c2c9083508e622781e28413420c81d84171ecd07f6225828103b507e6146800283ab1a3436841cb8caa1fb20dbc6c50865004e0098e571c7a0bb4727419d887a12ca0cac75d0ce9064e40d84491e2905d61b384b082e7112421e81ae82c31ccc3c0415b8d1205663e29326826b0ddc6c18e0e820f0f0c31c917881c7136c6bf40c7a0ea0602060c2e10ead02fe01a86ed05ce02f62ba8756816b031c7ba810126ee168a059c7fb0b3e169407e80a480df08046a091c50226072a035c4430f860b5201bc7b90f620f92011c3412391005e22484b48027004c81b82f11fd5004e17982ef1fc9004619a878d06e5003e18188e1061a2f6a006c7750b9a1d5a003c07d0886027c96840058ade1c62000c001001e37c40028df9063e49c2002c00f1be2513c00383b7001e37c466f80011bea0c8418d80051c1237cc6fe8e0700e24bf4390931d1bfd001e0078df1026a37a466f800d0002004c07180070022008c6fa831b063e00146f98df91bfa381c12a854724a6005c41892d31bd5008e0078df1000204d46f48013004637cca0891768047008c6fc800f1be204d46f48cdf001a004c07180070022095400b8deb240e493a011c013020638040078df1026a37a466f8001018202f40719207253620c49469350802f10bc8e99029036e1a2c67b400f9bee00041918df3065237e4009831d1bea04d46f48cdf001a37b405e80e3092e003c6f7803d24a220dc43a8017205637ac8d1924e802f00047038cdf0026038c0078def24a220c48d883291bf203040668c55076e0f3c1e3829d0c7e1c1ca0d400f80020c7415d8df4801b000400980ff1bea0c7c6fc831b1be60c84704831d1be2030409a8de919be00146fe800d1062511400b86431c061acc702400d802603fc6fa80051bfa000418e8df1284e50fa002c001063e37e418d8df30642382418e8df1282e4172000c01300024e24000800f002604140028dff001a0822002c1351bd216d4002400f8046000405f81351bd2004c07180cb19be004408194191c0238242d7800f1c0a37c46fb90271091008e00080bf026a37a400980e319be0edc01191a71be1008e1db800d1bfa02fc09a8de90026038c66f92b51bde003c70090f7020637b408391d7033a426444d8e070046382439191be8047004c0078e01020637d487b8ded001a37f43bd85bd11b638148af8df8801f00346fe8cdf0b5e16c47028e090e460c62006c1351bd2004c2d685b91c0243dc002c00f1c09) (q (ReplayFast.packedGroup 6 0x1e00a80069d7b00548e84eb7802a4142756c01526ed017600a805c804700540114e9f802a500a74bc01521bd3a1e00a8f649cff005475e4e7b802a4aa2738c015275939a600a8f789a67005469944cd802a133272bc01527211e2e00a878a9cab00548c24e3d802a48ea70fc0152109387600a90d29c1b005487f4e09802a40ba4e4c0151391381e00a8ffe9c0b00547a94721802a1c82701c01521591d1e00a87469c0300547564dff802a39ea468c01511a137f600a909e9bf700548504df9802a4532070c01501c100d600a80349bef00548894be18f8a2f826fac385080e3f3a6f9c0d51c1a402a6f8c4191c5537be7108b1a9ac7358c5ea4cfb877233ea6f6c7c5089a20126f5c0150ebe01741104de9802a028c80588b7214e473c0f34de19cfa2f226a9cd53177937767108b1e9b5b06341648c969b0f33bc5e241a58dca069267cc4490d2e33e26bfc26b097935ce9258b2296cb2d8439f8b649adf19445e4431581460c526a9cbd51aa6358e73e8bc49ab72c8c39f8b2497172e2c39f8b8c9ab333bc5e34d5397aa35063288bc49a7f1de42c44d178c9a283a686c4eb1a2d27b622089ec9a071ee41c588770ea533de00a93a1035a3c4c2ba842f09221d5484f85f3012a0e9a670c2e11dca030266fccb9085e4e8265cc575017a1d543728f1689df3c4c41e87b709dd323e221932089df1a242ba80bd09de19fa636cbc3206a2f5262ac01511b24e0c01a40bf802a140c9d081ad017d30463de8419802a10624e8c139138b005482349c3802a09e47ff86eb11c126f604b88c4936300544168f0f05ba2362288c4f10a2104f600a814f0279018e40a84451f3e0eb200ac01500c6103c4d88063937a3dbc00a840d00c526de20184450a43206c4e2428f851e0c5a113c68f0a41088640d844923d102c611380b1044126c632f8063802a018c121818893571eec25449a38d0a3d824d0c6871e35262640b934e92cf3a7c32c87b30951252e22189c2925b19842be491f80f601dc77b49178f7618c242ac2891c1d035e22a92a3221501960f1887303bd005603283fb0029019e227830e802b019406b80151296019c00a894b1d9626223f8c75b1f31035e203892c81ab113c48f40679b26245a032c06701aa035c031806507c6114c10b848b1311035e4de806310aa062406b865b12cd035e3268dac81ab035c00a894b00c6061c3f88067137a1f3c06a87ea8fe304940a692971259035e00a8067137a40844a540d581aa195432989d081ab268c32889a080cf4cb406b80d50902262400a87f100ce01944a589ab08ba42d44d88c108fe3019c0328c55002a252c4db845d102230443f887dd1363403c4d84c55a65e00544a589b10e663042614c68d0d8d304603280631e212f8621f82d4976f1eec46c8a1585ce10e2502c0531f4127b6170897d086e1ee41c58213247238aa4f4c6071121096e3de843104b518be32d862e9163103424c43d987b237749b390ec8c5f0534201862f00c6061a317c14d052e22c43dd862f080645141c489e90f864ddc45e87b90f6a1eec420c7510eae0cec12d43d987b221046e549e9870e22c24f2c8891321277634a8632934f1c8c4cbc8890e31264e5bf874116cd260e03f8a1492ef1fe440084b892cb14e44b24973a1c243c429a90fc92df2e545cf864f1735258603a807b1c39247603b8f4c9207299434e8a6291fb033c7c3847e91e7110421948ef8d1a18ca476d1130c6123a6275858c91cb06cc09145e5810617941f948e18f7a236630788d891bf08dc348823891b3183401a45e589aa4aba2d8c5b10efa179246bc10f2459235636882070d8d21ae36f88670a4516762ce886a91a703042e68e2a8333066497d803a919f1bb416f8752919301c43a948c58882230e1708312917b112c4d341b7836e10ea40ec081103910b6105842d13c922ee06580df200908fe40192cb097208fc01148b98f86441a450c579114122be23d8f5313d5228e5538aa90e662a92450c6850d4a19fa01dc03b01da4a6a44fc07900ea392a44ac8170d1e17bc3ebc7990b4603ec096466f85c24dca131c29504c619bc316412d8b4604b42cf47a78ffa0b2a17fc44f05fe428c53542ff889e298c3d38a6f0fae0bfc52f85fb089628b42208a4106f23fca3d3c44f14c611045208447148e1f4c22c88a310150bfe2278903120e200c44a8a590f4e22845388a53113e18c43db86070c120bfc53788ff14d61c0c670827f22250bfe3fe8e1527a20bfc90148a1889e294c22788a114d61e9c44a8a5914c6139c3a085db115e29bc28b90dd1d4a4342457c44f114229ac3a0889514b2176c3c088a38eb611042278a41088e291c2258a2d202611649c348a192ee1e9e2278a63114218042258a2d088229041bc88a30da61b943d387d714dd228e3fe8803088e113c44a88a10cc2228c2258a2d088229041bc8a470eae22b61648d4291474ef48958e709143113c5328e13113f113c2208a410896351c51644d785be1bb426b489d8cb6351c25448958ffa22541b18cf2912b113c2208a41088e291c5318a7108b222543e9880b101a1d6c34e8a65113715d438c4895a11e29ba443c2df0dda097a417c8ed23aa20ba441c019279121fe2e6857c90f70644906485d90061ff4245885d24d50c4603e831090df0b24809486d8062007c0ab48678ee6) (ReplayFast.packedGroup 6 0x20643c9425d84ba1d520eac65b0486075276ec819269212c2765c6070d0e18ce42581130d0113e63e18df71d2d055623a847701c105060aa814089e31a4c27c862d0c5613c409d44f98d2618246fb813b09f218ca374c6e90f6e1b9c09d862c9d6317d407043d38b3e0f4c2d14de99bfe050c0c04dd3902e374a6c4d3cd0c5935d640b806d19f717bc32085151f9532c63fd8792979b01541604bbb82962d9615687e11b11216604782fa82971f940a5800e866f0984803414b82960cdc3f283fb055a1f841c7806d10b21f141c18d6f04b237a236dc1130369052e19b873f0e862f2436d83370e7e1d0c15687e100da0fec1c78ceb1782196c15789751962052c12c931b098e4ba236dc3370e7e1d0c5e483370e861b6c7658bba8db70cdc39f86da804709040114141828200d219bcee5066e3bda364c24507ea0dac25743378e8a0cdc5e2419d88d6067219bc6c91bda1d1475887e5149a2d9419b8bcd0e63180434e92ba866f3ac41568ded00da1cc476e833719f64fba364c745178a1f843a28eb1170e0ab41fd8d75179a1a749358b611fc61b226bac685055a1cc43a28a4d0fc201b41fd838f066e2b346758ef9177a19343e189d91f221c7c0298e3d027635d442543378fc20ab41fd838f0f8a35bc19b438f871e4cfa758ceb11def1f940074eb19d623b9660b8e8317a53ac63a28eb1177a3b2e15786249d631d146c34ded88d60fd46db4de9a5d2077498d4dbb854a09e41614d6f850e09226adc34b24612e2e2209244956f17bc06a90c9116e01546dd4a8fa31e3d645c58a431ab6216439f8ab71b862a3a55bca43231e0d7c7ac8b8b1182356c42c83770e7e01b421e8d6f156e2f026b7c8590e7e2804528840d0441356e39f8bc90c5e2eee67793ee972b15ec0604b8b9486230477c8d41135e2e1621e8ab68bbf10342ef4b5f9c3e39a25a8c40d11e12ade206874694ff1a5c6f44a439ab6290c9558a7f171621641bb873f08ba1f3c3f58107179129fe5c38acd08ba0ddc3e79115020e2f12521ca43170e2e2c8c74a4391823e1c6ad8a43231e1cfc1ae8d6f27dd290e22e8bd31bea43ec54541f9870a07e44be81a31be1230677b83c3164a14344608b6714863b2c76e8bce9487294c5e18a4319ce2b4a521c87b179e1a143e284451ec1230677b8a930a1914962ea90248a1b0f0c592850d15a6149477b881716ce0dfc460865b0d1a2e345928467137f1f547fa48c194a628045e14525878614345c68b67164a2f54569837f24960e6c772812510b6063446f450d87863bdc40b8b8d16ce2c9423387d50a1a19342928a5310f62f3c3428ff48a4b205c5b38b8d164a119c3ea86911fe914361e18bd51dee2e345b38b25137626fc2868a5310f614945e78f711785149623387d510f6397c24492c1101a085c10c821b064216f434c88c10ad240d48b4450d9dee106e40b86911bd90f0e77b8a430a4a0f0c77c87cf0836193440c8b6114fe1a3434c90810d963db42868b5e94ff1a344068453269a1d6c9ae8b5114fd106e23387cf1fa215aa1e1c5251dee290c7bd8b8514922adc6a0837f08ce1f3c1e1810717750f0e328837f08ce1f3c1e183c10256106a5adc2431f952ade5ad824319ce416c55b4b85a22a14925a8c44527c523d61218eb08a4b3bdc52188f5163e2be47bc862f155610342928f1694873dec77b8b951fd61f3c35591150c9a2d447cf8a431fa21a3440b86cb0d8e143443d8b849f3f1a3440b864d0f9e3e7c9324b518d1a205c5a88ff59f3e122a7f5c6ab15f22c1c77c864d0f92205c346898b1f3f085c7cf4fe58cb6205c34686ca972b3bdc77c8f790d563f945ca4d419a822ef27e5c8171f953f9640b8489068a278c6984fcb8bde3efe34786d09f7b1124348823d0442064c45a90030426082c3af856927820f1c7ce4fa18d321e7a7bdcf7b15263bda7cbc57b0ea13dee77b86ab1f2e3dea7cfcfd10d953e5e3488817222a193411b92d50d953dee77b8f79102e01927bccb1919de2c6a7b8c46722f21a647b893189d97119c7654f71831a09ca76ec6870c0e15ac32d82630d0215d476e4d5b9ab62c7a00bc81b047a005a478c81b11e135be6b78ef89ab7356c8c74ef79dee2f6c5928b6725220b24960875b0eba404c5ec4ef79dee2d943e48f5908ce003c7b7c80b0eb621bc9484f6b846e078a7b2c68f02b118d63ad82c90ea5177e11e92770c6a177a7accd5b163d3b2e6ae8bca94933b2c5244f5789fe13627a9c7710ee60382355c6ab160e1aac2338b509e9b181c34390089e6b2b3c78dcdc315193c5e9428a789e2b48145b34a7f82562adc53f8b631b8640241578af891cb0594472435d8cb60d72788cdc315113bde9d987e89de70d541b080e09ddf10643ac463b8c7622da772cee515a50c56227831496cb2d945b342af8f6e0aba772c26b15211c961058f7080cb1a543928625028e196c11b89dd0da21b2c0278599052a019273dc36b1cf53b2e529865114952ede07d80aa802b00545db48ed802a23b240ec0151039260e00a898291c3005447048d9802a23622f2c0150bc908fe00a823e869f00541a7413b802a04ea457c015115d040600a810087e700541f94635802a18d228ac0150a29149600a85249bb700546ed4491802a12421aec01506b9105e00a841684b3005412c4337802a0cda14cc0150531))) (q (ReplayFast.packedGroup 6 0x3f1600687529eef3ffc594433b86760ba2737c00d1b2d36fe6cb9139001a1bac8a84d978ea61d540418418880b0c1c4604063880a018a270c0530a09100e7e28f771cde243c6df411b8806111408d84b282eb4a840ba43d987b21cb2211c7e124350f660ee91510845046e1d7811b03010c1e18383d8896313842584935894624d23eec7dd207615642a58d96a077368c2a6908ca06f40dc3a0903998321a746115037983a1a74613449990361262736ce6d1b4642942a0909694db374432f8a6c9b3b176c27290248fbb42946ce8553211107663ee81d8a06337fc1e341e9828e07a2817d04f04b23a5a815d0390fcd2146426885122c53e0632a8d7894672c245198afb1666064493e4d0b84c23d6a31bc65b0c6d1b8e68584f70dc60a444764f4b810201f47a5831295b3101c7c047258f161c9401a4ac9959219543298ad897f72fec3298bc09a83042c0134bf997f23502813cddb0f2d408606280d106e5407e3fe844300c907a611b8691089e07a404e900b0c4a196c91589dca03b0b249484e7f8112398a457c151027e39fa392c1a30e4a22ba31dc63b01a90cc619882b29d8313dc3824dbb8a2e425a4e8c38513a12a3e3f28a8e83f33e1c0fc49b187e236ea1e1c7e5078525464a889b08b6303dc2d844178056105a670c6851d81075640d81d49073110467046e18d1220e21adc6e106b5258603b896082370f5c08d48298c1220a2083c7d3020d0c8e1918752816b026405a501b882606121ddc06107753a7e03e8e9e882f007420b4e8781e650da072c55901c9242e4858e869ebf1a249f04e699ebe39a280ac8171d45403e26c87b30e59379687190f50a763792801d0bb1b6214ec8594e6786e60b1a117c407088a08bc7334fff89d22c9a5b4c4e909ce2da234dc0750d352cc670486cc91fb034447e495992b20d745984003870a1f147d1840b050e000a72bc4071c1a395a7f5c449081a08d40634e579cae00bc4e24b3d99de2cf27f1c7fd061d3e7e18490149f2706247b6933293a3101c21f89d1238929b62038243136e160c1079364852f0a1c0a4829694cf29b439c8a669ef7206c9124a6d94da1cd45344f798696149a7b8c44706be2d42328cc050ca2305a7b6c18b0222062278bc06d0f663e4c6fb4b0386ee2c0a772c141166e1cfc59a4edd834600d2765c1a105ca0382087c10f253d1a0e0d586829d6306ac758867f0f764a1a758c1ab0d0105e61b682c7058a05e419f8ee4831f1a9c6ed414f889a063c1da814f1c190ece09e83b29cfb113409e8e0d075d2d7e21e8b5e820332c49658799020212e26bad0211ae9133614487010f721332546ca8d061d2b265648651159537160a08b210e722c8a6dad20515f1239e7658f908a87150c6d44307860e239c6da854b1b8939b68908d9d0a8e424271dc0fd1b292d6e32d8b5a9b0f114c3c586aa9ac71a144254cf3888235b418783130f5e07446ca4bf98ca619545fc4bef902e33ca3b7c8170f25120e2728bee845f11ec82d822f09061dbc7b94c09a22a2d225dfc04d00a207a227cc6dd263e131c79e43cb858e0f2c160414b89ea13e20a0c14b00da050497f8edb1c1e0a2c50b4ae18c16305231fc63f15c1050660481410e8a1ce40a58d63177d30260a08d870f921d1439c8e3b178d05060a08d871cda302439e8bc09cdb05046908ef89b0f052c6b1d0190dbe1f84156931f098e4c6a24dc6910935356614481da982b3b6c1458034942f37dc09d417b82f61b1a27cc6dd09fa13e209dc13b12e912a62e9865b185105060a5814125fe4c4c0368edb1bee1f2450b8e6d0951285e036813a8283052c851814b0fca067c40b806d142e30540a087990f220dbc15a82bb0ed6490c14c815516c505063f2814b033e285c60a8141102e01b42fa8d590f26406414c885f07f6300a6acc5ed02960a2c0a0806d056a0aec6ed8d590dfe217c6014d598f721ec473f816907d13056707814a9807059c5e84a179db6205c3e0806d1ba633cc34788951f120db41b785cd142e383c7b0829905120aec228816902aa4c0a5e8c2310301138e2fa85ed09c52eee3b593069767059c23b83e2974f0fdc2398b6382ce0f8a158c7e10ede0ac439441419db601b41f88383051244c438083b10dc205048814a8d9b2a0c4a527c4fd1cfd285e03685ea8c6f13dc50b93dc8bd700d473f835b89e61bfa0bad35d053a04040ba41b78be617ac070414b836e300c1ad8bbb02960fec32d82a10f922e9c6ba868d0f86205c31b8ea3149e1cf45b084591fe918de34687e5149e1cf45d98a4d178a2a2c0448d630c6e2a3461486d1108a0f5472d4a8d9d4a159472d46378e1618dc4044a4f9d622f420dbcc03029606dc150c68d0f86205c0a382370cb601944ee86d108863a8c87c81e8836f052c5dd835b180630543a187350d1a1f0c40b806d07f6196c1ae87c91712293c5da8acf1fea114c22c8b6307163a8c546808920123f043d9860b0c0e0b2415081b6982b196c6ba4c039ab2300c39e8d871779300e5dd8d5917a2300c60a86551cf92e9e5d3873d170d35665dd87350e8635645df4eb19d0630523edc36302dd1a0e46c8682895f1a14402435b82960d6c23884731ffa0db403693491ee6171c758435b9e2e052c1b687db07ee0d6c0368edd1a6612ba7acc3c701524f0278bcf7302953bde11584b29dcb) (q (ReplayFast.packedGroup 6 0x1bf46164281872e1d4208fc8b5040a3e4a056c0ad1f9e1ee44b5811e8447256434e8b32823f02b4140811f0cbe131208fc063015a0a049cf88bd024a0c947b28b010446395c28681cb023e074a192c0ad05024e7c7e78387160221e472b8331058e1ee43dd83250e32133c7444325864a13fc81d84d920ba0b0a192d3fd061d072e5878a33075e125208fc75b1bcd033e7778f25180d02b67fc8e0d019e1f1416a80cf0f8a3d8403180ad13561a1428684451a561012056c0630a1a26ac27f80cf0f8a3d8434281cb160202b423d86ab0702098408f87430e6e3bbc192438193561f141d687bb0f6a1ee4420855d0a1a0e043a187371dde2fd45538d9f14dd0e06355850d09fe11ec8c78eef1e4e0c967328bf5154e022453741cb974e033e06789ab1602043c47c8e7d1cae09e43758f56819f2c043e280cf05120ed41d681390f761ed43dc83871d99033e7fc81cb00c62c040678b0f07b212dc1c0806d1cae00cc19244b796f630b45d5908f18550f66031847b160202b40678b0f039611141c08bed14ce39640448aa317ae2a821c0d2ab168e2f5c5a441cb9ff2018c2868b01019e26ac1c0827907b20c940368a130396275a1ecc40507b212dc22287451bbe2d2225bcf5108890e0637289ab1602033c1da83ad024a12dc1c0840596e2296c5ff887b16690e061c083d98c9e195460c4381895a3a2a192ce5711b200c4317411f8dfa1be47f7879b0f460e043f38fff0c2a13ac08f8ff307024aac595411f8f920e043ec8b2e819f033c3fb89ab023e018c007850d064a098442d43afa17e19545194325823e0eb41c38330819f26ac32f811f1eda2c043dc86eb064a0ebc72b81390102031406780d107b210124d5c65b135528ce5a9845908ba2bea08fcfcd1356448c58080630f8a143427f8ebb04f2047c7b189fb1cad216e37e8f7b1a2512de3dd87b51d9d047e1308063160202b423d8f7f096e1e8c8238a33075e047c42d8655206a1bf47328ec31ed21d047334a3384c212dc3d08f7f024a28cc32a90350c3d28ce25b87a314662db47bdc6fd25563bba75dc0631f9a448c28689ab0dca2c041da83ad024a1eec1ba87b51d9e3f7c42d8655206a3aec30f485b80c6411c519885b16db1d0c7bd485b80c61f54406896f16da4aac42d8c010322297a823d0bf0e8619547ffd2ab14653f7e27f850d08f612b485f8eef216126ae0a689aa9f9b1b947b6c0630cbe143432d864d1eda09847bfc3bd096e3bbc3d086fd0c363dee3a08c0c9edb018c32f850d0cb6193458083b5075a04943dd87b51d9e12b4777858696030a1c8f74331858e0cc416146ab96021aaa73ec3b5075a05243dd87b50f7239f27b1c6eb005a15ec46c8d2f0fc62102697c6e50af634ba7abc75706761d42792c4e509d22fc2777c4e709d22f8a767c7c51082020c2bd8e569d9b1c1471e88409cfb1f140878840895b0ef479284ac9ccf06fc5384e0d851244626f3d04110153796354852c9bab1edca078df69b9710643b490c09ac7503c14c8d969a8b14d48594d0f8a7e14e48574b2794862e3422e8b2496032c3c5808d0f0daa1bdc47f84e916d22c9c22a8b8e898b204c26249ab93560eba697c75710ce0ba225bc6f90e8212dc37d4d1389ce3dda487c3851c1a0c2c4874d0f96021cdc5874bf3a5ba4c3c49b80df04b92e9e70a93d10ed23f7a536d1010ea1212e2bd884a9397036c0648372936f06c44f549a781b60ba470a8d0e926b036c733422f8a6247d4117490f8f7212c4706406f80de23c668f8188916b0e14219843505ca40f403781888e4f0ba47e2462f8af6358a2fbc1411ea11716820880c8b0f18845fe8a5f18021cc45b945298dd6365c8a88774896315cc3ab44ad980a3d8c610428d89d6303213ec7fb095a4f020a7c14f04fa0a3473e448389063012251c5731069040640c8100888b29ac6118b7b10f62d2a202c4ff080910062e285f687df4d542518d1312690cf62c38ecf1d99046e2cf8937060d018e031881b046a051408d42cd9172140a14bc7690349018e3178062849b4ec41ec422f911241220bac1751169089e346915c821f020c2b98e5680c71004222810f07de2fcc445838700c620641b6822f0961018e0878401058e0a5c08783ef059a2fcc706838707121ee4200888b06d60d7c1ac925b08060cf416180630566230411389b7049a4ec44d3830688071c1471e8834867b38f43ab410f888a3ff42008445021e23c2126c6eb067a09340708f530a5215dc39381d30f663d5a087c2431036043a0cec8890ead043e200810f1eda4d941ac836b050209e414b844509663e4c107819d2252089c1ec8f7b0a5a1a146cb8dbf0ee21aa21ecc5f70b8e3af40698eee821f0a245368359056a0dac1a2828104f2098414b84450f8a090c113881b136e046c27f8139074a05c45d382cd1cae3ffc20c848507b2003c08783071112411a087c419244e17dc75286af0d764ec42e385771bca31541938759080646e420a890f1396372c6978dd51bce3514389810e921f14ec7e68f7f121e39da1ecc41907b21ecc825830711120e5c29487591c3e46e2825c5f72762456c2e3872a974f0d6415a836b050209e414b8401088a06745d383e90c2638c489487b1281e395c070857709b241268df8758a08f46fc3a8503b8e9a15cc9fe4fff951e294c5dc85271521) (ReplayFast.packedGroup 6 0x5048c7453d855249b415f452b84f223644258e068a1b238415290db04bd13862e98522899b1d747cc44ad8f6e4d5a1ffc57504f23d5c6b783830f8a270c46c816524463c4c9dc8cb886bb0d740a6808101060ffc4ba44838fca1d0c28642b388720acc1934445880e000a201c6df04be100a1d7cbad1a1a2e4a1d1c08905ed0e863fe86cc871310cc24082b38866082c21c422f9bfe07920ecc9371dc61d4202bc5c3276d000e02b838900060a24266801911ee4b9a001c0571ff20e843f18063000610fc226844b07120ebc286847b0ffa0ec411784ff03b20e8c15943b1a37e3a943c843a38f8a0e8c20543878532409a117c22f20050ace3e283b10f761ed43dc8387281e21042b789a71bb60af403892a705650ebe1d7850c880b24dc5f983d98066088a1c4c057071223dc1ae43bd8cba48d21d0c00300ae10fc2258ba687130534140800310060e24441835c871305349eb428185121c043dc83b0845f08bc6d38547215508be2a985391b510766144828709fe1414264889482c7058c3188279050e37520b5c6ed0289031e6e0803480af000c0b5805704ea112c21f88030ffa1f140ec865f0fe61ecc3da862d07620a1c153405782d6018c001843f00ae143414480c682d7000c0b587fd2282197c0b5c063000610fc02b91310a19015e140800302d60e84143828904f2015c031843f08961ff43e2822f054e0e248a08063000610fc0b5844b04f2015c11787c505120a1c1d08281054e197c1c4c47b075e003c80142a79f460f6427f4281800605ac1d58279050e37544ba416b82d6000c3fe939283b309d4225843f029a076427f41cba1e6160a0b5c16b018f383c0e580570006112c21f84ff018e0ec40ecc40509c1072e02b80c7029a0ec20b5c16b00ae000c225843f00c644c400780c70762072c5f98033045d031e001844b087e018c3dc83870e4e032c93680c711920afa0e5c47b024a072c801416b8006200c0a68163922e0ec202bc1d900c6000c21f847b0896113440189fb0dca2154286852b00ae0eac143852911120ebc0b5830b0ade381c28284450be20a0415580e102c62f42140c063000610fc23d81d910aa14342958057050e112c2948889089a0ebc3728803075605ac1858505050211120b5c50d075e222423d84ff088a4ec42e092cd0302062c301816b25e21abc0188ea080af018c001843f0dca27ec22588030ffa1f1415383b10f761ed41c488410906243c2b7857500ae44ac256823104820ef2256c9210d99120e001843f08960a9c1d8838710aa14ac03181d90a1a11ec27f83af09061b944fd88530ea6221422293b100ba0b1a241c7c5087e112c37287bb0f6a2104444872c854f21542958063000610fc37289fb0896113440184830616138409c8149006a2094153833186620af2241c063000610fc0ec88550a1a14ac09281cb08f613fc83d844d087e018c22581d910aa1434092814902720e8c37289fb019e12b4153825f059214f4241874517f23d4229ec4e716d213a47bb910b171d12b601a8d2f0a7a2fe4256453d89ce2da42748f7714aa21ec5ee452b93f60d72294c6e510ce46d43ab43d98a0a1ec4185422f97e61bac11740958a064e9c71e86eb07b1015e2b78057012a24d41dec0e124da0b1a1d7d0bf161e0ebc1de44d3867e3f12198ceed06e6040c2d3414588320cc40408d96818f02b487382be8007000c3488145046e031a0ecc81303b1133e0d3868b0c1a15ec34044c581be3552260c6d50e2912563d987b109b111162228d0f2156152c85b4445a176351486144058dd60c2e18584b087b3148c06f8726876b032c0668774866310643a580d10a510b1637e84b684471bac536411f8dce403a056c33506e5000e162811f015a3e1c4e88031070a018c3478003136e05ac306867b04460cc40e98877103a10ca198c2410311088e08f868f058a02b47c389d100c600c41c28003136e183433d87c50d622012001c0ad070a3e1c4e882c5023e2f8434791c5024a222c13080331f7245146fa8b010f8a4a1c8ca868303a620148a48d390b4a1d6c35f84db00061f1c404806304460ed419890370e8a1d0c32843b5876a2a3c3108bc2876b40dc3a287431811088e854806304460cc65938de68447018c4b780630446193c32a8331167d088e6988222858b047c580810e85031cac00882c4823f02b408f83b50fee0e143e28f8713a2077426884cf09a60a043f143b5823e02b41c287c51f0e27440ee84d1099e222c1308fb9228a37d4031865f076a1c7416293d109fe00c41ec89cb13d626dc9ea867b0d5e1f721dac65f0fc50e5e40b880b101a1d6c34c8cb10d95047e0568f8713a200cc1c28df5072e205c222852b076a1f1420285ed058a3f746ed8685023d1116445876909821caa202c0ad1f0e2744018838500c61f1420289eb27aa3d821dac3971ff2205c05691c5024a3e1c4e880311f7245141c28b010f8a19341da86bb1ec10ed627f8307076a1e4430e8dca880b4a1c62e4397815a3ee48a284ff111609846fa8b0100c60e5c7fc83d8872f3e1c4e8803100660e14031840507dd0e061cb85550702437429e90d0880b0c1c35d93b10d5e31544db43d994862a445298bb9171a3de45ed4397872e25ca1dacbc3222a2c621cbc96521b214fc86643818a9214dc87643318dfa202c22e8baa864b)))) (q (q (ReplayFast.packedGroup 6 0x1452011cdf712e9000e3e2800300463e1c21f8385088a0fc43f082ad1c6245fc0ed811104f23adc4e285e503ba047a011c00300c6101c22283830fc20ab471884231ade0e3c0b388fd08fe09641a08728800702cc001917d016609d401187c5088a07f41c187df018e05346b781391bb21fec20589b100dd031e05984450fbe10246d9917e8167000c0598be1004502ce00183850266000c2228555087e35640fe81db050e09841f8917f070a3e1c01189d1021e1bac0e98523076a171c06e80a5074e0c9c2d0843509b6114c007817a812b0b8415940378e663e62001c00306ba025422283f103fa008c0598289006d02ce059835d0046025422281fd07060fc40ed8e0f100604e40a486ab0d061064152825f0bde1ac2059c35d0046025422283f103fa018c4fc828104f20a1c3108424812b008c031844503fa0e0c1f887c5012a05340598139029205aca0781630616395c70388030a7a0a9c19840b3812a008c222838307e207f403182891ab244c436f92e10ffa200c27d81630272100c34182e302c602cc4e582bc8167382477383e302da05c43684095888a0fc40fe802322fe27e44018279012a15d47ab87b70f624d5c1ff4095888a0fc44fc828704f20e0c05987b70f62051404a88e4816711141f889f900460e0c0fe940f02c60c2c70381650b6d02560b48e93268501be0599359018d008e0118003880e219400140238312101c04a888b050e3e1c13c802305120e148e287c50d0a274409c857b1386315427f88450929008e20380231ba2000a011c095080e222c1c28fcf238a10fc15982e50592049414482611f0e155403187c5042a1fec0c484ff000607344e8822300de11dc4e487910ed6008c6f2406f870a10fc8e282b300de165a111c6eb0ff61aec0b88791237e1d3426c8613056a35f210ac095070a10fc20391c505660b244458fcf024a0a24130855500c61f140c48f61039b061c00783af0e3a0c948828aa48313101c8a2809482f71bf41928c2b207212fa04ac407000637440e681390aaa101c00181fd02f602540c48d6f00c608541308279058a18743ad876d236a124403689f51382286450987d30a2e130210ac1cd0272101c001817b1ade018c0fe83830f8a076c401850d079107362aa8407000605ec04a818900c627e413082c5000627e413c917f100635bc1c18063095a14ac46c92b902ca07343d8922326760e3a0e6c00322fe200c25689f91ade14ac1c1827911b24ae40d481650ffa07f453685791bb6073415480e10bea1e620e6c803000608a41f1876d10d21d4a0c4cd6f07061f141448ad902721c141d684a6830f033c636417b830e101c00181fd00c605ec13c8287075606247108139039a0aa4429816b1cdd073609c87df07061f141f288fd22520fcc20c8dc10ead06260c3817b07560a1c13c8261012a101c00181fd10aa018c2aa87c5058a0c1c09c83f30446135440b8215056a07342b18d7d031108563e2840700060e0c031855503fa215404a817b04c20b1413c8307030e0eac20283f304461354143813908321ef43e3857709fe1b6c12482bf1b2e1d6c3b6865d0a060e0489a85f51d7a059c68d8214857f098416289b5236909263e283ab00060e0c13c81fd00c6155418383f304461354143813908321ef43e381250c9a19143c8875b0a06033c2c3417b880e000c12484070006061c0fe817b1c421f7c1f48163027205aa0bdc4070006076c40187fd03fa061c36d8063070615543e28307096e04e420c85e10c5e00d45368d970aee37043ad87c702f60f841ee8b571ac608c4328417b8cba05ec3c682be8bc326c400144b7880e000c0c381fd02720f260b581630585061e0318555080e000c1c1917f13f20a1c25b8307030e1edc3d8841902ca0e3c99e92b8860f261c4ce89f50bc227fa0c3c633080e000c4fc827922fe1ff41c181fd0f8a29b40c38dc10afa0f243b58790830f101c00181fd13f209e43198a6d07061ecc0c38031257215f406e81b2830f101c00181fd13f209e4319855510aa02548bf8287096e1ff418382b507c24d240c386c103010c1e3e384050c0626d41748d970eb6140c99883068c670254203800310aa018c8bf89f9096e09842aa82c4896f1ff46ec42c5801e0b147dd8fef096d02560a680948a072f2c7978bce82c70a941548726812b101c00181fd10aa45fc4fc880304f20a1c0b1850301290eb63d987b50f620eb440187030c663e2c71e428d851a2fda38ec6fb0f421b5430f8c0a875f0ebc5d7471595322f8c0448a5e800338647488000875f2eac1d78b9a8dcf4ffc02583028b6f184c09185b707c500de143827900c6188421283ab0272043c3418a6d11fa00da212d17f10061aac3418165071e4ce41f187b1084a082c81486bf85321d4a310c2b517dd140e28193a71c7a088a114c865050e09e403184ad11b21884114852a8c073a342838ead04450fa61c183e9247e180a358c8031e0a1d345ab812c8d5700b428293588d07106418580348cbb40fc3548dfd16c519467aa821482f705ec67e462f90a6496c15e450d895a106428687b30c6615ec2bc8035054a097c171862107c6059c6ed82bc8c433524976867c895b12b4a074491806a15ec248461d9b2e020420c8f97006918560a087e88c070e0c1f28063111648cc15e45839a422fea2aac4450a93) (q (ReplayFast.packedGroup 6 0x68c20c834f013a0c0a2dbc74f00691686838880c84ef0e3413b41518d2a054450293d28b3703342b785e90259161e22484731ded158e57b873315e9157e1c58daa8aab222438d85a48a7b205c2f684a90f2d135e220809484ef09dc26b450384d613ea14bd3d111120a5a271cf530ea512fe16f838284f3027413c44018bea1004271403980724cda188c081062108ee11f823b0146140c3778363118a34141e1423b8a0608fc3778003231e01b43a18735078608ec79a8b20870f03fc4c1423b8dca38543b493d104760b942b78dfe8477110c34b84be83af08b411d87fd03ae4b7c041856f070d14ae34b809f19d1146e16f83148a3314a41634099a2921d443ab8099103914560d1843889c313843a845118ae600d2287c1a31b2d12fe25f84ef09b1053e34b9359214e15cc0a743838d16267c1c1450d85721ca2282c23f1526140e8c787430dde2a3a27dd0570df113be0d1813703c513660e9875305ce00d225fc1431fb112de2ba90728963112420691e8895b458c2ff920a802b069c3458f0f078e0052202c4050f1512561709078884b39143898e76847f463c3a186ef047e2a3a201c44105c2108c21282d6847f08fc20184838ed2374a201c403231e120c39a8743047e2c8490c8491868a2fba241c7350e862e22212c3dd07260d3a211c44105c205bc18183dd00fa02847028e69098a0cc2205c37504c21112204c0a10a09101e1708388880b0b9c7344403a31e1d0c3778a8f103608fc2f792d687ff15d444a43e98eb64db21aec575018220e43db835c87cb0b846d588d3209a387a1f1c60727f508fe377823e85af0b849b68773071108fe001823e848b08cc122423f85ae08fc125826107c61cfc202924b16590b5e11f83e30e862b1a11fc24b04c208fc7ad874302560b5c13083ff1eb50b5e1258403049609841f2423f847e0f8c39f812b05ae28ac2118ab285af092c2018a291562054c499840a847f0f8c125823f05ae098439a83e90e7e100c58984070811100e40b840287d3492c58843e5a4962c8216bc3e30e7e0b5c11f83e50496098403689d50732492c1f48b851dc908fe1f18743157a1f241f18d5f047e1faa201c91927a21da415a8ed887d30de458143e39a16092a16bd18f0e7e092c130812b05ae492c5178a3b270228f216bca2314524e04515424b8006092c707840315aa0fa4707840304962e4452b82d70a922ca216bd29708ba04940978bdf17ca384c6ae8be88497000c2a4824a84d30e441f1424b892a383c20184831df212b42588e83084a092c1bb84908497383c1f484031df2214425b8ceb024e463c4af895d16923b9409c8a7b01120d2c0f090fb1cba0bec0f8821b08be092c16b8269111a47ac411923d0abe14642eb87610d3e16fa25bcb0f15fe0ddc0834425884a2c7a258d18f1676109490c8d310ef6305a256d18f155e109490c8d310ef62bba24ace0f0806120c51384031c1e28e41bb8a611df2124622e810689070fa47078403173a3be43298b8688ff1574225c2c90ead11166d58e7502dd10fe3728e9688071524201442b8cc244da212c7cf0fd6193472f845d029a4862201c4030849101e34687c9080d10968c78e0f07fd108e49d89390817397c22e84890432086c23e9183064216f494544098e7e1f24204873f1df2102c5cc8ee514ba276c22e921926560ddc7a78d31024e397c08383210b7a2372205c4eb125e363430b8a3d01161bcc925440995b613ac31f440786ee3b442fc851b2495100e707918f080610163a1873500062ed470a83c3162e2b1c1708dc31529100e3a1881700060fa470784031c2a4f4448c93e707860b24170855d068a175420285890dea492c17a8a78880b2aac90c8abc88071d0c39a83e91c1e120c3ed84030e861cd478d8b208807000c567440181b60ce435f4175881a05d21ffc743151d0fc613580891c6d0fa62a4800307d20ffc20683f103aa10042b543ff87d2383c8c78a8f0e861d145778c0514d2339c5a443f3881a090c32d81cb0ad50fc61b582c687d3463c1f2cef9047f206c1b687990bda3dcc3b6806d0bea0384326840d11ea08fc6fe8a0a87c71bb428743e1889e29fa1dec41307790a3e225828e87bb1bac25843c98c1214421d7c45910b90eb60648cf2875700646f4423f8ff608fa05ac69701690e5e2158d02871f49dc6f54383858a31521aeccf719be13ba0fac1f512390d5e06f886a866303ec74f413985c24ffc0fe86e70036007c4d083250f7204e44be43258182234c2be42278f86089a191c2e11c5635b47a98fc4861710ac4e443078eba2552171c81900d50b1603f80830cfd0afe79986071d2d0ace4aa92170eb64da2153c6df0eae2eec9b9428981be4632143c44907ee47a2140c7b7115e4f4a13cc695003605448654275847a1a442248f5884bf0fd415e93ab030109661218e268493145c72d4245848a0a62114c12f2055089622082e10645088e4389010842b0c7c243822483fb4ffc027830283b708c41208298839b15d49a58523076a171c09641898aba06220d8c623218106263ad899082f7206c257416d8d0a19f20a6c217068a0e5a0a4d37313220ba406f9306828b0f542b286d0827335b40d84133878a3e3208fc04d1f3d04462ae8834821f032c1ab8339151a0c4c2cd8796818f1a3494e40b3953602245f3406f8d6e) (ReplayFast.packedGroup 6 0x59c249874708e639ec1b5836d02ca090c7b88dd108e2206c235825d1ea6174c384838f0a5a1a3c34280ab036619340b8800f0e4e08247b381bd1cc505c61ab861c82cb090c0b3847308e2206c1fa81710e3a25dc0d283d707be0f6c0b282590d9a172c3548673057a0384608804d020909660d2816707be0f5c1ed85c1273906960b3847302e2090c1fa871d10360a1c7b88471000611ac0d285c11c123af41b285f50302196c357850910da15f433e87b7223a184a0d2c6cd0b961aa40708575020a4f7c0c0417184863dc46e8816708e611c41fa846b090a0db41b584931cf63af43a385790b92172c2b785770b9a14b43af81b3015619347f38171034a1b7c74a41a589fe06942fb8186834b0edc8448f5d1f523c3407a88d682e319341ef816502e2069430889151e161b7c104c00f0fda0c1a0b3c81b07ea11ac3648c750a42090c12c880306da0d6410485e302ce39ec384825d1d7a1b9a384c05d0ba61b32104c00300fe00ac040801900fa01b4970829304123fc448845e387ea11ac4cc92230bc6058a235c43d08d60fd429045e197ea4cd45fb45838bc229da294d35b0a660d7c142937c85d340649ad835b0d2e305409b84ef00b2164c2944229a72a2f6c114858305d1195e2de832103e60d248d442e9a72a37845ed4229a72a2f6c174814116461f3c3f5939517b6050454792ff1c1e406402a822914a226e4326827b1c39128e3f487cd02010ba69ca918f17b508a617484a3272a2f6c0dc822904960984253d10f0fd1128e9ca8bdb037208a41258261028235ca114d39517b6129c5e08229272a2f6c253814109462c8a253c4a70c6e2f4a114c583045113e634e810089474e545ed858322290f9636f8ce30f8211041ae82e11c5603042518e691c0a48dc4be83e51ada0b5c448843e894f4e540dc8bdb0877152411f41fd8dbe20841708705044a02f40fe42e980062b420eed14b17b1040608084a6823b0ba4707410182022f140ee8bc7134a10ec5ae811d0eb61d745e4866f151213e40cf8a4b02022f149b982c91c1e09846d08dd3176113e64c886df102236f480c83710f2617042c7912b1bb63a540d58272823b07743848d1b09f2492c58d843b16ba195c5e4872f17961f7c1c58101178a1b7c76487c1134a383c80c9343051609ec92e811d00691cbe0ee8d23178d195e27c924b1636195c2a48bca8caf13e49258dee89f309840808e0f178910ee0808bc506ab1b7c0afce2f240904060808b5d250a07745e3870902022d741aa815f179210ec544415f88b2057a21dc1dd178e0d540958bcb1c42116c6e38b1a86ab07743848bc717060d540ee8709178e205421d8bc90eba22a4135840f1512346c63a443b83ba103c7108178820307743848bc702020d569078bca820304047108b1b1e22364c3ed410182022e0c0ee8bc717921ccc3ae8f99151227dc0ee8bc702de09849258bd71636114c2af410183ba2f1c4d2843b179604045e488a904c209ac544865706aa05ba080c40f0f7e10f41b681010e5d10ee0ee812b178d07760ee843b0c8e2e0a21dc1dd0876374458d443b9b8e10ea253c003159507760ee84a717922f1492c8bca894f1da421d41dd800607720a5c7e10f82052c1c584a683bb2b2c3f387e10dba1f04156931b25d213e40ee8f21071609849028b5c8f2b43ec353d02305e910ee3538bc927a2222421d87951e8e163c0b6443b88761b940018acb178a1fcc58d88c11c563c423f9c6a716ca2f22353c43b1796000c56586a715121fcc78e8bc48fe73d143f3c003159604d458d46a7a6b61ddc21d8bcb27162a3a21dc6e5132e34221c3c9e51a3106a65c6845916cd063e702843a82db06a404188170f321e4471a85cd0e921bfc380930700aa05b43428677070e33f20b6c18f02da09ec46c41a98106170436f90191c1e1a9c98384c9102e17d44a389b504e63af40d48c148fbb405c6d790b9218a431c8ee905e8d4f020c36f86a7102e26d446846a78b82406435393068fb3018403d85b323c51f1e03e80830b451ed6348881705d2110c9a7879b046e2efa3d9c3c50f350ba612982e9237225fa3cdc25300060a4a31ac63505e917163d188ad094912de34c85c48133110c3458575096e20f475887ad0f6e44cc04c4357906a0d5c8da478b834e4c843d791608ee710347eb435585c211041aa835f1f8a1ee41c4476191123a94832859e8e8709ac3a1474f9c5e0bd23a5c147203e08dc367474380062ad239ac14727ad1cae0268873226516062d5858123b51c9e0078fb48e3b1fec747471b805e006c14947138f9a359a37ccb551ab91bce2e385228dcf172c36646db8d1a196c50b8df709ea18aa193c9e9064e25d235fcdfd16de37e230ec6df0c3a1c12325c6df03b6499a268c845126e14bc268867a83eb07d4325430794a629bc538830714b11ac65db8dcd058d1aae26d8682860f1cec183468384c21c122f5cedb1f1217aa328c6df1f89184e0b186128c8b1b741ad931a8c7f0bc481946338dbe4d2a317ca4f050118863ef8f4726c21b743df82ad263e1d3c2638c148c3b3e2c3934617836e169a301d26d1b7d02563758b95012917fe14c87908bcb302c0978a6e8bc32a640978a20852f1f8414b45bf87160d8c4628dab12fa0b8404b84770b7e1afa23ac38b1b5625f423a85bf06460d844de45bf8dd6))) (q (ReplayFast.packedGroup 6 0x1e5a15ec2cd0d12110440b8805269e056c7a58eb1058a0b7416c830505790b761b187af08823d2c18988f3013637f43c942cd858a110434486770ada0b3422382dd1009111e22087af06c64a1c96384391c06026c2f9844685bb0d8c166857101060d3c22083171fc6028416e8034859b0b142b8856d0cee020c3448441005e006c1c9890b250e10e47018e0105b2026c18b8617102e006c344934f05990b1634482c506b9111e2208313062e169c16e8eac883b3d4c9b642819e0e13dc2f3828087ff2d3c3998b4a87e319e444843e5850a07f2148c2610a4d09fe36f80c104fe0a44a00857b00690f7e83b8ef887b717c475a414f94c6145c529413da14e15cc0a783a90a3604f20f3c697089e028c0f3831487af00cc00f829281232bcc04843d5813a0c4a166c2cd1d4d0f362a48504876b1a3c348824a8757236c7438892874b006c1c9897d01490e3e22186ce871316140474381a7ee49842c04359874a137219fc2f304450b2e6348804857b06dc1d341e79b5a079a12fc1a705c20b2a11dc44f062e0c3c04e84be843b15bc961899083f3333457b41b390420f92032c1b300ca08742f281f914de0d9460541f9843a01946058c2b00062bd42f2892f09d22f62032c35903f21a4c19f806504be2df411d8381084508ee12f8b7d07160cfc0fc8a1906ba36ac6128453057907e619f81f90d1a087412f8b7d088204e4170838104761b7c065926d15190e06130833f143230ac0018af5200e1824305834e867f08745378aa7067e302c0018af50bca38a46158365925e1aac4ea433f867e30ac1acd3131db64bfc50c8a16867f000c57a906907320e7c3d18125067b1bec26d83078d1a4f5a165c9ed105908760d9825f16fa0b2c229844300ca2eb422e8b4d071610d40c68307184a0874334869d18350c1e229825f16fa01945d6894b08ba2d32165c065175a1a4412f8b7d08860af461281a7059630bc87d8aa70916085c99483c7024a3e844a842cb857a3094348825f16fa110c0328bad03f226245538c2b04d6122c10b878926510af660d869d0b41019e902826109123e0c1a282c900cd0a8e6a38d3d2015097e0d9920500ca2eb422c8f8304c20a8c1a282c905da2a9c033825e854701949188bac84fb262c10b84ac83f301945d681f908a609f422e855f169909f60fc806521d107e640b82cb0eb607e212fca6f00ca21445d6425986ce111c14e935d0b8e387c07e88c284af125470f423b85c2194211ac7d508ce202c3ad901d26e501967b88064843b180460d42098f82126a032caa700062bd40328b4d0412000c57a8065026a2d32104cdc31855019610e80650ff611ac5be820910ca2bd41bc823508920d7c7e1937b031a114c20e406584120f3423883f7046a112425c858708d628640328c0b17b2306c7ca8bf51c1200943af420984120876553846b16fa000c57a8379073209841358e0f185508261fb844708d62df40018af506f228641cd87470bc9044616481110cd507e6838880a8367000c57a41a5880e36ac1a081f8832f42fc11d8b0e82cf0cfc0388fc4805b000c014c8170d8e1e6401686910c8200a4125852d203211e40ed402d8a5a190440b86c70d2200a41258c2900aa140401681da805300a40b388170f320aec3fb4171947e04bc59c416782ce250c0ed852c82cf205c61480290d8e1a442968a0702ce04bc48381da82cf27840ed40299c1e274c40b86c70d221904296820306c60f5461484ff0d0a059c2e89137005231746ed416787021c145698bd51772294c548818707e100a600c8029120e273c4a189e102ae04bc19e40f18cee4e32076c1d1276102c61518257071102462b18af0804b103404880b1081a00940488e6c804b10340128091832649dc6fd4025804a024411a840d1a990096048840d004a3664058d27701e10096076809102ce10340dc836b06b20db42428025016236943858da281634ed445588750161009611a90010e0e4ed445388b302e237f403e802482e340042e985b3098608d422484b30ff627ec7a9909b0ace08342bf827d078e47b2078c167046a1034224835f06d60d642e78e7b0426083410884b307561fec13e888120cd03b60488167081a366a048c40d046a03b4929883710ea12140dc80b1081a08d40b38fad081a08d407880ed24a620cc41f81b902e2435404881970ba639ec03e8e22832f08d42068fb6812306e4206823501e203b49298833107e05c486a80911f56388c2e7807d1cf502469298831114a08d420684c301223ed20b8c40d046a3eba078c167046a103422481b906be0dac1ac848501ba07ac109820d042212cc1d5827d01523acc44080ed24a620dc43a821d1f4e1214929883710ea087441888a523f2016c1ac836d01e23bf448f8eff1df644ec9da88971e0503c62429253106e21d410e8831258a215c8fc8fab1f5a3cc43ec914f08c6065a076c0ed01e23eba0b3c0830b9639ec109840d032505965a78505169104160b38471000611ac6e88f71020a4b840158019052649dc06980830102097484d88f70496261c9e59205128504161218f7102ce11cc238881b07ea11ac0b28171050e1c7412e81a50d9a174c3548dfd020a06cc1ff8dcd27be097a0d9d09b236a0b1a0d2c25d0b8e03842fa8519076905c60b28f7102ce11cc238846b02e2017412e417187ea) (q (ReplayFast.packedGroup 6 0xd6c2f590a3005e006c53c8cf9160e0d2c6c38488853b03b412c8245053a253c1ca8e0f21464064145827b1ce237dc09f882a853b03b4122857f04b21ddc70786df21463a541ab8443217909fe221843284b309147078a3104c227541cf8b19024a259a122c2450eee2c947078dc52032098414286df09b629e412c8a3113aa083458c8f2d162d09661228b251c1e0a1480c827b051609843bb8dc5129e096458b9205046e2be422182e884b31b7c1308b250f921ddc2bf87eb0c9a09641ab8721128d096659287c1129e110c1cf812502021a4424d8cef0e4a031c58c4245848a463c5924245848a09fc12c8a310afe0af42078a790d6239fa13fc20904b3428c5838a791f321d6c3ae83871641091658b918f164a09145188179163233fc7a18ec0848b428c53c8e0f0dbe33e41308b07069618d47cc4179825e0d920a6c6ab125d03b617e814d01da2e1c0318819159a09141fc8b1f06ee0e6c0bc83b8848b05346a9417986da12c2076c0ed059a2c7a076d32b02f206e422e87d501da2a2c4d489ad048905e60a68bbd149a339c16e414d82f22e1c1668b1f08ba1f5417e814d17aa204434686591fe905360bc8b87059a2c7c22e87d505fa4454244848b0c9a05320bcc063159a05e45b082fd1dd60b8c19d8b1f249609841de824b17a903b64d782fd02f22d8413f8b8706ce05bc462804d04b21ebc3dc8e05018238ac2b9876d053a38ec07e80ed1d79096612c8daa84ff0b340bc8b6104fe2f5417e848506de2c7c80a83b504c20ea41c2924b15990ea61b781d1202a205c220825b021e36aa1b7c2e10f5e4fd412d427f859a09fc58f410f8eda043a13fc27f05f90cee1fc836e82f30b7417e83a91bba0cec5c383b702f20ea420a82fd08223ef219dc17907524cac34c88e282f329340bc8851170d05e61d482fd0676191c207817887532f543e484150c2a230219dce2105fb0bf45c3833b163e0ea41fc8bd487530cec2a48b1e86df15245ea433b86de0cec34c82fd0ad62e1a1b7cbbd06761a641db8a8f17aa0bf45c38063159a0ddc50088e314990cee17e8b8700c62b341bb833b149a0dbc5008bbc86df21245b082fd170e10f41db8a8f17aa26bc208874686770bf45c383b7151e2f548bc8453081e064a17ec2cd163e117411489ad0912122c1a6800311f60b6456642dd80062b3216cc3771a624cac925916d0b7a07cc9a342cd8a9237445ea42b39d7e139c36982b2857b0d7c299828526fd0a3e1f48d3084ff371c22d425b8882101a122d2191016195c245420d9b4211fc6cf420184d63caa0ebc27f03f9073e34986e2839711645d741b7884a3a12059c0b314c506d632d886c836331440c7ccd10a76331a0c2c2bd14f9052619d814883071a3c751417188d614120b6ca771532160c497416989f22f3a091c00315a5047e92a8700823b1a346a7406f82e22ad2014c817005217bc3cc836300de03fc014868f0f820fac36f88170bde201497080030dfe3e243c881d709e617fc3eb8451040a080408e406f8dbe00a43e0868f102e20142f792e10ad201bc00183630dfe3e243c8836d06de13cc1b885ff1bfa067c10687d708a204763a6818e80df2fbc014c2cf0052205c97087930f3217d414c806f048a0b3408e8e0f0f82205c402816d1365047640b80290f264b843cc85f50532091416686df0d1a25ac921406f8052205c3c992e10f3217d414c81eb0dbe1bfc7078261136a24646c0853100de200c34886850d1a1aec35e86ad0b3a4884280811d056e047c4b08413030a060c20081b1036a10d41ba838b0246385c3ee8a4902d2156c2a290ba824706dc0918d011a6a15141cc8d06824729244b7845d024628fa0dbc4ab1df228b49258a3e836b1b7c707896b236506c6147859707b106161d4885e823f1b7c37f916709960a9c3e08d1f036a030412d83fb0fc6000c42f901a823b00a40378685102e1e6435e86bb0d2223c440b80290f3217d403786df0dfe1a1415386ad0d7a1e4c97082991c1e047c8778477050a047208fc81700521b7c37f806f0d0a1e642fa86910b3a1aec6c087f70d1a140435686bd25c2383c13089190a621f043f19143030a1004001811f0362019495b8e9b1206053c84a41b1959224549258a490247194c51a411f89563ec45239115145d01be01488170f264b843cc86df1c1e24643e0880502da1d5c4d98cf110d2109c214806f0f7a047c2d4812282d3150c6d841238bea0a643f181db21dd047e3e086df102e20140b687571c1e26cc2138029123233c403787bd0f264b843cc85f5053206dc86786ff0d6e1abc1b882110fc61b6c42f83fb030901be6ea84ca805305b497089910ed6376c9e889910dbe383c3ab82fd023e0ad48dc878d0006073c3b586df0dfe44b473680c925c2205c091802900de1afc0e541239ff2040470786df0dfe01543da8cf125c21f043e982d925fe0b4431186271ce23814214812302d206c216cc64d0dbe1bfc970885f0c962ecc5e8903d122a1fac52942cd88de4c8a162ca8108b22a0a0adc81702b50af63a18b4a82b715d40ad41b78f8a4c920adc2bd0d12056c0db8c8f058a17bc09642c5836e1a2440280fb0be64d220dbc1b7057b17bc1d341b78bde1eb4839815b0d1249a4096415b8d12110416282cd1d62205c9a7815b1e960d8c15e8317061e026c16c881d036e) (ReplayFast.packedGroup 6 0x248d44285801246b213fc00926f109e6004934684af002446e41fd8012209a0f3c009109d076600488ca839f0024411417b801246620b5c009237904462b48dfd242903d60c88111192d023654d8c1d02d6306400486df069612240f081f113de04040bd8031039e1e1c7cc908b01ea17643ad832d17ce48f49b989910c6620fc164855d1826441417b8261011a258c4478bfc839f040436f873b1c1e0194130931b24962cfa0bdc34b0dbe4064707826104f63ab422582f482d7307454d81e1042e0d2c100826b14c648141cf82fb16ea0494042838e82bb404c0324153a4962d0a05dd3730592383c13082f4817309ec36d40b785de0bcc7f040999112424203cc37504fd01de500840b13a901d650087a519c9005e09281e680172b5c516808914ed002600b854900ea002c0048e0f04c201e403b8d310eb619bc92582de801301e4004801700ea002c3e787e90e72054c39f8077051e246a03cc0751f0a0022005c00900ee01d4005895f07ca3e14486400b8012496400b400980ee005c00489690016257c11f844305a2254c6f1894c8017002401489688013005c03a8009017602dc3e791150fd2193422e8d3126561d6c34c800b0e1a01e41df9019132218e40ae8861118e397c10b86a30cc244ac296400b802e44540058009017602dc05c8767119a472c8fe92b3077e18e40ae4079802e1f3c3f4812b0e1a3df404c407782d601dc03c841f00e905ae00b8075128a463c6988485039e05ec90c877b005205aa0e7c01700ea25148c78d310eb61214095873f02a605ac1f38ba681d71eec1ba839b024a20a40758e04836f07f4130839f073204941ba81cf03ae0d4a0bdc00304f101d612b807502f60f54192801680eb01d400b825702f60f34504417b80ea05ec00b918f000624ec00b81411c1e364c4b4417b82f6095c00b895b1ee6428c70781d9028240649c0912b225e43e40a9939b07810266001893080eb005c0db86150eee1fa43a28a8f04ae005c0db86150a0a1fa43a2800300ea04d404c407580ea24c20dbc7c9002d05ee00b825707aa14140db8285087a0afc0bd8a08857f005c12b83d50a0a06dc1de89e7057e2a3a1dec257050a10f40bdc7c102f50a161ea800300ee01e41de892712520dfc21040759c1e0984142807512110ef600183d5002e095c282827900ee01e464b8135128906de00b854904ae06dc1de41d9a31e005a0dbcf7312b6428c70790190dbe4e049cd81d921f2054c0db83c0877b005c12b83258a0a03b44af87cf064a1cf49c08152864b1fa400b4257802e152412b8949064a04d44c64325802e25243e783251e722652192c029131a000c49583d51292370c48983d5000624ac40b832511d61a4403b8079224e0dbc1de43d58a92005a1decc9712e10be60a084a680eb01d403c82f8864b005c0dc80290876263216fc0031211005e9ca83d5002e241403b8075038e049470989df1c9a0ef200bd39505be248c00b899b00ea01e472e8a1d005228447e083bc85bf0b7c00b825f272a0f5216fd395130a4e54001881f128109e64bc881f1261095e001892a82d726544c0807700f2107a03dc16b018101ce04b809d0146097c0d081a305c205bc20e82df02d6180a00bc665077a005c21e8278802f005c40d807700f620140bd868d13fa223c4ef40178f8620044ef8017120a206c03b807b00ea3934447894113fa1f14257401780e601dc03c801707b2000c4a0907f0f560c94469825687b3248c1048a11000604144a08dc312d9005e00b834500ea01e41af82f712450f564fe807700f619ac30089f2836f054c03a8079036e0f5471f8e410e9a1c2c72341b782a60f0403a80791c9e1d340db43d580ea1c343878e790e9a227a1e0c07b00ea41b472143bd80062502192cc97130909e640f8984834b1edc30586070c120b7c1928279006902fe1c281a480a7014c97980bf0aea3d7a1dcc09915a50b7e01986ed05bd0ea604083a885bf0b7c1d443b5810614421d4c75310fe1d5a1c3d05520fa121c7d543838c0e4a021b8caaf025e28e21b2cc190df2308a1adc2410be24ea21acc4db024a23ba1abc003054d0d569e78a6a8377482c0dd916286770d8c5f742fd99de0402174c489240a0d141309387061d0b6622e921909160d3416c42e38f9e3e3a0ebd2e103ad0b7622783d484f3113c13c42cf8d1e166a166c44309dd045608a8358857f1d1438942bd8d2a1cd20e7c5e7039d0a9e1ef8af6800b1dc4002429d8ba61972112d0a3156d07763e182be82d71b940b541cd8b8e12a20d9c711078106b6164910482c711642e24099848a0264076411f971a0d2c54840999ba2047c01482bd02c600a497081b30d1e06b436f81010c8a19d45e780990399058e0d682292032077454881630201077697086df050a075c11241ad8eb63d140ee416388d62e341a587d30dbe202c229874f10120b2434e8e0f1db620d47628bcf035a3ab208fc2a7053a3b6c1fe87df0f821b7c97090a31c1e406408f862102c60d5c26485b6857b050425142a79c420a767078261240a15245b3425990a22e32122c0ed048a08a412c829d06aa2be214eca311c1e1b7c80c8261050a136c53c820d162e056c7838b1d1a2a2c6212cc19f10223b6c3e082cf1c1e428c1b8901904c21ed41c182a7224a36d2122c0ed129e091412c829d162e))))) (q (q (q (ReplayFast.packedGroup 6 0x334c66a8381198d004600880ed0f821f0c02e84ff0afe05a48f985990446318a0b4c7c10f8613fc2bf801101da15642a38ccb0b32088c62d405d823e063a008c0ed0f821eac3d487c30f8a0bac00883d71d4e0ad479e852f03390046175801100ba06a48848ea5003e029461891d902d2103462040a58352442400f8ea521ae040c07681b1041a075c35786c103e6154c6318cdb014a31fa0f9c0ed041a075c36086af0206316463c8cc5014b02948ec81f303724efc0b4420d8ab618620ebccc30aa633620d8c03f007a32020d4c0ed015243e40cec1b1023f075c06fc5390a8e3112054cc6318b6151c618405d81be004402e82eb01da02a462580fb9996151c66a40df8022017417580ed1c4a02a607d87ff111239442cf80a9176e007c43187f91d55017607687ff0f821f0c62f805d18b213fc2aa8c5b0a8230c202ec0ed0a96318a008c19d010a0bac07687ff0f821f0c02e80df002206a42aa84ff03fa047c62241fd8aa6152c62541a981da386c665401181da06a400881d7997a154c62340df80ba021406f8cd103530cbc0a887ff0aaa22248ad8ea527a24ec206fc05d010a03b43ff87c10f863354668855509fe331c2a68c5080bb03b4285805d0a8e14ec8f98011198d017662880ed0a7e312c07685390a163114008c103065e05443e087ab0f5220043fc87c309fe105c2c7925b0ea2037c02e878d0022387c11984b30572127a0cec08501da1ffc3e087c3033a13fc2aa81d7044a151c0fe419d83521eac106819d03ad089664582f119350836076853b03fb30f41788c3883af320c1788c94835332041788c9282a302043d583e481bf037406680df0f5601740a841978b1e13fa0b4c9cb20421eac3d4810300ba45cc1b941519d7a1d42091ccd518a203b48f98ee30a9a331a08fc559198104360cb8caa82030b6c936831281f314b482c80f881db4e54020409d88b20ba204bc7d10daa022c698929708ba3d3c995848b243204343b287630c7a095a03cc097013a157c1c5815512fa234c0d184188083010403c80ed0a922a3a076c07901da01040808505118208fc1e1841b0f860dbc17e9045150d04062a4804080f301042a48029020208a403c8003023e383c13084852496341c87d411f8dde0912080c07900821bbc00182450f9e1fac80c8101026a13dc56441018dde091470782612032136c36f8101026a2b1c1068a2482031bbc1228209026a2af203cc6ef0006091436f896b026a29ca020c123008204045c68229138205445298079089e002459284750351002647d800880f30104080822902d203b4548811f04d601e20b4c15114a604045c68169089e075c0d4cb6703520ba20b4ca9102020104114811f1bae01e6020822902a2294c0808b8d240a43ec17a8b6708a60b2403c839882a30544080825882a32d9c0eb80ed02d22a440a88b25071604045c689c100ee09dc2228bc304c20a0c3468df7200d075e0a8839503ad05a60808b8d008208a41008151072a0ee20a8c041020208a45c68151023e48620a8c2e10faa04045c68041045223ec69680650eb6404a080cf711522018c569810116ce054411d410180c62b4c0b480ed0202018c12f416980c62b4c02082291ee22a446bf8dc3061a37b4592415180c62b4c0828101826a2c92020c00315a600a40768041152209ac0808a531c520e7c5e1812507321e8c19e410182a205a43488101088607f45e187c31ec107f63488101088600a4076800315a60104548826b02a22f3c8a3839f031a066e0928f6a808300a4076800315a604040a88bcf08820b445e185fd033607441b182251772061c972892f024a01047ed88de833705445e7810108820b445e185fd0052000c5698a5303361a646728d8d0c9a19040c3419b8336040414f855f00ca114c3fa419b8246066c59287d502a22f3c1bb81fd24122f0a0cdc19b005203b408086d5053e01920fec10103361104168419b964a00a40768a910006370c5694101833607f454881510202294c143832a82032d9c5e7873102010cae0d48b8d16ce000c56981fd1522019c4288a5283fb000c5698b6703fa08ee94280ec83fb066c1db800303af1bbc1dc419b805223020a8c12303ae2a4433089c1072a08ec0dc868b065603b41358337082a056c22181a7099e0f541ec819b0c0e054472a419b81da26ec5e1818709fe1bec6c58f410db21b5c0858131033646dc0fe433783ae2a4419580ed04d63c52195c19f04770cac592813504750cae11d86ef072a097e1db83b88477294c0eb8a9101da38a47a68bc283af048c11d81d714a62d9c1bc8a01178621441958b8c8477113c0eb8b6706f248141308363061e08ec1648d43171a206401241d788820cec17081d7171a20641b3878b1b09075e19d81d701da121412f8a5300ee2f0c3ed86070d0e0cda143c81906ce0a1a1e1c0ed0786433c11f43e781ee05ea1f2c0830ead0f661e2829287ab0e4450a43c1a2220f7a1dfc64f1d710ef65bd826b15750eae2828ffa804b0094258438f90b20e7a102c20520a509161228aaa84f334c499585bd08ba0ddc244848b249645b407981f304f10d4e9ca8b9b0a920c92196c44308090c961928b9917024e545cd874525562c22192d395173600a45cb8d0517010b7e9258aea85b3098417c4133834604ca004c00905b10afe00483aa851f) (q (ReplayFast.packedGroup 6 0xe466081fd19a900e6013803301f61f043e1803100222f34958403381ca015c018c033004e00443e087bf0f8a00e46518cd5012200c401d8069007a09ac1768c2d19320d2c03883f5175500f60088027006600e466a803b056e200402e808f061d00ee0138cb3007300cc01c8043007a023c3e087bf0f8a0294048803100ca02a41fd924b007502a601887c50f821efc04880110f5609ac616877f0ef2134c65440a58022329c64582ed193500f60218033007a023e1fd8070807b00e40088027007a31f40198801061e01746538c8b1936048c8728cdc80bb1f043df80311145010e01c8011058d00e601e8033004e004415b8043193a0adc65a803101ca09443bf80a505d6017404783051956315c18f8038814b1efc3e08c2d0ffe1f0c3e29397108e32b42d3828c811f1efc3e08c2d101e1f1404882610ffe20049028b7f085e0b8455483d91c520d5202ec2a90f563f12021c0330f5601c49cd8752807b00f415b8c40807b00cc62880310f7e1f040088c3f004e312c3bf8c2d14361f1404880f710020b1c61c8043208609ac18b830f1f3601c462483cb07a216ac6218c35063e07ec0bd403380ba00cc01380a5011e1c8c66a8cdd007a322c15b8cb4807b1df419087c10f8600f42a68cc709fe39442bf882f18c500f601e936f107622fc2d8408f804e00cc04740a580663142047d1f301d901760198011194d00ce0088033187e009c651855901d900ce013805d00661dec3bf8cd70e46009c0528cca80670174013803280d3321415b8cb280671f043e180ed03fa151c2ac8ccb19824ac439184ff1ca2015466b857f18be00cc642405d804e1f043e18c4b0efe03b40fe853f188a311c27f8e5125621c8c2bf8c3100aa314c61c8033864220ba018c7ab0282059c464402780ba00cc01380110f821eac3df80ed001e0b04018857f015a023c2c785990ea21c8c054806923c902b62a785531899023e622855b198500c6019802700221efc3e082c1001e03b402e87ab0f8613fc1f78723006101760198027002203b4160805d023e1f043df800f0e4605a2034c0110a8e088c65082f3190501763e087c309fe16642bf80330d82009c00887bf058e0b0400782ab01da01b40be90d7015238240f5805d011e30dc2a38c7a80bb319c2a38c32808730e437a8c448067009c0198c511916336402f80ee806700cc0348c510d82009c0088ca7191631fc1638cdd02ee0c842de816b18dd00ce0218c51004e00441e585c701da00443e087c3194e322c160803300ba13fc2cc857f067e318a019c723110a00cc96e40698d5e336a021cc51015a010c0138011058e05fc0088ca7197600f432687ff10021fe43df87c30f8a12d463f81f1090e05f403482cb03721fb476f40ad804e322a021c0ad004e03b406f8cd901da00443e087c301de30fc6218c47063e018429b8c4509fe163c2cc857f189230c42d9804301d20bcc8e181f103fe30dc35b8c4e81df03b400887c10f8615442a28cbd194213fc2cc857f067e316a06fcc391906151464340ad98a2336402fc5c301da4c54106405780220b02013c057004e0adc3d487ab00aa4fc439680ad0f561bcc3a8403b8f821efc1ff402781da067402b80ed0076009c628820d03ae170c3d587a9056e017c394853080bf00fc0bb8c6f008f00446538c91063a03bc02d83fb02fe1034324929b18fe32ec41881ef10ee076466d85b51112334a013c03b00ae03b400887c10f7e154c007854f00be0adc3838c4d187605dc61a92ef02fe30cc61b810903de011c3e087c51e76222425d83d71892009c1c48c3d060a30c201dc057188a331c02f840d0075017e3e087ab0f521efc00782b70e5100ee076820d19860adc0bb8c6b0022327c646831d01da0834661805b01de0fec977817f0c92319463c8cb7007621dc4188cc51112017c65f40ad8f821f0c264858f0a0d015e02b8c41195a015465a93f1195e02962a380ec80af310465a855301d9012602e80ec80231ffc3e087c501da05440088057066a037c052810d0ba23cec98a8c4503fa456c3c693b10aaa0124161830907ad012600880ed01be043402b85d1262a31142a78c4d0ffe07f43c6833502a2456c9d885550206029461d8f3b097646fc38382bb02fa10340bb8c39186602b461a8049060204240138c3c821b029400887ab0f521cb462380570f821efc06f800f0f1a0044076853f1895029600880a481bf004462840a58572310202bc0110f561d4462880111112311c07687c10f8614fc06f8197189500c6444875080231ffc3d587a90022015c3b0818f0a1a00443ff80570aaa394444480a5214e1f141af81510b3e170c77987af060235b488480310f86007c0ab87c10f7e300c23d810c831f03b40c78553002222243ff80570aaa39442cf910900621eb405290a702a2170c77987af060235b40d7830903621f0c00f87c502ae12ec3b0870710021fe43918c91059631dc6a08c9a831f004444487ff00ae1554728859f221200c43d680a5214e05442e18ef30f5e0c046b681af061206c43e1801f0f8a055c25d87610e0e063c6498c6518e21c8c08580271919029600888890ffe015c2aa8e510b3e442404287c10f8a0f5c052418f802205a644487ab0ea1015e3e087c309fe004444480ed031e015c0b4855903fa33020c7c01111121fe49e883b082d3) (ReplayFast.packedGroup 6 0x15c5bc40558022001c61390cf0059004e221838b02aa10cc765936a800f001c6119019000e308c27b8c0109b603b41df8c12800f01b44ff802d000e017431d88b704c217543c0809705b60f84092813d09f62baa003c00716f2016c0038b79005a038c001807515d5001e0168055000e004c0518a9f09b64d04023c00315d5004e0038059008e00b4221869713fe4b7c04f8e9d00260b9407081a1045d004e1818a9f012e1e0c1a28012813f15cc023877713fe00b4065809f05ce1bb41c88ed51f89027e221911b1dba45d202cc5d522561e040b0875b0e320192003c02d08861a5c31d8a9f015a0b9c172809f0eb61d740e98065000a1c6400385d50b2244345d2800315d602d475e8f7500b2049428140b5888608ac6944007808e27fc016824f1d6a001c0aa8b450006370c575409f808e27fc01687811f3217545d2824f1d6a3acc04f85730ade387c19640ad808e27fc01683dd012e1e047cc85d5174a093c75a8eb3013e15bc5af40978eb61d740ae4055805a110c34b8097003a006c2958bbf013e0f1402a85d5016a06842d287811d7a1d6c3ae82e502b9025e01684430dde27fc04b8a9f0f360f741968e0508a610e45eb81a300ca365c3ad880b1f321f545d28ded1689025e4ff802d01460b8446283dd068a38143c1897d0eb6143a03ac01722c5011e00891250059010e3a082b2805b011c9ca802d00ea025c5a28c270012010a04bc047272a299403a809717d602b46008d8d13aa363c26d82610e0a308a056d395008e010c5328075005a025c4288b79184e2fac0568c23036e2a7c1a582911c1d033e2ed80ec815b4e54023804314ca01d4016885116f2309c4ff8201153e0e2c222827709ae0a0c0114097805a011c9ca8c2713fe299403a8043012e196c1e484f10c6e00bc1c682a51846080454f834f110d025e0768047272a304c5328075180246243278ce480eb000c023939515d500b602380030b522bac03a80470b5200b40328029184627fc40b80ed11fe33ec5f54075808e16a40148c230cb6300405680ec805b011c2d48a65005a193432d8075180100b602385a9012e304c15683fb13fe29940168c01025e24fc05ec64f01d900b63f088170d1a1ba41588729053a00b45058d330d95025e02385a900862d1404b870704f1025e0218029008e308c5a2809700c902b667a8c12815302a427840438086011c9ca8ba480e313a407640478a9202b40218071008e023e09a8b0c808f01c4056808f008e02f451b8179166502f600480ac808f01c40148047015b000c0218ac108762b940148ae90a922ab422e8d2321f62b9c9ad8a74811f10ec00187c9011e2b940148ae900921fa2047c08f0c6e092c13082f90c6e092c130802902a6012425340a980220b547e581db0075029604b8278811f1524038c043001e08fc5a0406d8e8203b2034c0110305016e54f805780064a145754043820a000c332805b15d62d140218c231dea089c02b405d80062bac6bf8a9e80af016c332800300ae2baa021c66500b6010c5f5800315d62d145328637180204bc1bb8dd70739010e332805b14ca010c02e8a9f07e6300402fcd9d01d90176206852880b700f402140498e8a03b2021c6650092010c613823f1841015e5328b4519ce3002021c049008608fc8c79381007300e460f40438092010c3328c2302ea19947804049808600a4023c1351685010e001866515d22bac11f802915c900c63e986391019003e1db823f0062092c130800f0006492c5614031800600c201fc6ed005e0b9c1c883d5017a35aa018c00f076e08fc0188ba9007b3cdc076403b8dda00bc00e88cf09b21142018c68f076e003c11f8b9d15863aa4192898f0bde205c94b812512ea196c1ad93a91c261edc32088d505321d442e592d8801f1f3c3f483b7006248641a2803b0ede1da49258261001e03b201dc3b7047e00ec001803124320d145768817123100c690c911508ba00c41db823f000611743f282a706ee041c60b403ba55600e639e80ec801f092c707823f0fca1cf40078d75168d009e39d874500c9004601c801101da010c2a285510aae009c01e85ef199500e60088043004e017c01c40118076313401f802700221abc9f9403b8076009c2f7803f0d5e015a01ec0ed0f821f0c27f86b5007e1abc01e403f804e1f043e1803b008603b401f8049008e1ad202bc7c10f8613fc02b80ec809300fc07680430092015e10681d68093435c01d403f8f861f0401f803b004e011e2f784fe807f00ec02b817f00ba03b402180270092154c63f87c30f821efc07685ef019e154c29d803f00221fe43c98cd102ee31bc14d81b904960adc02340498092016c2de85b5199232fc3b4893680b705fc63c80490bda17d40088c9f00b61ddc0348cc9198e01b415f8cb7068203841058c71111232fc331819902fa3192034c0110ff2278a02ec04319b6004465280ed0f821f0c2a38553199e331472884c709fe3184753857f067e322202bc0430076009c3e087c30bde13fc0768cad0aa632d2021c03b0086009c2f6853111124f42021c0270f821f0c2f780ed09fe047c628403d997a33042a08c448077009c01cc01127e500ce1b88b3480631dec23e402781da00c400882c10f821f0c0198039188a009c6258ea7098e311c29f8c508073009c0198c4b0a963142019c0270066))) (q (ReplayFast.packedGroup 6 0x2a4616800921f62d2c229815b9b9e40e499a8064825b048c0b5812c827b005460c90390fa6203400a8c190246110c003845308ba1a4408b8b4b185a3b5c0ca8064825b30643e9801520722032091c015000e12140b08b7a80ef061c6c64063802a2eac21e8a1300ee018c578812d0e8e0fdc74040779832301c0018af1025a014e50180ec802b048c0bc821700062bc40968015180e24fc05e8c18802b014c55280770cb6276426d801514d6056c40b8bf10a4a4ea203bc00315e204b45099297169604f460c405380062bc40968485002a29ac2208077180e384c029839f04c204e20bcc15d02460054535812d02cf4a5c0b38b4a827b181c076838b0d0a196c1fd8d571b1204f403284d1063236ea0b3c48b08a6070c0e4818d1e3e4c14552412d802a059a091cb7b002a29ac001885115e1005660c802517561f4c0918b7b002a114c22e894b1695005622181a71426203434c882d1e1e1eec21a8339114237fc00a41238fa600945d58459101a1a8434f8025175611643e981b9141a122c244880b01e60c8414740258892206c096802480a72eac5098123000e181c9ec8ce10cb6014c4ec4025890a05a40128171903608f43b94169820a2eaa06bc0d724090396072832c82cb458c5bd4123890a19840b28b7b0882048c61682e1012e05a40b5c45308ba157c5a5416990161f4c60c40a98cb602a20b3ca6b024a04bc7098c0682cb10541b24161975611646ae8c1882bb000c578415783e20852056d395173e055c0018abf015a29140768b9f06a625bc6bc41578a92027a056c0ed173e1524056896f1df1005e902916304c2005a0a9cb9f00062afc8c78141026a2c2a008c011224d0546008872a8297004421f41498022268a0a1c01107a504f6008902e826f004480a412d80221fba095c01103a1048e00882d4823f00441e7411780223d82086c01108d104260088ee8820f004475b4103802238b2080c011219d03ee008871e81df004482740e98022045a072c01124b9038e008913281bf004440240b980221ef205ac7f12715027e007809f016a4b8405c40b5813e0a2c00740ad813e003c34a92e1028e4a740568ae10f9502b6007809f09fa02b49708695028e4a7470e864d00b6098400180ed016a1d141e040b5a5c21a540a3929d1e323872056cedb001d027e707800e80bb1a24003405b8052003a01cc0110935003e0078d0501d900ce91882ed1a85008e348865b0c4a1d2c11b82bd203e49cc0f487b70d8a013c87c81e30eae008c29682e70529003e076805b0066003c01c82a10f9e03b469291150ca6305a02dce83167500e601980ed000600e40078a39155e3e0459a403980720d4c32a8ffa8073016c2218ffb0022195459a86911ec200e202dc01100b62c3c7fd864d0caa2a5c5b88691075e43ec7b08c0480b700447fd8655166a074401cc7cf1a4a3012019cef9007200cc3038f3300ba016c32683c913b2014c7c840338a0a2fe40194075881a1482019d11500c6141402e8b3500663b1a01cc05b0486017428280391ee203b45fc868f000e141403a85ef0ad21a6481f812d0aba1194816403980b600e428280ed1036090c5ad93a90ad64a04047812500ea4a5c3298b3a811f15ac108865b257d017602e8ef880b703b402d8a9300ba01d63f28f51222a1d140b2402595261124206881b0442064c3488499004a0ccc63982751fd621f40a181370499017632685de80b700e428280ed049609841d5865324962cea01cc0630072141455787cf01da2bbc02d918a8073141403180ed0072016e3298ade8073018c28280ed2702461c57640318806234c71581010ee9001e9ca8006805b1cec076402788b2019a003c027000e00b402e819f231e00e402e803100b600b4013819f00ea2d045bb837f174211741238e1480eb004401690cf004d01760088027000e00b40e890cf00ba04ac5d38a9c80bb00440168027000e106c02e81d1219e2e9c0958ae680bb4a14008805b004e00b420d90cf15fa370c55c405b8a92001a013c0070a92001c02d8027184204ac02d803116862e8c001827915d1016e02d80070282009c39f8b4100062b9401880091741009e0018031000e009c5608e0f05b2023a013c00700ba009c2a48b4280bb000c02e813515d1017622e90a3000604d487d8a748063027c02e8031020a2d02018c05d00ea027c5bb800315ca001c3e4846705c61fac0188c0e813f0f34003407580ea0174003802d02e2307c02d87391526308203ac007231e001c02e8ded0a0a4e040248c2080bb08240164027804e016e8c78006804f0124003c05d01da016c0138c23184e1d0400382b317d5016e0038beb004e308c2738261005a016c2278363062e02142c685d50405017602e8b4500060b7a02ec00315d648145bc805b13fe00b423a800315d648145bc805b005a27fc2df405b80062bac0038beb004e308c54f805984d6015e1cc87a3008e1bea02ac26b1399011e27380ec804f428c0238c27000e2fac0678a9f008e309c0168209174a009c003834b0f0a025c80c8cf10291009e0238c27000e2fac07685db00aa019401385b880ab000c575800713fe4d8413d8261051640640a5924b1689011e0cf802c800f00b40038c27008e067c61140478022001c613802d0d2e3b8402a8b79174a11640168057153e0a8c023405780aa) (q (ReplayFast.packedGroup 6 0x11c0e0858d0baa33f429681bd9a2e07fa0c8c191054e15a410b8491091d0646021816906960b2c0c6868f02ce01740c881d105fe025c16482f7037a078217fcd311e46070c2ea838b21f607842298217074210d2165c04302d20bfc15382cb03c2085c1828f991e461754296864d0cb60b8c10a916903810c16153875b0eba0194168871885970bfc153804302d20d2c165923103a10b2e17f82a70602085c12282cb03820a7c08e87fd007d0b2e16591468603010c0f0816885ff059c2b485ef042e071404291490aba0b44336821480bb017416882d681db144c07642fd8a6a03b217cc53f01d90bce2ee80ec85e3176407642ef8a7603b2176c54101d90b9626f80ec85c7152c07642df8a7203b216cc51701d9001e33e800685af19fc00342d58d02001a168c575000d0b162bc8006835706ac00342c18af6001a159c671000d0a963528006834f069c003427f8c1a001a138c60f000d09563458006840b1a1c00341ff8d0a001a0a4c44d0765039e073827081bb03740a440b184aa02c203cc07d00f107764fd841c807b34ec01e41c7893a081208dc443038d010608d80408293034c38440b1854a02c209ec44105ad02562208094809f503c26c404380860a9c027875b027a01a45c5413d842a074402182a702ea074c22c8d5d000e010c1538149009e1d6c3d3404f85a2010c15381750582074a021d0a3058a003c122804303fe1b940768741056607f4344827f06ba15d4370878103a21754960916f074e04f40e1804f03b907fe851800f05d608fc032830d0fa21b543ae85b90e2e4cd48c881ff0f05010e85182c5001e010c13f85752192175403687808087428c00781fd008603b2168c7d304290b1e9c58064858b0b1c00382c50eba019438c855d1ac20852165c69d04290b06160880a858f1d6c162427f8eb61d7444d806483ff0ca40ff82c104fd0b1600382c38cea0852024c6dd0fc20122160c45308b234c40e8855f03850ae62c682f705f61bd416482b7a6e6003a0d6c26b1f321d6c0d69012853f196c27840b7853e02dc72582ed1ca502de05b863e85631c64032409d813a05e2155c37906ee064a14fcfe11c720bbc7f4429da52e05fa14dce1500c90a460fe826b150904e66ca8138828b110401f80830142164c01a814502260e920e3c3930a2904de229838b087212240c6817b049a071a087d0a3001d01a61b182910202110440b8137021e01a46c2830b0f310a461b1881700d20b841d642799afe003a0d9c26b073e0d644e6408ba40a47c4244401588ba1f54045827906ee06cc405400f801e005204bc00f012d0a3600783bc8017003c005408d801e0232143c00f0e2901be007806e8397003c0e54185801e0612059c00f016505b6007816c84ef003c1624275801e160a0a7c00f029d07e600781f880cb003c0324273801e178212fc00f208509660078ccc84af003c8064187801e061a128c00f1325093e00782fe849b003c76f424b801e42fa124c00f2795091e007916a848b003c4a1423f801e24f211dc00f120108ce00789f4845f003c4f0422b801e287a114c00f1339089e0078bfc844b003c60e4221801e2dd210ac00f15c508460078b58841b003c5d74209801e2f8a101c00f165d07f60078ad683f7003c5f341f3801e2e4a0f7c00f17ed07ae0078a5883b3003c53841d7801e28820e9c00f158907460078aba8387003c55a41c1801e2b720dbc00f162906c60078b38835f003c54c41a9801e2aa20d2c00f1505067600789248333003c5b54197801e2a020cac00f16fd064e0078b04831f003c5b94183801e261a0bfc00f14f905f60078b4e82f7003c5234179801e29020b5c00f153505a60078a7682cf003c5164165801e298a0b0c00f147d05760078a5e82b7003c60641418faa202c2298074826b1cdc07640b9885e352a04fc607000d01261c580b8801f152404f800e807b16fc23a400fa31e003c0ad8029007a050402481351679056e007802902b603b43e485491a4a2cda0adc1350079016e1739310807b000c02d803d07bd016e2a4805a823f0f8c00341038d1e047a060c0b911a603048f3844101820b8408140db8dca503c06580db05b6138a0a3c6070c121edc1d481a481df03bc0a541458d264d64476413d8b4610242cf412d87ba0d3a091c67b000d03ae139800681530d1c22b4077864205ea031c4431ad20e2c34883db002617a42b781428047051c3778022801f463c0a0800e804b13940764015802a018c5bd81691696212400a80771756009481c407794d6057403b8c07025e018c0b2407794d6018c5bd8077000e1cc460c407794d601dc5528015175607542ea865b00c6276447384db0b1e40945f84077802a3dc45d54063983201dc300806280ef01dc031c063000d01de60c869d002a2eac3e9843d0cce2024406855d0eb6114c8bd818d0b5e10d200ac15d0246085c00a80070152301c2fe813d14d603ac67280770c9a3f2a091c13d14d602a4603812f02ce048a054c68d0cb603ac40b80a9169611744df40a9802a40e40968015024603ac09e8a6b154a0fec1c5865b01521a3440b814517e20224730815b08a611dc245879f064e085c0e0415b87f6373c0328c1901da211412440eb802a04b45528123185a002487d8b4b08a60e2c0ad40a9890a04f400a812d154a048c1ca8a1301d6) (ReplayFast.packedGroup 6 0x74a006c0030026033400640138006003c010844302021a4406f820b016202fc0748185054e0d2c04880052432070c1c587e1002643ec031911b08a60392078c75d00c902fe011800e816300e400781d30046003c105826b0072040410680b901d217f425e89cd0de20c3426d80bf0fc2018a006c101007200f4058820b001e03c4135825f03a60d2c87d921908a607840e18091042e36dc156800d02ee0fb2078c0390886040410580f1054e074c1a5879481e300e4080820b1aca0e6409287a300ae07bc0f9813301d23f1ca1987b700da1fc43a840cd8f7202c406684310ead033601e803908861a4408b80b9001e03343dd8375070a03c407485fd0292066c74c40f18d2208f410540b1807a00e42218691022e02e4105800f0aba02c406687bb06ea0e14078823d01d103c62fe80f1029307f4148839881e313ac74c8f290b1502c62ae80b9031a02c444780e88163000c0c6855d0d2202e4105800f0cd635842fc9009042901e601a82e71b2e1d5c2e6892c801b110c3488039019a068c0d08e490172045c01e807901622efc3cd8d9708661d5c1a0800d2472173407784d5125902c60018039088603c4058826881e300e42218691022e3924007820b01e2007c0a48df7047b402415381d303aa08b61a5806d0f0d052622180b9019a063401e80e9228e1a642968f9d0d9e04940c38d1081e31a442218117007203340d180790416003c078826b004603a409989cd09d607ca078c00f054e074c036834b1f321e1c3ad85d50ea203c42964091854e019404884cc80f3110c724800f007a1edc36986e50dd61bb420c8065177e36240a480e900f204cc12b80910ded03362218691007a02e408b80cd045a08f40018286847b1a4411e93c11f3a1d7a143c443086a114c01e827f9aba01ce03980ac845b110c21c8691007a1ecc21a8339022e0f1c11e822d227a0f2c24040cd888600f405c9287046e1a447a480cd284909c600181d284ab000c10a420b807a00e40d286910886045c0d480b902d6357433a845308ba1d740bf8ed700c90646707800e8317000c0b44133807a02e42fe8185150a3a6405292e5024a05fc32683fb046e062a083c4eb139903a601e8443035e000c0e0810102b600e41a9834b01d2003c135924b03620e2c353803d21f606ba074c19100ca1a4400181c1007a008422186dd26c2098413d86ff249606c41c587e11e8a364408380e90c8a04ca0c8c03d035e04040ad875d00720d4c0168f98830b09ac03889cc82e31d6c3ae855d056102e60d380b9004300e401040b98886095406f817107aa02e40c287bb04e210d421c8035067240c20c2c44304aa02e41ea80070d720f1c166803482e30a941628184817309fc16082d480f306941068fd303a501ce0468214807b05c403c81a1034601cc05c803d0042414c91c819080e701cc6d541e586a6056c00481b080e70e14021837500f205c40958d83004201cc18140bf9b9206da03cc2370d22110c0f28239024a01e40b8844312fa02fc1ba839b00850826001804283230b746f84185834e095416b417388a611ac33284b68253014c110411184c24d840c240dd8002458a055c071001d000612186650001023e0128a0e8003000c055800103a200e4001808f020a01bc23387d51fa20642000c001015600e409781790072000c0478f7104ea0414037846725221f54164880b0eb64dcc007807104d6129437d40ab8006023c01c843d16a20d1403a846d08de114c67681f908d601bc000881b0faa203440586990eb61d740c88065025e04a408e81eb019e00943c3858900da15744c8800e8003023c01c80031ee209d4117815d00020d141b6836b03f202ac21e846b00ea01bc70f81410eb60b3c10480cf074640941649373030d02ae047803900063dc413a81c102ba00041b681f9068a206c0c780ab0d1e05cc0df82fb0222098413580dd22724d8400741738072000c047920d020a01ba088c27505ee0bec164826b056d02ae1048287019e1e143c3875b05710006001808f038200e45a8843d031e23d4229800103f204147c1806f0592025c960400196a210f447a8001020a464a000c0390006023c7b88275038200a4007826b11ea2d440ae822f024a206c0888287015613fc0c380011c6e082c38d817283ab0a9c06781fc811f15ac09281d512ea023c1c143179a8e0652189c3130b120a42091c20502450c4e4e681fd061705a481281668613027c102862c826b019409a800e860b000c18080470ded0c060fe8d7f15090bfe1628990859707f40148047001d06f6014800f0baa17bc1654191808606f417f8191042a1f4c6ae83051015064602181bd001607f402281d30baa16342b5819085ff17540b48167005217bc00782cb83fa011c81241bd808a074c40d81bd0d1e31ca0dec56b03fa0704012881b048614b40de86cc832307f401281c0823b1a3c5984045808605a402282a721f6010c0b48045054e0d2c0c8800b05ee0b240fe816708a60b2c10b845908ba07440e1838b08661ff4401811d0d9a07042ea802520490b2e0228301054d01160218191001607f40b48167047e00a400782cb038a0724245818d0216114c0fb845908ba117c0e881c307163b1421a848f0592200c1a48da1008a09940238d9f0aba158416b42cb808600a400788170322002c0fe8217023a)))) (q (q (ReplayFast.packedGroup 6 0x5fc1a5848d211e49f403281ed00e615fc088838e80e700d400380110496019c049817f04064104039409384960024013c20d036e1f5401380f1101501ce405875b0eba3e0c03282c90dca4dcc3ac800f0aba13ac69f934080cf092c00380350022019c10681b70faa202c3ad875d1f0621bc0324067849600d4033801080df035c0d440358022001c0ca82110012064a008c011002a00ce00181d08023000c00840278faa3dba008c04303a6070c00382a708aa43ec0b4400780e6000c00381c1002206bc00f818f004e024a008c00700060704014800f006a0152003c0350006001c008402183a21164021881700421a647558044802308542fd80bd0c35001e0398011082a00d43bb8459013221340c68007025e00cc03740078c3e34442fc879d03fe3f4400340998052003c3bb81b9240a09ac037c379131648c44268d4301e607b418d83511132087a008c029001e00d404c8691001a004403781968023205c008406f805201ba04cc035000636344e6817904d6007c0b640738052003c03982110006074c1a98d1d240a05ec135812b034901ce00181d3006a007c01481a500df01540074035806a01bc1a94035800600d40398099031e070401381af031e00a405c4099806a01c40cf800e806705e400d8379006500d60378034812b1a0c0074035812a000c0d781c10052003c6bf8d65006a00a426d83fb030e0b7c17180af0bde026204ac003003e010c037818f012721440ae407b849e0ba2037c029015501a60978d7a80a32d94032404d83b63f2a025c2db0685006e902801b073d010626d84eb2032003a01fc26104d6064201ec2d900c900d603780a50499007e0188069281600f422082e10abe20e45c58dab086e0e4c00f8035019204b41b18a8c806b2e2c3b5940b0532380407288c4803f1dac1708441061e108c1818369021a007c1594031807a00c41c5897d006a0c0c020811300a200fa020c035118a0c0c15d8035118a0b8422080311da60c0c1c5897b0082060407f8323056a4d7a020c035060600c41c5897d007a0464141803e806b00c417084410abe00f40428041006a44fc02580a1012604e45468345026d012e01e8031006a01041c5897d05c211047698d710abe25ec851803f024204640778fc50f62012c04d81550ade1d542e389750c0a050a025c0d9030100fe1c5897d05c211047698d7112f6106403d8fc507e203ba01ac38b12fa0b842208ed312f6044c04a804b006a106401f8fc50fc20302020c3fb00634104053803120d600f4170897b0882032c0b78a8d009a0f74702825b027a0d043aa84a10b2a164c02040cb814e00c4262845305c20cc43dc8496814f00c401e80cb05c20c0c46281c720a635b410782bb022a0602018c03d05c2110441c8b8b11e610dc3a485cd00620b84479839107262e2c41c85cd088210dc4bd80e501d206ac00f80a10769007e053801f125903a617088f307262e2c41c85cd088210dc0ee93bb22720b4454640e585c223cc1c98441086e03d441c40cb85c225ec22080cb0f720e4c3ab80eb086e03a407280f58192024c9dd82c11c0903a617087b90ea6234c018c97b08820c0c46282b522720d8401887b905c21d5c0ee80e9035503ae17080cb0f721d4c469875712f61104835842d072e4c0407580e50606231415a803101d310ac31440e581ca04e2065c2e10882096c6d58d6d0196414c1a08a8d118a1d54072c5730289037e1ca82030522492a066c161001205ea063c00303864cac0e9408f83a6004c7e880448117000c0584025800200540ca81cb004a0834226844f054e022c0d44025800200941068125046e1a440f1818d034e06540e5931902fa213443282a6804b15fc09282370d220054012815b203e1d2c31282bd0cb6078c0a3829521f203e2012c0150afe049411b86910bfa031c2ae80cd01be1ff4047818d03be039407486d1004a3aba074c57f046e04940ef80850baa054487c870511d2003a072c2370d2222ec7ea825d01fa171c802408f8bfa19a434c86cb0c9a023a06fc001024a08dc34881e3031a0654106884d06ad03360008015032a083409282370d2208e40c681cb263205f44268fb3054d031e2fe82370d2211943358699031a237c0ef81e30ffa22ec7ea80fd200a27c42e3825c80f304941ca822b037207e497f8975060e17e43db860b013e13f407a8079032902fe0d481ef011206e411589d5073e492c0ad812502fa25d418383fb0c16182426d8e0b1c66273460a800e81734a14007406b832a08940e589751aba027a010d179101a070c3e8829700c9006e0bc812f031d005601c800d00e602e400d80e90042110c00a820d0d2208dc16685eb03e600940678d110b1a049404286ce802b02e400d80e900e601ac2fe80bf02fa00541ab40bf801a1b7c105834b1c1e0984145827b05ea0b2408d87571c7a4062039c19f001901ae05c838b088601ac21a8453041600346dc807321f6357411240739aba054a035c003031a02e400d80e9007a00340cf846b00e61a748a3401b801a375c001803900360a04006401b801a00a41058443003604941cf81d3054e43ec88284531e7e004a00dc06b0172003401e80210d2a110c063801b1f1a068c36f807880371a5400d84fd0c5e277438186c3177d02c680482a681073e1c122406381060b52009c1c308ba) (q (ReplayFast.packedGroup 6 0x2f5c4068205013e019400186990c86196c0b480051e9e3624160814b02fd0106000805f044a3574020405f804e000487d80ad1aba081404f900904e10106102809f0115001e020800700be01bc013800100d202b487d822480df00040b580698fa6357408f880c80bf0104007806f0906019409a82d91fde09ac12a40078082009c02f806905fa001c03a800f004e4d04793806500061da49c5801280df05ac16c848300c9001e03482fd0b5a017c0208061001e009c37b86d7000e06940d481d708be11840384007801e3c9c03286fd004e35fc0038003002602d40e9406980d2017c0138041001e01bc6bf8075834a05ac22e82d900a205fa037c06f00e7009c00181d308b20742037c003010600042858027002608540e9804505b21f4c34c806510121d6c084829e80d3017c020800f00d206a46bf835680d3003c020802700be01a4172806100de06940b581d708be1184076807180a6062a037c027001e16e43c08d7f00ca1d6c403938b018d01a600786f70dfa001c3d08781100e006c2ae866705a1017e020800f00da0b7c02f800306ae097c4e6405f890604d2020c041004e007c007806d00be009c19d820d06ae21440ec405f86760942029c4bd04ce09bc0128127050901062858027003e0104032805308a6092c1fd940c80a7142c020806500a60bac2bf8db105de0bb41118e6b21661e3c8614053804e007c169847a8083009c00f82d9029e088412a802710a202b201fc1fd0522273201cc205013e401a01ac637000100c61688004804f000408283f2802306a40f7808903b1001604f8122800300140018011042a0704000805280371d6c3ae82b0802300147b88005002211ac1ca800500020e7c1308031004e065a008c00500020a74002881b000200c4008822f031e06c421e8377044e0e7413580751162050400784531c3e1d6c6ae82fe80230014121801b1036000401880110252014c21e823300ea11b40b9846f023a017c0fd401b80360014000815d00a60592018c37907360004002402d80ca00b42dc401b80720012008c00500224e0401880650036098400781351fdd00c601480108037000c002801102ea383c007801b038206bc135800119da13b40c7401b80220014707800f00e22a4c7fe82431006006c01880050002004440c89570d9500c600280111c1e0db49a4800f00e200140ba85ef0d5e159427f8ff71c6e02f4059401b802200147fe880306da23d4121800f00e2000c0ba88190492006c36886cb0bea37f47b9401b800a00044ab40118022000c002801b0206065200dc0dd054d00460088f71000900460ad81ef00060a9c0208011032a0de400d800f04be0e6200dc15b03de000c1538041002206540028105046a05f2008c01503b201a411240078006097a002c00700220d5c00d8005000e004412c91630062065200dc00700220d5c00d800f000e004400281a903b238a40ad401b800a004400381d902b627540028011000e09640a6815a8023004400d81a5006a00140bd83531b1a38a44ea84db0129006e01a8395000a0044126800722c600c41084011800a00d401f8011003e006a008c005007e00d400889d50476075c0f09105069643ec0f882c905f6117c1c78097010e0a3c2eb8f22807f00440028035072a098401f8dd7001e09ac13a805302d500fe01a8005003e00fc033c24f013900fe01a8011025e24bc26d87050155004601f8261002200d4002815d000e00c40d78201032100fe01f8011006a00140ae8007006239cc0d7403f80220d2c00f81ae802300d41ca8011031d00d61388003000a011434c804302d24cd49958065038643ec6ad84531dae0742019c003008900961a6821b091d00461a9800502ba21440e04005800600cc008820b004a001401a8197035e05a413b83790912122c1cd9205068e04c442681631f06019c07389c70efe23a201ac0050022082c0128035031e00fc0328d0d021d00fe110803f017a35da01fd35b001d00d63488043089e00d401940058066004410580050d2207f40cc8a85089e00d622c827c806700441058025034a084400181d3240a09848b18125089e237c0c68c9705920c3c04b90a3068a1e0c036800e802300540088271002f084401f9204802300540128011002e00141a5848908b2091c0cc834b091211640198dd706961224229839906ea373c01b4033872a003c1468106802f009400a8d5b0065001601280050006005c01a81d31ab605a201ac0350dbe057c0024067834a02a484e8d42806b001400b8025001e00d413581af034a058c03680710ded00d69028004802f000c0028017008500160018007004a00440028015032e084401a803780ca00b42664035806a021400a8211032e0d2c322828d05f500d600a81970d22005410881d1006a19140078251035900d6032875d006e003c36f821d0a460b4433a8220804f383c1464005804a428c007800500ca0c343ae88a904c227dc06a4005802a07440c1802701b600146ff87892015009e051844f002a074410880110d22098418a92db1be604947848dce804b001c1ab8007041a00540ca81cb004e07bc0129162804f06541bc82a31a86481495181a880230054008800703ca092c00380350022019c013807300de05f202ec2d100ba0b543db84e080e7001c00882ab006a092c03380270126) (ReplayFast.packedGroup 6 0x5aa006c0350009001e3e986010d3a20240c48666800b0004009800f001a001400e80270496114c00d800706c62d9429e853107f600641c3401d803611640c14019848208c41b181db01c20aa4025400f801a0014039800f004e09dc00c801b08b201640cc400580260004150800d0006004c40b80010d1a006c00e800504421f4c32d8ff4803b006c0b3804302d206f401040058026006c00c885100f60012006c003004e007c006801900261ddc00d800f0046059c10a823f03fa0b2c0b4803d008a1f4c18586991b3e16ac179806f1012114c230845f003a079c79392ea8047003c0118027003e0064012805901bd0096007802300021a3413c8135055e4022011c027003e0064009801b001e2a1403480a5008e114c0bf801d1e4e014200eced70269004e0008027003a007c00680030cb600640078001002605ac0d48a8502d2075c011806d019e011c09283050b1a0c243d081bf1f49004e00c801b001e004c02040238032003c0d48a8500da011c778401d8006007400d800f0056009422c80230082015c0eb402b80360064007816903aa08b415340258032003c0cb819904a2011c9a0401d8002010c0f4801b00aa006c00c800f10a206641288195008e033c3c081710b11006e013801b003e084400181d3003a00fc0bd401d800207a400dc00f004e069400d800d0422000c94281d28037000c01381a503a6003c13580010d1a009c0bd801903e636841649009004e000405687bb013e357434e805d1c2245ea00cc0190036009200cc2090031006e013801d0046006400f804f004e007c02e80550056180434e86670aba006c33a402b90a20882012c0010062009c00c801f00021a64026802508a600bc0018309008604943cf40258046009c00c801f0002013413186930006009404f82d105a900960118019004e007c021805d00aa008c0138019003e007400786990086013c02e800100da01340158693097a009413080330baa0bc43e38fbf00761ff4164830f068a1e0c3ad805280bb009c056817b0e620842029c001119e0a7a01dc0270032007c011800f0086001c01d80551a4e08843e9860122f60294406845f03e900ee013817b1a4e0842019c0270032007c0118043003a003c027806d0066218c01582eb000e1e1c1a283110076038c7e48157216d00ee0138019003e0074021804f009a000401d84f0809f009c000831700d500ee0138023001e01b43c0875b0075013632d8000806700041e48829000606d2017c0270512084ca12402b8032000435c88b90d26056401180270d6e1f1c00f86b304c6081c00e835b053e00ec7a981cd284a017200ec33b0033000c0008007004e196c1e4805f003a00ac040801900fa031406880d311ee0a4c1b99159016d0076000829f005e007402f865b0046009c02681d3008a085401e80330fa61a64039880900a61d6c3db804e809b017c007826b00020a7c017801d0cb60f240118693000e009c16786ed22b2013402787530ea200ec12982d1022e3fb41fd824b04fd0136000865b0792008c167915900be003c14f801d0d261d6c02680611afe01b478b80b080c3001c0078065026a1f44260405f8002196c0b4819d053e00bc00e800102d6009c0d2802303ae003c052817f10a2065c02987b7013e19d43ad804e80a70004349800f0c5603ec26d8065026a3c9a011c023001d001e00780070047008c000403d804e410404740078006001c013801f008600f40bd8211007f009c00080ad0e62027c01c403d800e010c013801f00ce001c0218851000e010c01f8027003e003c17587770442014c22980a50326088402f803c80a71f4c03084890916202c10c821b0b7601da01fc027000e007c007803f0006010c02a8851032a088405287d30326014c4058bd70eb60b1a029c00f08a6117c230805300bf0ab428586291b9d015e0dd848a80ab009c00f8066807f009c00f8001015a05ec1088731013e082401cc89d0001001e003800f004e000402f803f00aa004c056817b041a07cc00181d31afe09ac01c85270ef619d2009c003004e114c007801303b2059c22c8d7f019a05e476b830c8027003c009826b040202fa009c459004e114c00981d11dae024202ac027007e017c229800f034a09dc0b581a903ae117c230845d02fe000c0b48ed700a70184032830d0a3e1474029403f80be001c013800f007e069422f84610006009c0eb8a85034a1ddc0008169024e015c133826f008e0154247821704360eec40b85890baa4ea202aca8500c201542c683130b661a6a02ac0610b5a0f9a01fc05f000e003c000803f02ca07ac001816704d600e41cc80551ac21a741be837b0b0a34dc4218fc0807f001c007807100ea000c01f4075800e003c00182df060101c600780470eee017c030800f00e240942d682bf07460b2417c8f27053501c602f800f0112018401390251b3e16b426181c5039207dc085807104da099413581cf00ea123c1384075863e03dc3ec4071a04a368429386fb01ee1b64061405f80be001c002c069004e003c000806f015a05ec0f987d31aba02244068699008e00142ae858a80df003c00080330006196c0d982148067003c00087d31aba2034102809f0d3240240194069804e00040d2816b09161f4c10b880d0d323f9202fc027001e000402081a502d606740d487d31aba))) (q (ReplayFast.packedGroup 3 0x26006800500520004003809f0016075454281ef007200240cc8203009200da005c00d000a00a40008007013e002c54281fd03de00e400481991e4643ec1018049100e09ca005c013001a00140148001000e027c007801b0022022400e800a80270014014800f03ae07641a580131e45007601c8009032e05fc024802c80370004003809f040a163426d8d50801f00147078001000e027c002800f09ea1f2a007c001000e027c4ba8001000e081404f800f003301fc031400f800204fc60a8004800f0014014800f000e0d2c00982c3001e001c1a580130cea0232009c0050eb602ea003c005000e0892007c005000e) (q (ReplayFast.packedGroup 2 0x140138007000200d40f94001800a00a40038027034a00040bd81d3004e005400b4001804e08340e98229000a000434692ff019e409426d80090c1630543824009800a000431881250d060e7a003c0050002001c102809f001a0064007802925fe002c0ea8009019e076403c8851252e06540be805b0275) (ReplayFast.packedGroup 0 0x180050fee0002002c65f0001000e20980018002428c00240018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40488 : (runProg 6 (evenMask 217) (s40488,get4 s40488 0) p40488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h68 h76 h84 h100 h107 h112 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40488 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3206 126),Z7552,(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z4674,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1431 84),Z5766,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2095 57),Z6896,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3501,(R Z7737 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z901 84),Z5233,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1604 u127 127),Z6370,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2346 u125 125),(R Z7032 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4113,(R Z7849 u116 116),(R u71 Z369 71)⟩,⟨Z1105,Z5426,Z1105,Z1105⟩,⟨(R Z1760 u100 100),(R Z6732 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7200 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4411,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u57 Z1250 57),(R Z5588 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1925,(R Z6823 u68 68),Z1925,Z1925⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7383,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3319,(R Z7616 u116 116),(R u65 Z24 65)⟩,⟨(R (R Z781 u12 12) u48 48),Z4935,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5825,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6935,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩⟩,⟨⟨Z292,Z3613,(R Z7758 u28 28),Z292⟩,⟨Z943,Z5298,Z943,Z943⟩,⟨Z1642,Z6506,Z1642,Z1642⟩,⟨(R u63 Z2420 63),Z7075,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4246,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),(R Z5449 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1787,(R (R Z6754 u28 28) u68 68),Z1787,Z1787⟩,⟨Z2657,Z7275,Z2657,Z2657⟩⟩,⟨⟨Z628,(R Z4474 u100 100),Z628,Z628⟩,⟨Z1319,Z5626,Z1319,Z1319⟩,⟨(R Z1973 u118 118),(R (R Z6845 u28 28) u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2945 57),Z7437,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,Z7667,(R u1 Z40 1)⟩,⟨(R u112 (R u76 Z802 76) 112),Z4977,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨(R u126 Z1535 126),(R (R Z5990 u28 28) u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2206,Z6964,Z2206,Z2206⟩⟩,⟨⟨(R u7 Z316 7),Z3729,(R Z7785 u116 116),(R u7 Z316 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5344,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u1 Z1669 1),Z6610,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u112 Z2498 112),(R (R Z7135 u28 28) u116 116),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z476,Z4307,Z476,Z476⟩,⟨(R u71 Z1175 71),Z5482,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1825,(R Z6774 u68 68),Z1825,Z1825⟩,⟨Z2678,Z7312,Z2678,Z2678⟩⟩,⟨⟨Z663,(R Z4508 u100 100),Z663,Z663⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5669 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u71 Z2007 71),(R Z6862 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7462,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3430,Z7705,(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z5023 u107 107),Z864,Z864⟩,⟨(R u63 Z1563 63),Z6090,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2295,(R Z6998 u28 28),Z2295,Z2295⟩⟩,⟨⟨(R u71 Z333 71),(R Z3939 u107 107),(R Z7813 u116 116),(R u71 Z333 71)⟩,⟨(R u117 Z1058 117),(R Z5387 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1717,(R Z6714 u68 68),Z1717,Z1717⟩,⟨(R u121 Z2541 121),Z7159,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z519,Z4350,Z519,Z519⟩,⟨(R u84 Z1220 84),(R Z5526 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1873,(R Z6799 u68 68),Z1873,Z1873⟩,⟨(R u63 Z2833 63),(R Z7356 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z700,Z4584,Z700,Z700⟩,⟨Z1387,Z5714,Z1387,Z1387⟩,⟨Z2053,(R (R Z6879 u68 68) u116 116),Z2053,Z2053⟩,⟨(R u121 Z3059 121),Z7505,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7562 u116 116),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z4683,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1435 84),Z5780,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2117 121),Z6900,(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨Z267,Z3517,(R Z7743 u28 28),Z267⟩,⟨(R u84 Z905 84),(R (R Z5249 u100 100) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6390,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2382 126),Z7047,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4191,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨(R Z1764 u100 100),(R Z6740 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2617,Z7232,Z2617,Z2617⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4422 u100 100),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u121 Z1271 121),(R Z5593 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6830 u68 68),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2912,Z7387,Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,(R Z7621 u116 116),(R u65 Z28 65)⟩,⟨(R u76 Z785 76),Z4947,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1481,Z5854,Z1481,Z1481⟩,⟨Z2180,Z6939,Z2180,Z2180⟩⟩,⟨⟨Z296,Z3645,(R (R Z7764 u28 28) u116 116),Z296⟩,⟨(R u84 Z948 84),Z5310,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1649,Z6530,Z1649,Z1649⟩,⟨(R (R Z2453 u107 107) u127 127),Z7089,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z447,Z4259,Z447,Z447⟩,⟨(R u7 Z1146 7),Z5458,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1803,(R Z6759 u68 68),Z1803,Z1803⟩,⟨(R Z2661 u116 116),Z7282,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z638,(R Z4489 u100 100),Z638,Z638⟩,⟨Z1328,Z5640,Z1328,Z1328⟩,⟨Z1977,(R Z6849 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z7445 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,Z7673,(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z4992 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1542 126),(R Z6006 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2210 u171 171),Z6973,(R Z2210 u171 171),(R Z2210 u171 171)⟩⟩,⟨⟨(R u71 Z320 71),Z3799,Z7797,(R u71 Z320 71)⟩,⟨Z1023,(R Z5353 u100 100),Z1023,Z1023⟩,⟨(R u65 Z1692 65),Z6626,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2502 112),(R Z7143 u116 116),(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨(R u76 Z480 76),Z4319,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1196,Z5496,Z1196,Z1196⟩,⟨Z1829,(R Z6781 u68 68),Z1829,Z1829⟩,⟨(R u117 Z2757 117),(R Z7322 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4530,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1369,(R (R Z5677 u100 100) u107 107),Z1369,Z1369⟩,⟨(R u71 Z2016 71),(R Z6866 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7469,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3446,Z7714,(R (R Z162 u12 12) u20 20)⟩,⟨Z881,Z5044,Z881,Z881⟩,⟨Z1574,(R Z6162 u116 116),Z1574,Z1574⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7003,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 Z337 7),Z4064,(R Z7821 u116 116),(R u7 Z337 7)⟩,⟨Z1070,Z5394,Z1070,Z1070⟩,⟨Z1726,(R Z6719 u68 68),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z7163,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z531,Z4359,Z531,Z531⟩,⟨Z1224,Z5532,Z1224,Z1224⟩,⟨(R Z1895 u53 53),(R Z6806 u68 68),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2852 117),Z7362,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z704,(R Z4602 u107 107),Z704,Z704⟩,⟨Z1391,Z5726,Z1391,Z1391⟩,⟨(R u112 Z2058 112),Z6884,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7515,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3301 126),(R Z7591 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),Z4687,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u76 Z1439 76),(R Z5791 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2131 u107 107),(R Z6915 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩⟩,⟨⟨Z272,Z3524,(R Z7749 u28 28),Z272⟩,⟨Z909,(R Z5256 u100 100),Z909,Z909⟩,⟨Z1633,(R Z6442 u116 116),Z1633,Z1633⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7060,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1125 u118 118),Z5438,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1768,(R Z6744 u68 68),Z1768,Z1768⟩,⟨Z2626,(R (R Z7255 u28 28) u116 116),Z2626,Z2626⟩⟩,⟨⟨Z609,Z4451,Z609,Z609⟩,⟨(R u121 Z1279 121),Z5602,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1954,(R Z6834 u68 68),Z1954,Z1954⟩,⟨(R (R Z2925 u116 116) u118 118),Z7405,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z7634,(R u65 Z32 65)⟩,⟨(R u112 (R u76 Z791 76) 112),(R Z4954 u100 100),(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨Z1490,(R Z5954 u68 68),Z1490,Z1490⟩,⟨Z2187,(R Z6944 u116 116),Z2187,Z2187⟩⟩,⟨⟨(R u7 Z304 7),Z3661,Z7772,(R u7 Z304 7)⟩,⟨Z961,Z5322,Z961,Z961⟩,⟨Z1654,(R Z6546 u28 28),Z1654,Z1654⟩,⟨(R u112 Z2486 112),Z7112,(R u112 Z2486 112),(R u112 Z2486 112)⟩⟩,⟨⟨Z460,Z4291,Z460,Z460⟩,⟨(R u71 Z1161 71),(R Z5464 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6763 u68 68),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2665,(R Z7297 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z647,(R Z4494 u100 100),Z647,Z647⟩,⟨Z1338,(R (R Z5654 u100 100) u107 107),Z1338,Z1338⟩,⟨(R u7 Z1987 7),(R (R Z6854 u68 68) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7449 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,Z7677,(R u65 Z69 65)⟩,⟨(R u65 Z840 65),(R Z4999 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1547,(R (R Z6022 u68 68) u116 116),Z1547,Z1547⟩,⟨Z2245,Z6983,Z2245,Z2245⟩⟩,⟨⟨(R u71 Z325 71),Z3824,(R Z7801 u116 116),(R u71 Z325 71)⟩,⟨(R Z1046 u53 53),(R Z5360 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u65 Z1700 65),(R Z6646 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2506 112),Z7148,(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨Z484,Z4328,Z484,Z484⟩,⟨(R Z1205 u20 20),(R Z5509 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1833,(R Z6785 u68 68),Z1833,Z1833⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7333 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z684,(R Z4554 u107 107),Z684,Z684⟩,⟨Z1375,(R Z5693 u100 100),Z1375,Z1375⟩,⟨(R u71 Z2022 71),(R Z6870 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7475,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3470,Z7720,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z885 u20 20),Z5054,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1584,Z6262,Z1584,Z1584⟩,⟨Z2330,Z7016,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z341 7),Z4084,(R Z7828 u116 116),(R u7 Z341 7)⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨Z1743,(R Z6724 u68 68),Z1743,Z1743⟩,⟨Z2563,(R Z7178 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u76 Z576 76),Z4371,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1228,Z5545,Z1228,Z1228⟩,⟨Z1902,(R Z6811 u68 68),Z1902,Z1902⟩,⟨(R u117 Z2863 117),Z7370,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4614 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1422 84),Z5741,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 Z2071 112),Z6888,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3119 u116 116),(R (R Z7529 u28 28) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3305 126),Z7606,(R u65 Z20 65)⟩,⟨Z761,Z4704,Z761,Z761⟩,⟨Z1464,(R Z5805 u107 107),Z1464,Z1464⟩,⟨Z2151,Z6924,Z2151,Z2151⟩⟩,⟨⟨Z288,Z3548,(R Z7754 u28 28),Z288⟩,⟨(R Z938 u20 20),Z5275,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1638,Z6474,Z1638,Z1638⟩,⟨Z2401,(R Z7066 u116 116),Z2401,Z2401⟩⟩,⟨⟨(R u65 Z424 65),(R Z4220 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,(R Z5444 u100 100),Z1129,Z1129⟩,⟨Z1776,(R Z6749 u68 68),Z1776,Z1776⟩,⟨Z2651,(R Z7270 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z621,Z4462,Z621,Z621⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5614,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1963,(R (R Z6841 u28 28) u68 68),Z1963,Z1963⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7421 u116 116),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R Z7646 u28 28),(R u1 Z36 1)⟩,⟨Z798,Z4960,Z798,Z798⟩,⟨(R Z1498 u125 125),(R Z5974 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2196,Z6952,Z2196,Z2196⟩⟩,⟨⟨(R u7 Z309 7),Z3670,Z7778,(R u7 Z309 7)⟩,⟨(R u84 Z1001 84),Z5332,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1658,Z6578,Z1658,Z1658⟩,⟨(R u112 Z2490 112),(R Z7126 u116 116),(R u112 Z2490 112),(R u112 Z2490 112)⟩⟩,⟨⟨(R u76 Z469 76),Z4301,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1169 71),Z5471,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1821,(R (R Z6769 u28 28) u68 68),Z1821,Z1821⟩,⟨Z2671,Z7301,Z2671,Z2671⟩⟩,⟨⟨Z652,(R Z4504 u100 100),Z652,Z652⟩,⟨Z1355,(R Z5661 u100 100),Z1355,Z1355⟩,⟨(R u7 Z1995 7),(R Z6858 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z7454,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z88,Z3424,(R Z7693 u28 28),Z88⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u63 Z1557 63),Z6070,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u112 Z2280 112),(R Z6992 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨(R u71 Z329 71),Z3868,Z7808,(R u71 Z329 71)⟩,⟨Z1051,(R Z5373 u107 107),Z1051,Z1051⟩,⟨Z1706,(R Z6694 u116 116),Z1706,Z1706⟩,⟨(R u57 Z2516 57),Z7154,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z493,(R Z4336 u107 107),Z493,Z493⟩,⟨(R u84 Z1213 84),Z5519,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1837,(R Z6789 u68 68),Z1837,Z1837⟩,⟨(R (R u117 Z2771 117) u125 125),Z7344,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z693,Z4571,Z693,Z693⟩,⟨Z1381,(R Z5700 u100 100),Z1381,Z1381⟩,⟨Z2036,(R Z6874 u68 68),Z2036,Z2036⟩,⟨(R u57 Z3033 57),(R Z7481 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3489,(R Z7728 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z892 84),(R Z5210 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1600,Z6318,Z1600,Z1600⟩,⟨Z2339,Z7021,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z362 71),Z4100,(R Z7835 u116 116),(R u71 Z362 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5419 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1756,(R Z6728 u68 68),Z1756,Z1756⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7185,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u76 Z584 76),Z4399,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u57 Z1242 57),Z5564,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u117 Z1911 117),(R (R Z6816 u68 68) u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2884,Z7377,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z720 7),Z4631,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1427,(R Z5755 u107 107),Z1427,Z1427⟩,⟨Z2083,Z6892,Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z7546,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3209 126),Z7553,(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z4675,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u76 Z1432 76),Z5774,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2097 57),Z6897,(R u57 Z2097 57),(R u57 Z2097 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3503,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z902 84),Z5245,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1605 u127 127),Z6374,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2347 u125 125),(R Z7034 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4114,(R Z7851 u116 116),(R u71 Z370 71)⟩,⟨Z1107,Z5428,Z1107,Z1107⟩,⟨(R Z1761 u100 100),(R Z6733 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2611 u118 118),Z7201,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4412,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u121 Z1265 121),(R (R Z5589 u100 100) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1928,(R Z6824 u68 68),Z1928,Z1928⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7384,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,Z7618,(R u65 Z25 65)⟩,⟨(R Z782 u48 48),Z4939,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1475,Z5826,Z1475,Z1475⟩,⟨Z2164,(R Z6936 u28 28),Z2164,Z2164⟩⟩,⟨⟨Z293,Z3633,(R Z7759 u28 28),Z293⟩,⟨(R u84 Z944 84),Z5300,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1643,Z6514,Z1643,Z1643⟩,⟨(R Z2423 u48 48),Z7076,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z436,Z4247,Z436,Z436⟩,⟨(R u7 Z1141 7),(R Z5451 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1788,(R Z6756 u68 68),Z1788,Z1788⟩,⟨Z2658,(R Z7276 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z631,(R (R Z4478 u100 100) u107 107),Z631,Z631⟩,⟨Z1320,Z5629,Z1320,Z1320⟩,⟨(R Z1974 u118 118),(R (R (R Z6846 u28 28) u68 68) u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2946 57),Z7438,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,Z7668,(R u1 Z41 1)⟩,⟨(R u112 (R u76 Z803 76) 112),(R Z4979 u100 100),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨(R u126 Z1536 126),(R Z5994 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2207,Z6965,Z2207,Z2207⟩⟩,⟨⟨(R u7 Z317 7),Z3754,(R Z7789 u116 116),(R u7 Z317 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5346,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u1 Z1672 1),Z6614,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2499 112),Z7137,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨(R u76 Z477 76),Z4308,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1177,Z5485,Z1177,Z1177⟩,⟨Z1826,(R Z6775 u68 68),Z1826,Z1826⟩,⟨Z2680,Z7313,Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4514,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5670 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u71 Z2010 71),(R Z6863 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7463,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3441,Z7706,(R u71 (R u65 Z125 65) 71)⟩,⟨Z869,(R Z5027 u107 107),Z869,Z869⟩,⟨Z1564,(R Z6094 u116 116),Z1564,Z1564⟩,⟨Z2310,(R (R Z6999 u28 28) u116 116),Z2310,Z2310⟩⟩,⟨⟨Z334,Z3955,(R Z7815 u116 116),Z334⟩,⟨(R u117 Z1062 117),(R Z5388 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1720,(R Z6715 u68 68),Z1720,Z1720⟩,⟨(R u121 Z2542 121),Z7160,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4351,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 Z1221 84),(R Z5527 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1876,(R Z6800 u68 68),Z1876,Z1876⟩,⟨(R u63 Z2842 63),(R Z7358 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z701,(R Z4590 u107 107),Z701,Z701⟩,⟨Z1388,Z5715,Z1388,Z1388⟩,⟨(R Z2054 u48 48),(R Z6880 u68 68),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7506,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7572,(R u1 Z13 1)⟩,⟨(R u71 Z745 71),Z4684,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u76 Z1436 76),Z5781,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u121 Z2119 121),Z6901,(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨Z268,Z3519,(R Z7744 u28 28),Z268⟩,⟨(R u84 Z906 84),(R Z5252 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6394 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2384 126),(R Z7051 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4194,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1116,(R Z5434 u107 107),Z1116,Z1116⟩,⟨Z1765,(R Z6741 u68 68),Z1765,Z1765⟩,⟨Z2619,Z7242,Z2619,Z2619⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4434 u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u121 Z1274 121),(R Z5595 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6831 u68 68),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2913,(R Z7390 u116 116),Z2913,Z2913⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,Z7622,(R u65 Z29 65)⟩,⟨Z787,Z4949,Z787,Z787⟩,⟨Z1484,Z5855,Z1484,Z1484⟩,⟨Z2183,Z6940,Z2183,Z2183⟩⟩,⟨⟨Z297,Z3647,Z7769,Z297⟩,⟨(R u84 Z950 84),(R Z5315 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1650,(R Z6534 u28 28),Z1650,Z1650⟩,⟨(R u112 Z2481 112),Z7100,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z457,Z4263,Z457,Z457⟩,⟨(R u7 Z1148 7),Z5459,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6760 u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2662 u116 116),(R Z7285 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z641,(R Z4490 u100 100),Z641,Z641⟩,⟨Z1331,Z5641,Z1331,Z1331⟩,⟨(R u7 Z1981 7),(R Z6850 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R Z7446 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3386,Z7674,(R u65 Z66 65)⟩,⟨(R u1 Z817 1),(R (R Z4993 u100 100) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1544 126),(R Z6010 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2215 u171 171),Z6975,(R Z2215 u171 171),(R Z2215 u171 171)⟩⟩,⟨⟨(R u71 Z321 71),Z3818,Z7798,(R u71 Z321 71)⟩,⟨Z1025,(R (R Z5354 u100 100) u107 107),Z1025,Z1025⟩,⟨(R u65 Z1694 65),Z6634,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2503 112),Z7145,(R u112 Z2503 112),(R u112 Z2503 112)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4322 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1197,Z5497,Z1197,Z1197⟩,⟨Z1830,(R Z6782 u68 68),Z1830,Z1830⟩,⟨(R u117 Z2758 117),Z7323,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z679,Z4534,Z679,Z679⟩,⟨Z1372,(R (R Z5678 u100 100) u107 107),Z1372,Z1372⟩,⟨(R u71 Z2018 71),(R (R Z6867 u68 68) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7470,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3447,(R Z7716 u116 116),(R Z163 u12 12)⟩,⟨Z882,Z5045,Z882,Z882⟩,⟨Z1580,Z6202,Z1580,Z1580⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7007 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 Z338 7),Z4071,Z7823,(R u7 Z338 7)⟩,⟨Z1076,Z5395,Z1076,Z1076⟩,⟨Z1729,(R Z6720 u68 68),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7165 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4362,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1225 84),Z5540,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1897 u53 53),(R Z6807 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2854 117),Z7363,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z705,(R Z4603 u107 107),Z705,Z705⟩,⟨Z1392,Z5730,Z1392,Z1392⟩,⟨Z2059,Z6885,Z2059,Z2059⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7520 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u126 (R u112 Z3302 112) 126),(R (R Z7595 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z4688,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5794 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2136,Z6920,Z2136,Z2136⟩⟩,⟨⟨Z285,Z3545,(R Z7750 u28 28),Z285⟩,⟨Z915,(R Z5259 u107 107),Z915,Z915⟩,⟨Z1634,Z6462,Z1634,Z1634⟩,⟨(R u126 Z2391 126),Z7061,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4203,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1126 u118 118),Z5440,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1770,(R Z6745 u68 68),Z1770,Z1770⟩,⟨Z2632,Z7259,Z2632,Z2632⟩⟩,⟨⟨Z611,Z4452,Z611,Z611⟩,⟨(R u121 Z1280 121),Z5606,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1957,(R Z6835 u68 68),Z1957,Z1957⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z7409 u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,Z7636,(R u65 Z33 65)⟩,⟨(R u112 Z794 112),Z4956,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R Z1495 u125 125),(R Z5958 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2188,(R Z6949 u28 28),Z2188,Z2188⟩⟩,⟨⟨(R u7 Z305 7),Z3663,(R Z7774 u116 116),(R u7 Z305 7)⟩,⟨Z969,Z5324,Z969,Z969⟩,⟨Z1655,(R Z6550 u28 28),Z1655,Z1655⟩,⟨(R u112 Z2487 112),(R Z7118 u28 28),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z461 u12 12),Z4293,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1163 71),Z5465,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1817 u107 107),(R Z6764 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2667,Z7298,Z2667,Z2667⟩⟩,⟨⟨Z649,(R Z4495 u100 100),Z649,Z649⟩,⟨Z1339,(R Z5657 u100 100),Z1339,Z1339⟩,⟨(R u7 Z1990 7),(R Z6855 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z7450 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R Z7680 u116 116),(R u65 Z70 65)⟩,⟨(R u65 Z843 65),(R Z5000 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,(R Z6026 u68 68),Z1553,Z1553⟩,⟨Z2250,Z6985,Z2250,Z2250⟩⟩,⟨⟨(R u71 Z326 71),Z3825,Z7803,(R u71 Z326 71)⟩,⟨(R Z1047 u53 53),(R Z5361 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u65 Z1701 65),(R Z6666 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z7150 u116 116),Z2507,Z2507⟩⟩,⟨⟨Z485,Z4331,Z485,Z485⟩,⟨(R Z1207 u20 20),Z5511,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1834,(R Z6786 u68 68),Z1834,Z1834⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7336,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z686,Z4560,Z686,Z686⟩,⟨Z1376,(R Z5695 u100 100),Z1376,Z1376⟩,⟨(R u71 Z2023 71),(R Z6871 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7476,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨Z194,Z3471,(R Z7721 u116 116),Z194⟩,⟨(R Z887 u20 20),(R Z5196 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1585,Z6266,Z1585,Z1585⟩,⟨Z2332,Z7017,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z342 7),(R Z4086 u107 107),Z7829,(R u7 Z342 7)⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨Z1744,(R Z6725 u68 68),Z1744,Z1744⟩,⟨Z2564,Z7179,Z2564,Z2564⟩⟩,⟨⟨(R u76 Z578 76),Z4372,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1232,Z5549,Z1232,Z1232⟩,⟨(R u117 Z1903 117),(R Z6812 u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),Z7371,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4615 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u76 Z1423 76),Z5744,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2072,Z6889,Z2072,Z2072⟩,⟨Z3120,Z7533,Z3120,Z3120⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u112 Z3306 112) 126),Z7612,(R u65 Z21 65)⟩,⟨Z772,Z4721,Z772,Z772⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5809 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6925,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩⟩,⟨⟨Z289,Z3550,(R Z7755 u28 28),Z289⟩,⟨(R Z940 u20 20),(R Z5283 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1639,(R Z6486 u116 116),Z1639,Z1639⟩,⟨Z2412,(R Z7072 u28 28),Z2412,Z2412⟩⟩,⟨⟨(R u65 Z427 65),Z4231,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),(R (R Z5445 u100 100) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1777,(R Z6750 u68 68),Z1777,Z1777⟩,⟨Z2652,Z7272,Z2652,Z2652⟩⟩,⟨⟨Z624,Z4463,Z624,Z624⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5615,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1965,(R (R Z6842 u28 28) u68 68),Z1965,Z1965⟩,⟨(R u57 Z2939 57),Z7427,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R (R Z7650 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R u112 Z799 112),Z4961,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1499 u125 125),(R Z5978 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2198,Z6953,Z2198,Z2198⟩⟩,⟨⟨(R u7 Z310 7),Z3689,(R Z7780 u116 116),(R u7 Z310 7)⟩,⟨(R u84 Z1007 84),Z5338,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1659,(R Z6594 u116 116),Z1659,Z1659⟩,⟨(R u112 Z2491 112),(R Z7130 u28 28),(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u76 Z470 76),Z4303,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1171 71),(R Z5475 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1822,(R Z6770 u68 68),Z1822,Z1822⟩,⟨Z2672,Z7303,Z2672,Z2672⟩⟩,⟨⟨Z653,(R Z4505 u100 100),Z653,Z653⟩,⟨Z1358,(R (R Z5663 u100 100) u107 107),Z1358,Z1358⟩,⟨(R u7 Z1996 7),(R Z6859 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7455,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3425,Z7698,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z5015,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1558,Z6074,Z1558,Z1558⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z6994 u28 28),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩⟩,⟨⟨(R u71 Z330 71),Z3914,Z7809,(R u71 Z330 71)⟩,⟨(R u117 Z1053 117),Z5379,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1712,(R Z6702 u116 116),Z1712,Z1712⟩,⟨(R u57 Z2521 57),Z7155,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4340,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1215 84),(R Z5522 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1838,(R Z6790 u68 68),Z1838,Z1838⟩,⟨Z2825,Z7347,Z2825,Z2825⟩⟩,⟨⟨Z695,Z4579,Z695,Z695⟩,⟨Z1384,(R Z5705 u100 100),Z1384,Z1384⟩,⟨Z2042,(R Z6875 u68 68),Z2042,Z2042⟩,⟨(R u57 Z3034 57),(R Z7484 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3491,(R Z7733 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z894 84),Z5216,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1601 u127 127),Z6322,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2342 u125 125),Z7023,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4102,(R Z7838 u116 116),(R u71 Z363 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5421,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1757,(R (R Z6729 u68 68) u116 116),Z1757,Z1757⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7195,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u76 Z585 76),Z4400,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u57 Z1244 57),Z5575,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u117 Z1914 117),(R Z6818 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2885,Z7378,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z722 7),Z4640,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5758 u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u57 Z2086 57),Z6893,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),Z7547,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7555 u116 116),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),Z4676,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1433,Z5776,Z1433,Z1433⟩,⟨(R u57 Z2100 57),Z6898,(R u57 Z2100 57),(R u57 Z2100 57)⟩⟩,⟨⟨Z247,Z3505,(R Z7741 u28 28),Z247⟩,⟨(R u84 Z903 84),(R Z5247 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1606,Z6382,Z1606,Z1606⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7036 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩⟩,⟨⟨(R Z386 u68 68),Z4115,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1108,Z5429,Z1108,Z1108⟩,⟨(R Z1762 u100 100),(R Z6735 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7209,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z595 76),Z4415,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u121 Z1268 121),(R Z5590 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1931,(R Z6825 u68 68),Z1931,Z1931⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7385,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3322,Z7619,(R u65 Z26 65)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z4940 u100 100),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1476,Z5830,Z1476,Z1476⟩,⟨Z2173,Z6937,Z2173,Z2173⟩⟩,⟨⟨Z294,Z3642,(R (R Z7761 u28 28) u116 116),Z294⟩,⟨(R u84 Z945 84),Z5301,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1644,Z6522,Z1644,Z1644⟩,⟨(R u112 Z2429 112),Z7078,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨(R u7 Z1143 7),(R Z5452 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1790,(R Z6757 u68 68),Z1790,Z1790⟩,⟨Z2659,Z7278,Z2659,Z2659⟩⟩,⟨⟨Z632,(R (R Z4480 u100 100) u107 107),Z632,Z632⟩,⟨Z1322,Z5630,Z1322,Z1322⟩,⟨(R Z1975 u118 118),(R (R Z6847 u28 28) u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2947 57),(R Z7442 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,Z7669,(R u1 Z43 1)⟩,⟨(R u112 Z804 112),(R Z4982 u107 107),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u126 Z1539 126),(R Z5998 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2208,(R Z6969 u116 116),Z2208,Z2208⟩⟩,⟨⟨(R u71 Z318 71),Z3756,Z7791,(R u71 Z318 71)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5350,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R Z1680 u161 161),Z6618,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u112 Z2500 112),Z7138,(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨(R u76 Z478 76),Z4315,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1182,Z5486,Z1182,Z1182⟩,⟨Z1827,(R (R Z6777 u68 68) u116 116),Z1827,Z1827⟩,⟨Z2683,Z7314,Z2683,Z2683⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4516,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z5674 u100 100) u107 107),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u71 Z2012 71),(R Z6864 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7466 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3443,Z7712,(R u71 (R u65 Z126 65) 71)⟩,⟨Z871,Z5034,Z871,Z871⟩,⟨Z1565,Z6138,Z1565,Z1565⟩,⟨Z2313,Z7001,Z2313,Z2313⟩⟩,⟨⟨(R u7 Z335 7),Z3963,Z7818,(R u7 Z335 7)⟩,⟨(R u117 Z1064 117),Z5391,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1723,(R Z6716 u68 68),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7161 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4352,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1222,(R Z5529 u100 100),Z1222,Z1222⟩,⟨Z1893,(R Z6802 u68 68),Z1893,Z1893⟩,⟨(R u63 Z2843 63),(R Z7359 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z702,(R Z4592 u107 107),Z702,Z702⟩,⟨Z1389,(R Z5719 u107 107),Z1389,Z1389⟩,⟨(R Z2055 u48 48),(R (R Z6881 u68 68) u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3071,(R Z7510 u116 116),Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7582,(R u1 Z14 1)⟩,⟨(R u71 Z746 71),Z4685,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5786,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2126 121),Z6910,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨Z269,Z3521,(R (R Z7746 u28 28) u116 116),Z269⟩,⟨Z907,(R Z5253 u100 100),Z907,Z907⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6418,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7058 u28 28),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4195,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1119,Z5435,Z1119,Z1119⟩,⟨Z1766,(R Z6742 u68 68),Z1766,Z1766⟩,⟨Z2620,(R Z7249 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z599,Z4447,Z599,Z599⟩,⟨(R u121 Z1276 121),(R Z5596 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6832 u68 68),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2914,(R Z7393 u116 116),Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R Z7625 u116 116),(R u65 Z30 65)⟩,⟨(R u112 Z788 112),Z4950,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1485,Z5860,Z1485,Z1485⟩,⟨Z2185,Z6942,Z2185,Z2185⟩⟩,⟨⟨Z298,Z3649,Z7770,Z298⟩,⟨(R u84 Z952 84),Z5319,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1652,(R Z6538 u28 28),Z1652,Z1652⟩,⟨(R u112 Z2482 112),Z7101,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z458,(R Z4266 u100 100),Z458,Z458⟩,⟨(R u7 Z1149 7),Z5461,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1814 u100 100),(R Z6761 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2663 u116 116),(R Z7288 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z644,(R Z4491 u100 100),Z644,Z644⟩,⟨Z1336,Z5645,Z1336,Z1336⟩,⟨(R u7 Z1984 7),(R Z6851 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R Z7447 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,Z7675,(R u65 Z67 65)⟩,⟨(R u1 Z823 1),(R Z4996 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1545 126),(R Z6014 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2242,Z6976,Z2242,Z2242⟩⟩,⟨⟨(R u71 Z322 71),Z3821,Z7799,(R u71 Z322 71)⟩,⟨Z1028,(R Z5357 u100 100),Z1028,Z1028⟩,⟨(R u65 Z1695 65),Z6638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2504 112),Z7146,(R u112 Z2504 112),(R u112 Z2504 112)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4323 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1202,Z5501,Z1202,Z1202⟩,⟨Z1831,(R (R Z6783 u28 28) u68 68),Z1831,Z1831⟩,⟨(R u117 Z2761 117),Z7325,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z680,Z4535,Z680,Z680⟩,⟨Z1373,(R Z5681 u100 100),Z1373,Z1373⟩,⟨(R u71 Z2019 71),(R Z6868 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z7472 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3449,Z7718,(R Z164 u20 20)⟩,⟨Z883,Z5048,Z883,Z883⟩,⟨Z1581,Z6206,Z1581,Z1581⟩,⟨(R (R Z2321 u61 61) u173 173),Z7010,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩⟩,⟨⟨(R u7 Z339 7),Z4078,(R Z7825 u116 116),(R u7 Z339 7)⟩,⟨Z1077,Z5403,Z1077,Z1077⟩,⟨Z1735,(R Z6722 u68 68),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7168 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4363,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1226 84),(R Z5542 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1899,(R Z6809 u68 68),Z1899,Z1899⟩,⟨(R u117 Z2855 117),Z7364,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4610 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1393,Z5738,Z1393,Z1393⟩,⟨(R u112 Z2064 112),Z6886,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7524 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3303 126),Z7599,(R u1 Z18 1)⟩,⟨Z754,Z4698,Z754,Z754⟩,⟨Z1447,(R Z5802 u107 107),Z1447,Z1447⟩,⟨Z2138,(R Z6922 u28 28),Z2138,Z2138⟩⟩,⟨⟨Z286,Z3546,(R Z7751 u28 28),Z286⟩,⟨Z928,Z5266,Z928,Z928⟩,⟨Z1635,Z6466,Z1635,Z1635⟩,⟨(R u126 Z2393 126),Z7062,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4208 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1127 u118 118),Z5441,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1771,(R (R Z6746 u68 68) u116 116),Z1771,Z1771⟩,⟨(R Z2634 u179 179),Z7262,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z615,Z4459,Z615,Z615⟩,⟨Z1288,(R Z5608 u107 107),Z1288,Z1288⟩,⟨Z1959,(R (R Z6837 u68 68) u116 116),Z1959,Z1959⟩,⟨(R (R Z2927 u116 116) u118 118),Z7416,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z7637,(R u65 Z34 65)⟩,⟨(R u76 Z796 76),(R Z4957 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1496 u125 125),(R Z5962 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2193,Z6950,Z2193,Z2193⟩⟩,⟨⟨(R u7 Z306 7),Z3666,Z7776,(R u7 Z306 7)⟩,⟨(R u84 Z997 84),Z5325,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1656,(R (R Z6562 u28 28) u116 116),Z1656,Z1656⟩,⟨(R u112 Z2488 112),Z7121,(R u112 Z2488 112),(R u112 Z2488 112)⟩⟩,⟨⟨(R Z462 u12 12),Z4294,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1165 71),Z5467,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1819,(R Z6766 u68 68),Z1819,Z1819⟩,⟨Z2668,Z7299,Z2668,Z2668⟩⟩,⟨⟨Z650,(R Z4496 u100 100),Z650,Z650⟩,⟨Z1340,(R Z5658 u100 100),Z1340,Z1340⟩,⟨(R u7 Z1992 7),(R Z6856 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,(R Z7690 u28 28),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z5002,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1554,Z6030,Z1554,Z1554⟩,⟨Z2256,Z6986,Z2256,Z2256⟩⟩,⟨⟨(R u71 Z327 71),Z3854,Z7804,(R u71 Z327 71)⟩,⟨(R Z1048 u53 53),Z5367,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u65 Z1703 65),(R Z6682 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z7152,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z486,Z4332,Z486,Z486⟩,⟨(R u84 Z1209 84),Z5515,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1835,(R Z6787 u68 68),Z1835,Z1835⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7337,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z689,Z4566,Z689,Z689⟩,⟨Z1378,(R Z5696 u100 100),Z1378,Z1378⟩,⟨Z2030,(R (R Z6872 u68 68) u116 116),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7477 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3472,Z7722,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z888 u20 20),Z5200,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1590,Z6270,Z1590,Z1590⟩,⟨Z2334,Z7018,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z343 7),(R Z4088 u107 107),(R Z7830 u116 116),(R u7 Z343 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5410,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1746,(R Z6726 u68 68),Z1746,Z1746⟩,⟨Z2576,Z7181,Z2576,Z2576⟩⟩,⟨⟨(R u76 Z579 76),(R Z4374 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1235,(R Z5557 u107 107),Z1235,Z1235⟩,⟨(R u117 Z1905 117),(R Z6813 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2876 u127 127),Z7372,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4616 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1425 84),Z5745,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 Z2076 112),Z6890,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3121 u116 116),Z7540,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z7613,(R u65 Z22 65)⟩,⟨(R Z779 u12 12),Z4723,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5814 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6926,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩⟩,⟨⟨Z290,Z3609,(R Z7756 u28 28),Z290⟩,⟨(R Z941 u20 20),Z5287,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1640,(R Z6494 u28 28),Z1640,Z1640⟩,⟨(R u63 Z2413 63),Z7073,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4234,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),(R Z5446 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1779,(R Z6751 u68 68),Z1779,Z1779⟩,⟨Z2655,Z7273,Z2655,Z2655⟩⟩,⟨⟨Z625,Z4464,Z625,Z625⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5619 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1968,(R (R Z6843 u28 28) u68 68),Z1968,Z1968⟩,⟨(R u57 Z2940 57),Z7428,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,Z7654,(R u1 Z38 1)⟩,⟨(R u112 Z800 112),Z4963,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u126 Z1530 126),(R Z5982 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2202,(R Z6957 u116 116),Z2202,Z2202⟩⟩,⟨⟨(R u7 Z314 7),Z3691,Z7782,(R u7 Z314 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5340 u100 100),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u1 Z1663 1),Z6602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2495 112),(R Z7131 u28 28),(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨Z472,Z4305,Z472,Z472⟩,⟨(R u71 Z1172 71),(R Z5478 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1823,(R Z6772 u68 68),Z1823,Z1823⟩,⟨Z2674,(R Z7305 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z654,(R Z4506 u100 100),Z654,Z654⟩,⟨Z1361,(R Z5666 u100 100),Z1361,Z1361⟩,⟨(R u7 Z1997 7),(R Z6860 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7459 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3427,Z7699,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),Z5018,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u63 Z1560 63),Z6078,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u76 Z2284 76),(R Z6995 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨(R u71 Z331 71),Z3931,(R Z7810 u116 116),(R u71 Z331 71)⟩,⟨Z1054,Z5380,Z1054,Z1054⟩,⟨Z1713,(R Z6710 u116 116),Z1713,Z1713⟩,⟨(R u121 Z2535 121),(R Z7156 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4345,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1217,(R (R Z5523 u100 100) u107 107),Z1217,Z1217⟩,⟨Z1871,(R (R Z6791 u68 68) u116 116),Z1871,Z1871⟩,⟨(R u63 Z2830 63),(R Z7354 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z696,Z4582,Z696,Z696⟩,⟨Z1385,Z5709,Z1385,Z1385⟩,⟨Z2043,(R (R Z6876 u68 68) u116 116),Z2043,Z2043⟩,⟨(R u121 Z3046 121),Z7495,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3498,(R Z7734 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z895,Z5220,Z895,Z895⟩,⟨(R Z1602 u127 127),Z6326,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2344 u125 125),(R Z7025 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4103,(R Z7844 u116 116),(R u71 Z364 71)⟩,⟨Z1103,Z5423,Z1103,Z1103⟩,⟨Z1758,(R Z6730 u68 68),Z1758,Z1758⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7196,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u76 Z588 76),Z4403,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u57 Z1245 57),Z5579,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1919,(R Z6820 u68 68),Z1919,Z1919⟩,⟨Z2888,Z7379,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z723 7),Z4643,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1429 84),(R Z5759 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2089 57),Z6894,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),Z7548,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3231 63),(R Z7559 u116 116),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4682,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5777,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u121 Z2115 121),(R Z6899 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨Z263,Z3506,(R Z7742 u28 28),Z263⟩,⟨(R u84 Z904 84),(R Z5248 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1614,Z6386,Z1614,Z1614⟩,⟨(R u126 Z2380 126),Z7046,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,⟨Z1110,(R Z5431 u100 100),Z1110,Z1110⟩,⟨Z1763,(R (R Z6738 u28 28) u68 68),Z1763,Z1763⟩,⟨Z2613,Z7221,Z2613,Z2613⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4416,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u121 Z1270 121),(R Z5592 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1937,(R (R Z6827 u68 68) u116 116),Z1937,Z1937⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7386 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3323,Z7620,(R u65 Z27 65)⟩,⟨(R (R Z784 u12 12) u48 48),Z4946,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1478,Z5835,Z1478,Z1478⟩,⟨Z2177,Z6938,Z2177,Z2177⟩⟩,⟨⟨Z295,Z3644,(R Z7763 u28 28),Z295⟩,⟨(R u84 Z947 84),Z5305,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1646,(R Z6526 u116 116),Z1646,Z1646⟩,⟨(R u112 Z2431 112),(R Z7080 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z446,Z4255,Z446,Z446⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1791,(R Z6758 u68 68),Z1791,Z1791⟩,⟨(R Z2660 u116 116),(R Z7281 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z635,(R Z4484 u100 100),Z635,Z635⟩,⟨Z1326,Z5638,Z1326,Z1326⟩,⟨(R Z1976 u118 118),(R Z6848 u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7444 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z7671 u116 116),(R u1 Z44 1)⟩,⟨Z811,Z4989,Z811,Z811⟩,⟨(R u126 Z1541 126),(R Z6002 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2209,Z6970,Z2209,Z2209⟩⟩,⟨⟨(R u71 Z319 71),Z3757,(R Z7792 u116 116),(R u71 Z319 71)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5352 u100 100),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u65 Z1689 65),(R Z6622 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2501 112),Z7139,(R u112 Z2501 112),(R u112 Z2501 112)⟩⟩,⟨⟨(R u76 Z479 76),Z4316,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1191,Z5494,Z1191,Z1191⟩,⟨Z1828,(R Z6780 u68 68),Z1828,Z1828⟩,⟨(R Z2689 u20 20),(R Z7318 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4524,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1368,(R (R Z5675 u100 100) u107 107),Z1368,Z1368⟩,⟨(R u71 Z2013 71),(R Z6865 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z7468,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3445,Z7713,(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,Z5042,Z873,Z873⟩,⟨(R u63 Z1566 63),Z6142,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7002,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 Z336 7),Z4060,Z7819,(R u7 Z336 7)⟩,⟨(R u117 Z1067 117),Z5392,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1724,(R Z6718 u68 68),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z7162,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4358,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1223,(R Z5530 u100 100),Z1223,Z1223⟩,⟨(R Z1894 u53 53),(R (R Z6804 u68 68) u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2848 u53 53),(R (R Z7360 u28 28) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z703,(R Z4599 u107 107),Z703,Z703⟩,⟨Z1390,(R Z5723 u107 107),Z1390,Z1390⟩,⟨(R Z2056 u48 48),(R (R Z6883 u68 68) u116 116),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7513,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7588 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),Z4686,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1438 84),(R Z5790 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2128 121),Z6911,(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨Z270,Z3522,(R Z7748 u28 28),Z270⟩,⟨Z908,(R Z5255 u100 100),Z908,Z908⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6426,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7059,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4196,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1124 u118 118),Z5437,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1767,(R Z6743 u68 68),Z1767,Z1767⟩,⟨Z2623,(R Z7251 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z602,Z4448,Z602,Z602⟩,⟨(R u121 Z1277 121),Z5598,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1951,(R Z6833 u68 68),Z1951,Z1951⟩,⟨Z2924,Z7404,Z2924,Z2924⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,(R Z7628 u116 116),(R u65 Z31 65)⟩,⟨(R u76 Z790 76),Z4953,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1487,Z5866,Z1487,Z1487⟩,⟨Z2186,Z6943,Z2186,Z2186⟩⟩,⟨⟨(R u7 Z302 7),Z3651,Z7771,(R u7 Z302 7)⟩,⟨Z958,Z5321,Z958,Z958⟩,⟨Z1653,(R Z6542 u28 28),Z1653,Z1653⟩,⟨(R u112 Z2485 112),(R Z7105 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z459,Z4274,Z459,Z459⟩,⟨(R u71 Z1158 71),Z5462,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6762 u68 68) u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2664 u116 116),(R Z7290 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z646,(R Z4492 u100 100),Z646,Z646⟩,⟨Z1337,Z5650,Z1337,Z1337⟩,⟨(R u7 Z1986 7),(R Z6852 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z7448 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,(R Z7676 u116 116),(R u65 Z68 65)⟩,⟨(R u1 Z827 1),(R Z4997 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 Z1546 126),(R Z6018 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2244,(R Z6980 u116 116),Z2244,Z2244⟩⟩,⟨⟨(R u71 Z324 71),Z3823,Z7800,(R u71 Z324 71)⟩,⟨Z1044,(R Z5358 u100 100),Z1044,Z1044⟩,⟨(R u65 Z1698 65),Z6642,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2505 112),Z7147,(R u112 Z2505 112),(R u112 Z2505 112)⟩⟩,⟨⟨Z483,(R Z4324 u100 100),Z483,Z483⟩,⟨(R Z1203 u20 20),Z5506,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1832,(R Z6784 u68 68),Z1832,Z1832⟩,⟨(R u117 Z2764 117),Z7326,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z681,Z4548,Z681,Z681⟩,⟨Z1374,(R Z5685 u100 100),Z1374,Z1374⟩,⟨(R u71 Z2021 71),(R Z6869 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z7474,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3469,Z7719,(R (R Z165 u12 12) u20 20)⟩,⟨Z884,Z5049,Z884,Z884⟩,⟨Z1582,(R Z6226 u116 116),Z1582,Z1582⟩,⟨Z2325,(R Z7014 u116 116),Z2325,Z2325⟩⟩,⟨⟨(R u7 Z340 7),Z4082,Z7827,(R u7 Z340 7)⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨Z1738,(R Z6723 u68 68),Z1738,Z1738⟩,⟨Z2560,(R Z7170 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u76 Z575 76),Z4364,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1227 84),Z5543,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u117 Z1900 117),(R Z6810 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2858,Z7367,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z710 7),(R Z4613 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1421,Z5740,Z1421,Z1421⟩,⟨(R u112 Z2070 112),Z6887,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3118 u116 116),(R Z7525 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R u112 Z3304 112) 126),Z7601,(R u65 Z19 65)⟩,⟨Z758,Z4703,Z758,Z758⟩,⟨Z1461,(R Z5804 u107 107),Z1461,Z1461⟩,⟨Z2140,Z6923,Z2140,Z2140⟩⟩,⟨⟨Z287,Z3547,(R (R Z7752 u28 28) u116 116),Z287⟩,⟨Z935,Z5271,Z935,Z935⟩,⟨Z1637,Z6470,Z1637,Z1637⟩,⟨(R u126 Z2394 126),Z7064,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4218 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1128 u118 118),(R Z5443 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1773,(R Z6748 u68 68),Z1773,Z1773⟩,⟨(R Z2635 u179 179),Z7266,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z620,Z4460,Z620,Z620⟩,⟨Z1296,Z5611,Z1296,Z1296⟩,⟨Z1961,(R (R Z6840 u28 28) u68 68),Z1961,Z1961⟩,⟨(R Z2928 u118 118),Z7417,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R Z7641 u116 116),Z35⟩,⟨(R u112 (R u76 Z797 76) 112),Z4958,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R Z1497 u125 125),(R Z5970 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2194,Z6951,Z2194,Z2194⟩⟩,⟨⟨(R u7 Z308 7),Z3668,Z7777,(R u7 Z308 7)⟩,⟨(R u84 Z998 84),(R Z5328 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1657,Z6570,Z1657,Z1657⟩,⟨(R u112 Z2489 112),Z7122,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u76 Z467 76),Z4295,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1167 71),Z5470,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1820,(R Z6768 u68 68),Z1820,Z1820⟩,⟨Z2669,Z7300,Z2669,Z2669⟩⟩,⟨⟨Z651,(R Z4502 u100 100),Z651,Z651⟩,⟨Z1341,(R Z5660 u100 100),Z1341,Z1341⟩,⟨(R u7 Z1993 7),(R Z6857 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7452 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3422,(R Z7691 u28 28),(R Z87 u68 68)⟩,⟨(R u65 Z851 65),Z5006,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1555,(R Z6062 u28 28),Z1555,Z1555⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6990 u116 116),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩⟩,⟨⟨(R u71 Z328 71),Z3866,(R Z7806 u116 116),(R u71 Z328 71)⟩,⟨(R Z1049 u53 53),Z5371,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u65 Z1704 65),Z6686,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z7153,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z491,(R Z4334 u107 107),Z491,Z491⟩,⟨Z1212,Z5516,Z1212,Z1212⟩,⟨Z1836,(R Z6788 u68 68),Z1836,Z1836⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7343 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z692,Z4568,Z692,Z692⟩,⟨Z1379,(R Z5699 u100 100),Z1379,Z1379⟩,⟨Z2033,(R Z6873 u68 68),Z2033,Z2033⟩,⟨(R u57 Z3032 57),Z7478,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3475,(R Z7725 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z891 84),Z5206,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1591,(R Z6286 u116 116),Z1591,Z1591⟩,⟨Z2336,(R Z7020 u116 116),Z2336,Z2336⟩⟩,⟨⟨(R u7 Z344 7),Z4092,Z7833,(R u7 Z344 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5415,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1755,(R Z6727 u68 68),Z1755,Z1755⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7182,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4386 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u57 Z1239 57),Z5560,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u117 Z1909 117),(R Z6814 u68 68),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2878,(R Z7375 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z719 7),Z4628,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u76 Z1426 76),Z5750,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2079 u100 100),(R Z6891 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z3123 u116 116),Z7542,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,Z7614,(R u65 Z23 65)⟩,⟨(R (R Z780 u12 12) u48 48),Z4724,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5823,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6928,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩⟩,⟨⟨Z291,Z3611,(R (R Z7757 u28 28) u116 116),Z291⟩,⟨(R Z942 u20 20),Z5290,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1641,Z6502,Z1641,Z1641⟩,⟨(R u63 Z2418 63),Z7074,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4235,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),(R Z5448 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1782,(R Z6753 u68 68),Z1782,Z1782⟩,⟨Z2656,Z7274,Z2656,Z2656⟩⟩,⟨⟨Z626,(R Z4470 u100 100),Z626,Z626⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5623 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z1971 u118 118),(R (R Z6844 u28 28) u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2941 57),(R Z7432 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,Z7661,(R u1 Z39 1)⟩,⟨(R u76 Z801 76),Z4964,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u126 Z1533 126),(R Z5986 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2204,Z6959,Z2204,Z2204⟩⟩,⟨⟨(R u7 Z315 7),Z3696,Z7784,(R u7 Z315 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5343 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u1 Z1666 1),Z6606,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 Z2497 112),(R Z7133 u28 28),(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨Z473,Z4306,Z473,Z473⟩,⟨(R u71 Z1174 71),(R Z5479 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1824,(R Z6773 u68 68),Z1824,Z1824⟩,⟨Z2677,(R Z7310 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z657,(R Z4507 u100 100),Z657,Z657⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5667 u100 100),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R Z1998 u167 167),(R (R Z6861 u68 68) u116 116),(R Z1998 u167 167),(R Z1998 u167 167)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7461,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3428,Z7701,(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,Z5019,Z859,Z859⟩,⟨(R u63 Z1562 63),Z6082,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z6997 u28 28),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩⟩,⟨⟨(R u71 Z332 71),Z3935,Z7812,(R u71 Z332 71)⟩,⟨(R u117 Z1056 117),(R Z5384 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1715,(R Z6713 u68 68),Z1715,Z1715⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7158,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4347,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1219 84),(R Z5524 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1872,(R Z6798 u68 68),Z1872,Z1872⟩,⟨Z2831,(R Z7355 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z699,Z4583,Z699,Z699⟩,⟨Z1386,Z5711,Z1386,Z1386⟩,⟨(R Z2052 u48 48),(R Z6878 u68 68),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3048 121),Z7503,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3500,(R Z7735 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z897,(R Z5223 u100 100),Z897,Z897⟩,⟨(R Z1603 u127 127),(R Z6342 u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2345 u125 125),(R Z7029 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4110,(R Z7846 u116 116),(R u71 Z368 71)⟩,⟨Z1104,Z5425,Z1104,Z1104⟩,⟨(R Z1759 u100 100),(R Z6731 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7197,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z591 76),Z4404,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u57 Z1248 57),Z5584,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1924,(R Z6822 u68 68),Z1924,Z1924⟩,⟨Z2897,(R Z7381 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z725 7),Z4644,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u76 Z1430 76),Z5762,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2091 57),Z6895,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),(R Z7550 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40488 ok40488)
