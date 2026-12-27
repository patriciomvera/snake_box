import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s27061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918839882200645643) (lf 57349) (lf 57349)) (node (lf 12148056197) (lf 112163608428616) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853827) (lf 909828289194442764) (lf 117111478853827) (lf 117111478853827)) (lf 2040049)) (node (node (lf 352267) (lf 100066027552796) (lf 352267) (lf 352267)) (node (lf 24741830492172) (lf 8634112170965712289876) (lf 24741830492172) (lf 24741830492172)) (node (lf 99739700883462732043010058) (lf 7674755349754201849888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17248952559)) (node (node (lf 12013756563) (lf 8043600170231632674868) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 134702523662358) (lf 12148170899) (lf 12148170899)) (node (lf 1513254010252525640) (lf 7969885249331675054128) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 16577716415)) (node (node (lf 1946370060) (lf 8634031089679745056822) (lf 1946370060) (lf 1946370060)) (node (lf 102816283967642) (lf 1103503968992739416) (lf 102816283967642) (lf 102816283967642)) (lf 122060489244874) (lf 3178801))) (node (node (node (lf 1335429) (lf 1026930672914726923) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 1026930672914841672) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167501956) (lf 7453250300183650320406) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407411765419)) (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 7969849213937586257956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 64877763379250)) (node (node (lf 954862087519223940) (lf 8855337974269622157364) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1499191) (lf 134702523777060) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1071965575314260038) (lf 5839167571) (lf 5839167571)) (lf 3227907)) (node (node (lf 6375858207) (lf 9150449853951027707962) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 7674566185375712411656) (lf 12819325103) (lf 12819325103)) (lf 7181475939) (lf 3342663))) (node (node (node (lf 2483134469) (lf 1106006) (lf 2483134469) (lf 2483134469)) (node (lf 1450121) (lf 8634103157169387765832) (lf 1450121) (lf 1450121)) (node (lf 1035941177416278150) (lf 7453205266386399789082) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15906480301)) (node (node (lf 1302673) (lf 9150422824656682041388) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 9150639028225121796196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 909828290939273254) (lf 130306155323533) (lf 130306155323533)) (lf 2023543)) (node (node (lf 1515681) (lf 125356405981236) (lf 1515681) (lf 1515681)) (node (lf 9076653868811560468630) (lf 1103503965637296166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916741) (lf 7969885260326791331908) (lf 14295916741) (lf 14295916741)) (lf 3211535)) (node (node (lf 158333969637406) (lf 126456320278586) (lf 158333969637406) (lf 158333969637406)) (node (lf 141300197744801) (lf 936849886690279432) (lf 141300197744801) (lf 141300197744801)) (lf 6778798148) (lf 3342687))) (node (node (node (lf 581639) (lf 16643981323) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 8634112166567665778764) (lf 102816082649251) (lf 102816082649251)) (node (lf 110514274869385) (lf 8781559990880253329434) (lf 110514274869385) (lf 110514274869385)) (lf 16175194287)) (node (node (lf 14026940557) (lf 9150539918246993887276) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 1103496267042521096) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731143) (lf 891813892698193962) (lf 7449731143) (lf 7449731143)) (lf 8121139288)) (node (node (lf 85232590957989897410068490) (lf 9150449851752004452406) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 134704671424600) (lf 16711688377) (lf 16711688377)) (lf 1549287205854937160) (lf 3244321)) (node (node (lf 15235080355) (lf 954868679890862144) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 7969930263337716285448) (lf 15235342531) (lf 15235342531)) (lf 16577781959) (lf 1116987274916986924)))) (node (node (node (node (lf 548869) (lf 1116998270033264704) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 8855355999663247949896) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 1071957875780075532) (lf 117111747322053) (lf 117111747322053)) (lf 1925227)) (node (node (lf 1400971) (lf 109961632350236) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 14630469718) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509478091) (lf 828753601907441700) (lf 129206509478091) (lf 129206509478091)) (lf 16175177937)) (node (node (lf 1745043) (lf 7379535397975390371892) (lf 1745043) (lf 1745043)) (node (lf 12550824099) (lf 134702523695130) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 891817192172601406) (lf 114912858317001) (lf 114912858317001)) (lf 140753998954686)) (node (node (lf 10805813389) (lf 1035927976699150390) (lf 10805813389) (lf 10805813389)) (node (lf 35738356244527) (lf 6272523563778688778248) (lf 35738356244527) (lf 35738356244527)) (lf 999919527894007962) (lf 3309873))) (node (node (node (lf 1597575) (lf 1117002668079775816) (lf 1597575) (lf 1597575)) (node (lf 1368229) (lf 119860189937736) (lf 1368229) (lf 1368229)) (node (lf 56630687899719) (lf 909828289865531414) (lf 56630687899719) (lf 56630687899719)) (lf 1071986469458493610)) (node (node (lf 112711552966797) (lf 9150620974244193681436) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 9150666044325327929434) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 7969885242734605287460) (lf 42336231399437) (lf 42336231399437)) (lf 2007219)) (node (node (lf 10256632915856606773254) (lf 8486421107193269551156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 531458844581576742) (lf 1103496268921569316) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14698586323) (lf 1071967774337515594) (lf 14698586323) (lf 14698586323)) (lf 3211529)) (node (node (lf 14966595743) (lf 8043681238323460374586) (lf 14966595743) (lf 14966595743)) (node (lf 7084410014100092207262) (lf 7453223270889304653832) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6913024035) (lf 3178833))) (node (node (node (lf 1122437) (lf 126453166162006) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 9150620998433449492552) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964805) (lf 828755800259641370) (lf 48933166964805) (lf 48933166964805)) (lf 62129856929871)) (node (node (lf 1433739) (lf 7822320301741961707564) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 1103458883646619656) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062963875027697804) (lf 1071957877524906022) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7986798679)) (node (node (lf 12416458889) (lf 136351522422836) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 1103500667370799146) (lf 12953526455) (lf 12953526455)) (node (lf 52232775720983) (lf 8191327255104513048646) (lf 52232775720983) (lf 52232775720983)) (lf 3326223)) (node (node (lf 12953329821) (lf 9150620990736868098106) (lf 12953329821) (lf 12953329821)) (node (lf 1153027619828400288) (lf 7453340364479616499720) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15369789637) (lf 3187075))) (node (node (node (lf 1630343) (lf 1117018061242564708) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 14227783764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 828755800662294560) (lf 14564270279) (lf 14564270279)) (lf 16040943823)) (node (node (lf 11879587985) (lf 9150566939844758159404) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 1103469879031496716) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966989007) (lf 7453340383171314171946) (lf 14966989007) (lf 14966989007)) (lf 9445854497302812229816)) (node (node (lf 120407060603027) (lf 8043681236124437119030) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 1103490773108179006) (lf 34638576050203) (lf 34638576050203)) (lf 16711885001) (lf 3227941)) (node (node (lf 1351717) (lf 12885606464) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7453178237092054122508) (lf 1613893) (lf 1613893)) (lf 15504023753) (lf 12080021515)))) (node (node (node (node (lf 548875) (lf 954873077803057163) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 116561655005256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 828747003898052630) (lf 117111747289221) (lf 117111747289221)) (lf 60480320782378)) (node (node (lf 42334217805837) (lf 9150485866255372320796) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 15704342614) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 120410416439491) (lf 828759099465662500) (lf 120410416439491) (lf 120410416439491)) (lf 141303419117745)) (node (node (lf 1482909) (lf 105565196386356) (lf 1482909) (lf 1482909)) (node (lf 3557179428) (lf 1103478676466827296) (lf 3557179428) (lf 3557179428)) (node (lf 132505178579089) (lf 909834889216999492) (lf 132505178579089) (lf 132505178579089)) (lf 2105585)) (node (node (lf 2214846487) (lf 131953610063926) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405495) (lf 7305586267904576503816) (lf 106115691405495) (lf 106115691405495)) (lf 12913148743045081579550) (lf 3195205))) (node (node (node (lf 1335443) (lf 1053954470104891403) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 8855419050058031251528) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 7453340372176197894166) (lf 56630687948871) (lf 56630687948871)) (lf 15906726117)) (node (node (lf 7527046286980976582794) (lf 98967589650476) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 136354743648356) (lf 12819243183) (lf 12819243183)) (node (lf 42336164282380) (lf 7969930278730879074340) (lf 42336164282380) (lf 42336164282380)) (lf 1859795)) (node (node (lf 819742003734659206) (lf 8486457135990288580660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 1103478676869480486) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 1071975470918910040) (lf 14698569875) (lf 14698569875)) (lf 3326217)) (node (node (lf 12819095703) (lf 8633977048683239768122) (lf 12819095703) (lf 12819095703)) (node (lf 4362584096) (lf 6494019600652427411464) (lf 4362584096) (lf 4362584096)) (lf 15369789603) (lf 3342673))) (node (node (node (lf 13221601413) (lf 15301959780) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 116561923440716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 909828290133966874) (lf 48933166964745) (lf 48933166964745)) (lf 61030076833871)) (node (node (lf 1695879) (lf 8412616112101741101100) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 1103473177297993736) (lf 11879702701) (lf 11879702701)) (node (lf 5436465227) (lf 7453376409769309945894) (lf 5436465227) (lf 5436465227)) (lf 16712130791)) (node (node (lf 1269787) (lf 8634112153373526245428) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 1103490772168654896) (lf 16711622839) (lf 16711622839)) (lf 65426780905495) (lf 3293463)) (node (node (lf 2617548835) (lf 8043681241621995257920) (lf 2617548835) (lf 2617548835)) (node (lf 6644342851) (lf 7969876220142187741192) (lf 6644342851) (lf 6644342851)) (lf 1892455) (lf 900805696441352220))) (node (node (node (lf 1188989884648439812) (lf 1117024658312331376) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8633913991695749628042) (lf 125358553464916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490495625) (lf 891813892027105312) (lf 13490495625) (lf 13490495625)) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 134702523580428) (lf 3959857203) (lf 3959857203)) (node (lf 16040714443) (lf 891813893100847152) (lf 16040714443) (lf 16040714443)) (lf 17181868268)) (node (node (lf 6862900449933387776138) (lf 8633977046484216512566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32438948806682) (lf 1103500669115629636) (lf 32438948806682) (lf 32438948806682)) (lf 50033349713947) (lf 3260711)) (node (node (lf 10773348927598900822020) (lf 128655746220096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 828753600296828940) (lf 55530505183301) (lf 55530505183301)) (lf 16711999689) (lf 12214919222)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362635) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 8855392028460266979400) (lf 12282290339) (lf 12282290339)) (node (lf 7822338331541218279556) (lf 7453223278585886048278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407546245291)) (node (node (lf 9887797121271134789642) (lf 10469687324) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1433647) (lf 1117021358502264918) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 936849888569327652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974899)) (node (node (lf 1745077) (lf 8043681235024925491252) (lf 1745077) (lf 1745077)) (node (lf 434212) (lf 1103492970118201376) (lf 434212) (lf 434212)) (node (lf 1080978823360118928) (lf 909835988728627270) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17248952513)) (node (node (lf 4228112411) (lf 9150620988537844842550) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 7453178234893030866952) (lf 12953575599) (lf 12953575599)) (lf 14967070879) (lf 3211591))) (node (node (node (lf 1089541) (lf 14228217940) (lf 1089541) (lf 1089541)) (node (lf 1515685) (lf 128656283091016) (lf 1515685) (lf 1515685)) (node (lf 113812943986883) (lf 7969885235038023893014) (lf 113812943986883) (lf 113812943986883)) (lf 16175177933)) (node (node (lf 647215) (lf 7822239236948668891180) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 7453277330577507614758) (lf 112713566560397) (lf 112713566560397)) (lf 2040053)) (node (node (lf 1777815) (lf 12080300084) (lf 1777815) (lf 1777815)) (node (lf 9076653869361651925158) (lf 1103490771497566246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5906276434) (lf 7674755366246876266558) (lf 5906276434) (lf 5906276434)) (lf 3260685)) (node (node (lf 35736342749213) (lf 116560715481146) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691389105) (lf 855785093397463048) (lf 106115691389105) (lf 106115691389105)) (lf 15772442819) (lf 3162463))) (node (node (node (lf 1105927) (lf 15704342539) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 9150566957436944203852) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852041) (lf 7453367395972985421850) (lf 48933703852041) (lf 48933703852041)) (lf 132507192090831)) (node (node (lf 7600842271574581133446) (lf 9150485875051465343020) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 1103486371437723656) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 7969903258232626429990) (lf 5302214727) (lf 5302214727)) (lf 16577781943)) (node (node (lf 50031738707987) (lf 9150422830154240180278) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515701) (lf 134703329247300) (lf 1515701) (lf 1515701)) (lf 48934106603593) (lf 3277083)) (node (node (lf 12013838499) (lf 8633977051981774651456) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 7674755336560062316552) (lf 14161584323) (lf 14161584323)) (lf 531481387455791142) (lf 1026915279751708683))) (node (node (node (lf 13490069641) (lf 8486313007608072929308) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 136353669906516) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270217) (lf 7453340377673756033056) (lf 14564270217) (lf 14564270217)) (lf 7584202800)) (node (node (lf 1466515) (lf 9150638997438796218412) (lf 1466515) (lf 1466515)) (node (lf 3691405347) (lf 1103500665357533196) (lf 3691405347) (lf 3691405347)) (node (lf 1712209) (lf 7453340386469849055280) (lf 1712209) (lf 1712209)) (lf 17248936127)) (node (node (lf 1286173) (lf 8412634131997808754742) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 1103496271471706186) (lf 102816351084699) (lf 102816351084699)) (lf 50033282596890) (lf 3195179)) (node (node (lf 125905692565667) (lf 9150639008433912496192) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021381) (lf 828759097855049740) (lf 55531042021381) (lf 55531042021381)) (lf 1974501) (lf 1026922976333217803))))) (node (node (node (node (node (lf 90117) (lf 12886007872) (lf 90117) (lf 90117)) (node (lf 15369412773) (lf 8412634141893413404744) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289283) (lf 936849886958714892) (lf 117111747289283) (lf 117111747289283)) (lf 1974473)) (node (node (lf 614411) (lf 105563585773596) (lf 614411) (lf 614411)) (node (lf 26391299260428) (lf 9150621005030519259220) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291179273090748661770) (lf 8191264183819008819232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194321)) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1103486372377247766) (lf 12550856883) (lf 12550856883)) (node (lf 12396716465226540220488) (lf 7674755358550294872112) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16040845503)) (node (node (lf 10805813403) (lf 8855392018564662329398) (lf 10805813403) (lf 10805813403)) (node (lf 855786745484361882) (lf 1103512765085892696) (lf 855786745484361882) (lf 855786745484361882)) (lf 122060489244826) (lf 3211569))) (node (node (node (lf 1597573) (lf 1035937874518523976) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1035937872303800392) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 7453277321781414592534) (lf 1630279) (lf 1630279)) (lf 129207851638955)) (node (node (lf 95118293049477) (lf 8486529180390187106332) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 9150612001129799385178) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 7453367401470543560740) (lf 1679437) (lf 1679437)) (lf 2023669)) (node (node (lf 1237015) (lf 9150485879449511854132) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 1103486373316771876) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 936859785516154954) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 10805829787) (lf 7527172404258653405242) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 7969714090555602108424) (lf 12819325087) (lf 12819325087)) (lf 6778806339) (lf 3162443))) (node (node (node (lf 4630618117) (lf 1138774) (lf 4630618117) (lf 4630618117)) (node (lf 1515657) (lf 8855464086054305038408) (lf 1515657) (lf 1515657)) (node (lf 1035941177349128326) (lf 7453223280784909303834) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8855504637150434525356)) (node (node (lf 1433745) (lf 7379562415175108132908) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 9150666049822886068324) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 936849888703545382) (lf 130305886822541) (lf 130305886822541)) (lf 8121147495)) (node (node (lf 1777825) (lf 126455917625396) (lf 1777825) (lf 1777825)) (node (lf 106115288719541) (lf 1103512761730449446) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368581) (lf 7969930296323065118788) (lf 14564368581) (lf 14564368581)) (lf 3244303)) (node (node (lf 10805829789) (lf 128655343566906) (lf 10805829789) (lf 10805829789)) (node (lf 869299194036617376) (lf 972878683709308936) (lf 869299194036617376) (lf 869299194036617376)) (lf 6778798116) (lf 3162479))) (node (node (node (lf 1122439) (lf 16644137080) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 9150639015030982262860) (lf 129204361715875) (lf 129204361715875)) (node (lf 119311039013063) (lf 7453223284083444187168) (lf 119311039013063) (lf 119311039013063)) (lf 16040943847)) (node (node (lf 10805715081) (lf 11543429164) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 1103500665089097736) (lf 12953460881) (lf 12953460881)) (node (lf 7449862223) (lf 909828291207708714) (lf 7449862223) (lf 7449862223)) (lf 991320)) (node (node (lf 102815008792731) (lf 7527172402059630149686) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 134705074077790) (lf 16711688377) (lf 16711688377)) (lf 12691900403601495457864) (lf 3277089)) (node (node (lf 12013887651) (lf 116561118134336) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 828744804203675660) (lf 14161633475) (lf 14161633475)) (lf 15503777959) (lf 954862086109429812)))) (node (node (node (node (lf 548871) (lf 918844284206678088) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 9150503904843137646664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 7453340366678639755276) (lf 125907840344261) (lf 125907840344261)) (lf 61030076604459)) (node (node (lf 1663115) (lf 8412616103305648078876) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1117012562409111638) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221763) (lf 7453232293481722200100) (lf 120410282221763) (lf 120410282221763)) (lf 132507057660081)) (node (node (lf 12147990675) (lf 102266661453876) (lf 12147990675) (lf 12147990675)) (node (lf 12550824083) (lf 1103486372645683226) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 909831590682116158) (lf 132505178595533) (lf 132505178595533)) (lf 140753462083774)) (node (node (lf 87971467575436) (lf 119858981978166) (lf 87971467575436) (lf 87971467575436)) (node (lf 34638576148511) (lf 6493884492663606050824) (lf 34638576148511) (lf 34638576148511)) (lf 1826911) (lf 3211583))) (node (node (node (lf 1204363) (lf 13691347020) (lf 1204363) (lf 1204363)) (node (lf 1450151) (lf 8412697192288196706376) (lf 1450151) (lf 1450151)) (node (lf 47834057990211) (lf 936849887629803542) (lf 47834057990211) (lf 47834057990211)) (lf 1062978719843958954)) (node (node (lf 6346382602072256233604) (lf 9150638988642703196188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 7674755351953225105444) (lf 44535388872717) (lf 44535388872717)) (lf 2023651)) (node (node (lf 10256777031044682629126) (lf 9150503893848021368884) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 531458844581576726) (lf 1103500666968145956) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14295916739) (lf 972891881070067792) (lf 14295916739) (lf 14295916739)) (lf 3227913)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 828753600028393480) (lf 1581121) (lf 1581121)) (lf 15504023779) (lf 3211601))) (node (node (node (lf 13221568645) (lf 136348770959446) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 8855491107652069310536) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 7453250302382673575962) (lf 40136939708425) (lf 40136939708425)) (lf 62129856929839)) (node (node (lf 1695883) (lf 900814489246040108) (lf 1695883) (lf 1695883)) (node (lf 1369129474381430828) (lf 1103464381204840456) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062962225558880396) (lf 7453340380972290916390) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986798647)) (node (node (lf 14563942537) (lf 8486529193584326639668) (lf 14563942537) (lf 14563942537)) (node (lf 12953526455) (lf 134702523875376) (lf 12953526455) (lf 12953526455)) (node (lf 48934106488855) (lf 8781623065464292442182) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 12953329809) (lf 9150666026733141884986) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 7305793433487435923464) (lf 1597507) (lf 1597507)) (lf 125909316706469) (lf 3219847))) (node (node (node (lf 1122313) (lf 1117019160754192486) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 1053958868151484500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512009) (lf 7453250305681208459296) (lf 13490512009) (lf 13490512009)) (lf 16040943791)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 1103472078054785036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040730831) (lf 7969849217236121141290) (lf 16040730831) (lf 16040730831)) (lf 2105589)) (node (node (lf 120409073885339) (lf 109963377180726) (lf 120409073885339) (lf 120409073885339)) (node (lf 32439015923739) (lf 1103492972131467326) (lf 32439015923739) (lf 32439015923739)) (lf 136354006204616) (lf 3162407)) (node (node (lf 55528894341157) (lf 1053947873035206720) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336097181763) (lf 7453205258689818394636) (lf 42336097181763) (lf 42336097181763)) (lf 1892581) (lf 1116991672695062580)))) (node (node (node (node (lf 286739) (lf 954873081494143048) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 8412670170690432434248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311429) (lf 7453178242589612261398) (lf 125907840311429) (lf 125907840311429)) (lf 58830449360938)) (node (node (lf 9887652997285959254020) (lf 8486421093999130017820) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062946280693907596) (lf 16107044950) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 129206509461699) (lf 7453277329477995986980) (lf 129206509461699) (lf 129206509461699)) (lf 9445818464107209818288)) (node (node (lf 1745053) (lf 9150449850652492824628) (lf 1745053) (lf 1745053)) (node (lf 3557179428) (lf 134702523744288) (lf 3557179428) (lf 3557179428)) (node (lf 1080978823360118984) (lf 936856486981271620) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2105537)) (node (node (lf 4228128799) (lf 136351656640566) (lf 4228128799) (lf 4228128799)) (node (lf 12953575611) (lf 7453160220494521352200) (lf 12953575611) (lf 12953575611)) (lf 1576312102422429726) (lf 3227973))) (node (node (node (lf 1597587) (lf 1080976068271767563) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 9150566955237920948296) (lf 11879620745) (lf 11879620745)) (node (lf 98530627489893313900199942) (lf 7453367393773962166294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726093)) (node (node (lf 7527046286980775231620) (lf 8486313016404165951532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 128658296356966) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082885) (lf 828755801064947750) (lf 114912724082885) (lf 114912724082885)) (lf 1859763)) (node (node (lf 1319063) (lf 8634031088580233429044) (lf 1319063) (lf 1319063)) (node (lf 105015642742935) (lf 134702523793446) (lf 105015642742935) (lf 105015642742935)) (node (lf 981901281160872082) (lf 7453367415764194721854) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178765)) (node (node (lf 14966579351) (lf 8855337977568157040698) (lf 14966579351) (lf 14966579351)) (node (lf 35738289045536) (lf 7453250292487068925960) (lf 35738289045536) (lf 35738289045536)) (lf 15772475619) (lf 3178841))) (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (node (lf 90068884532267570048622602) (lf 9150539935839179931724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852101) (lf 936849887898239002) (lf 48933703852101) (lf 48933703852101)) (lf 13503521126143666798638)) (node (node (lf 1433759) (lf 8486403088396713525292) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 1103475376321282056) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465223) (lf 7674737338654227218470) (lf 5436465223) (lf 5436465223)) (lf 16712130743)) (node (node (lf 50031738724379) (lf 9150620987438333214772) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 1103496269726875696) (lf 12953526453) (lf 12953526453)) (lf 4353854988144777773126) (lf 3326231)) (node (node (lf 2885984291) (lf 109964048269376) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 7453376393276635529224) (lf 5033746499) (lf 5033746499)) (lf 61029808136231) (lf 10470088732))) (node (node (node (lf 145140366778374) (lf 8486276978811053899804) (lf 145140366778374) (lf 145140366778374)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 909828290536620064) (lf 14564335817) (lf 14564335817)) (lf 1974385)) (node (node (lf 1812127763) (lf 9150611975841031946284) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 1103486371706159116) (lf 3557187619) (lf 3557187619)) (node (lf 14966972615) (lf 909828291610361904) (lf 14966972615) (lf 14966972615)) (lf 17249001695)) (node (node (lf 8043492070650799079562) (lf 8855337975369133785142) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 1103512763743715396) (lf 105015911276715) (lf 105015911276715)) (lf 51683154083914) (lf 3309863)) (node (node (lf 11611185315) (lf 136352327729216) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 7453232280287582666764) (lf 55531042054213) (lf 55531042054213)) (lf 2040039) (lf 12214951990)))) (node (node (node (node (lf 1106053) (lf 13422911560) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 9150539933640156676168) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 828753600967917590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307900137643)) (node (node (lf 112709673787525) (lf 125354795368476) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719403) (lf 1117024657037197398) (lf 3288719403) (lf 3288719403)) (node (lf 8634004080183119200394) (lf 972878685588357156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 811091)) (node (node (lf 12147990661) (lf 109963242962996) (lf 12147990661) (lf 12147990661)) (node (lf 12148170917) (lf 1103473179177041956) (lf 12148170917) (lf 12148170917)) (node (lf 1080978823360086160) (lf 936857586492899398) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3162371)) (node (node (lf 6375596059) (lf 9150639002936354357302) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 828750301493461000) (lf 12953575583) (lf 12953575583)) (lf 122610177917086) (lf 3227975))) (node (node (node (lf 872488965) (lf 1026937272601968724) (lf 872488965) (lf 872488965)) (node (lf 1351817) (lf 131954818023496) (lf 1351817) (lf 1351817)) (node (lf 927851487757353094) (lf 7969903249436533407766) (lf 927851487757353094) (lf 927851487757353094)) (lf 16175177901)) (node (node (lf 9961593105864873558022) (lf 100067101294636) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871693) (lf 855785095410728998) (lf 130305886871693) (lf 130305886871693)) (lf 2007269)) (node (node (lf 14563860617) (lf 1116991671688151092) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651925142) (lf 1103492970520854566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704925252) (lf 8191264200311683235902) (lf 5704925252) (lf 5704925252)) (lf 3293453)) (node (node (lf 1297071879269629980) (lf 9150539925943575281722) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115691389089) (lf 882806691161735176) (lf 106115691389089) (lf 106115691389089)) (lf 15772442787) (lf 3244383))) (node (node (node (lf 73735) (lf 16107233392) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 125358016593996) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614661) (lf 7674755346455666966554) (lf 114912455614661) (lf 114912455614661)) (lf 132507192090799)) (node (node (lf 9731940489) (lf 9150503889449974857772) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1103489669972656136) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 7969930279830390702118) (lf 6375989323) (lf 6375989323)) (lf 2039929)) (node (node (lf 85231410240267290920763402) (lf 7379562420672666271798) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 134703463465030) (lf 16711622837) (lf 16711622837)) (lf 66526426882133) (lf 3326235)) (node (node (lf 15235063971) (lf 8855337980866691924032) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 7969903241739952013320) (lf 15235326147) (lf 15235326147)) (lf 15504007367) (lf 1035922481624170540))) (node (node (node (lf 1646729) (lf 9150395794262824747036) (lf 1646729) (lf 1646729)) (node (lf 26941055082509) (lf 8486529211176512684116) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 7453376406470775062560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129789599792)) (node (node (lf 1728659) (lf 7379517383576880857140) (lf 1728659) (lf 1728659)) (node (lf 12282405043) (lf 1103469879702585366) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 7969849220534656024624) (lf 62127843434573) (lf 62127843434573)) (lf 17248805055)) (node (node (lf 18143888236557) (lf 9150503894947532996662) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 1103500669518282826) (lf 104466155454634) (lf 104466155454634)) (lf 122610245066955) (lf 3244331)) (node (node (lf 12148121765) (lf 7822338331533634011208) (lf 12148121765) (lf 12148121765)) (node (lf 97926090784102505085681668) (lf 7453277316283856453644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2040037) (lf 1116994970222804999))))) (node (node (node (node (node (lf 155653) (lf 12885426187) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 8486421118188385828936) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311491) (lf 972878683977744396) (lf 125907840311491) (lf 125907840311491)) (lf 2040009)) (node (node (lf 1155211) (lf 7527172387765978988572) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 9150639019429028773972) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 8781559994178788212768) (lf 113813212455107) (lf 113813212455107)) (lf 16175194289)) (node (node (lf 1286291) (lf 8633895980591412068404) (lf 1286291) (lf 1286291)) (node (lf 12282388643) (lf 1103492969447112726) (lf 12282388643) (lf 12282388643)) (node (lf 1513271052884099148) (lf 7969930285327948841008) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 140753999085790)) (node (node (lf 88521223397517) (lf 9150539923744552026166) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1103512765488545886) (lf 1564735) (lf 1564735)) (lf 122060489179290) (lf 3244337))) (node (node (node (lf 1204359) (lf 1080973871060746312) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1080973869248593992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435608825923) (lf 882806692101259286) (lf 43435608825923) (lf 43435608825923)) (lf 1071986469458690250)) (node (node (lf 112710479093893) (lf 9150611967044938924060) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 9150621008329054142554) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 7453376408669798318116) (lf 44535388921925) (lf 44535388921925)) (lf 2007267)) (node (node (lf 47832446984211) (lf 112162266251316) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 1103489671851704356) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 972888582535184458) (lf 6107619411) (lf 6107619411)) (lf 3350935)) (node (node (lf 10805829783) (lf 7822320309438543102010) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 6272631650169745866760) (lf 12819292335) (lf 12819292335)) (lf 7181492323) (lf 3195211))) (node (node (node (lf 4630814725) (lf 125353654517846) (lf 4630814725) (lf 4630814725)) (node (lf 828759099600830600) (lf 9150611991234194735176) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1646665) (lf 828753601236353050) (lf 1646665) (lf 1646665)) (lf 1957999)) (node (node (lf 1695889) (lf 9150449846254446313516) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 9150639029324633423974) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062963875027697860) (lf 972878685722574886) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121147479)) (node (node (lf 1777801) (lf 128654940913716) (lf 1777801) (lf 1777801)) (node (lf 12416639157) (lf 1103478677137915946) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109380) (lf 7674755370644922777670) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260687)) (node (node (lf 12953329823) (lf 136351925076026) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231119024) (lf 999900281473581064) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 55531914428452) (lf 3285391))) (node (node (node (lf 1237127) (lf 1053967664244621323) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 9150666036628746534988) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399367) (lf 828753601639006240) (lf 14027399367) (lf 14027399367)) (lf 131407411994831)) (node (node (lf 11879456905) (lf 1116987273641639980) (lf 11879456905) (lf 11879456905)) (node (lf 16174817457) (lf 1103503963624030216) (lf 16174817457) (lf 16174817457)) (node (lf 14027448523) (lf 999900283755282474) (lf 14027448523) (lf 14027448523)) (lf 17249018073)) (node (node (lf 120407194837147) (lf 7822320307239519846454) (lf 120407194837147) (lf 120407194837147)) (node (lf 2039993) (lf 134706147819630) (lf 2039993) (lf 2039993)) (lf 14564368585) (lf 3326241)) (node (node (lf 15235113123) (lf 8486457142587358347328) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 7453160222693544607756) (lf 15235375299) (lf 15235375299)) (lf 9076870067985174806694) (lf 98965106901044)))) (node (node (node (node (lf 155659) (lf 954873077803057159) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 954873077937373256) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7453367388276404027404) (lf 112713432342661) (lf 112713432342661)) (lf 60480320979018)) (node (node (lf 1155085) (lf 8486403079600620503068) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 15301640278) (lf 130303739076749) (lf 130303739076749)) (node (lf 129206375243971) (lf 828755800930730020) (lf 129206375243971) (lf 129206375243971)) (lf 17248952529)) (node (node (lf 14295474323) (lf 9150422829054728552500) (lf 14295474323) (lf 14295474323)) (node (lf 6863008549520194945170) (lf 1103472079396962336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579145) (lf 1071961177267748926) (lf 132505178579145) (lf 132505178579145)) (lf 135255903944894)) (node (node (lf 1302559) (lf 125356540198966) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935505438) (lf 7453115184498247565320) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 52232909938767) (lf 3350935))) (node (node (node (lf 1335435) (lf 1026932874287022156) (lf 1335435) (lf 1335435)) (node (lf 1515687) (lf 8486484168583169130568) (lf 1515687) (lf 1515687)) (node (lf 56630151012419) (lf 972878684648833046) (lf 56630151012419) (lf 56630151012419)) (lf 1071985919098699946)) (node (node (lf 7526974222789667537028) (lf 9150666010240467468316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 128658162139236) (lf 7449600047) (lf 7449600047)) (node (lf 43985633099844) (lf 7969903257133114802212) (lf 43985633099844) (lf 43985633099844)) (lf 2023635)) (node (node (lf 10256777044239291965446) (lf 116560312827956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091735) (lf 1103503965503078436) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 999913478834339920) (lf 14295916691) (lf 14295916691)) (lf 3260681)) (node (node (lf 12819095707) (lf 8412616119798322495546) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 7305658325498614562824) (lf 35738356162593) (lf 35738356162593)) (lf 15772459235) (lf 3244369))) (node (node (node (lf 1155205) (lf 15301927012) (lf 1155205) (lf 1155205)) (node (lf 58827831861283) (lf 9150639012831959007304) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933703852103) (lf 7453277323980437848090) (lf 48933703852103) (lf 48933703852103)) (lf 62129856897103)) (node (node (lf 1302663) (lf 8043681230626878980140) (lf 1302663) (lf 1302663)) (node (lf 1369155862660497452) (lf 1103469878763061256) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1062963875027648652) (lf 7453367402570055188518) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7986667575)) (node (node (lf 14564139169) (lf 8634103146174271488052) (lf 14564139169) (lf 14564139169)) (node (lf 1515703) (lf 1103486374122078256) (lf 1515703) (lf 1515703)) (node (lf 47834326425623) (lf 8781587038866296668234) (lf 47834326425623) (lf 47834326425623)) (lf 3227927)) (node (node (lf 864779649745649808) (lf 7527172407557188288576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4765294659) (lf 7453367386077380771848) (lf 4765294659) (lf 4765294659)) (lf 15369543845) (lf 9060401163))) (node (node (node (lf 145136138895364) (lf 1080992560946429963) (lf 145136138895364) (lf 145136138895364)) (node (lf 8633913991695816810634) (lf 1117009263874195540) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027399365) (lf 7453277327278972731424) (lf 14027399365) (lf 14027399365)) (lf 16040911055)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1103473177566429196) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 7453376411968333201450) (lf 13893198023) (lf 13893198023)) (lf 2105581)) (node (node (lf 120409073901723) (lf 8412616117599299239990) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820293674) (lf 1103512763341062206) (lf 34088820293674) (lf 34088820293674)) (lf 1794139) (lf 3211559)) (node (node (lf 10773132750418740527108) (lf 119859653066816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505150531) (lf 828752500785184780) (lf 55530505150531) (lf 55530505150531)) (lf 16712081639) (lf 1116991672963498036)))) (node (node (node (node (lf 548883) (lf 109960223178824) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 8486457146985404858440) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 828750302432985110) (lf 125908377182341) (lf 125908377182341)) (lf 495454789460115498)) (node (node (lf 9887797112474035109892) (lf 9150503880653881835548) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1062944631225090188) (lf 16643981398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129207314800843) (lf 891813892295540772) (lf 129207314800843) (lf 129207314800843)) (lf 974947)) (node (node (lf 1482885) (lf 7527172400960118521908) (lf 1482885) (lf 1482885)) (node (lf 434226) (lf 1103486373048336416) (lf 434226) (lf 434226)) (node (lf 941365585509941392) (lf 972885284000301124) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249018097)) (node (node (lf 6375612447) (lf 8486529194683838267446) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 7969669054559328321544) (lf 106115691372703) (lf 106115691372703)) (lf 1576312102153994270) (lf 3342661))) (node (node (node (lf 1597603) (lf 1117004867103031372) (lf 1597603) (lf 1597603)) (node (lf 1450149) (lf 125357748158536) (lf 1450149) (lf 1450149)) (node (lf 98531217785703672605851654) (lf 7453376400973216923670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726061)) (node (node (lf 385055) (lf 9150395803058917769260) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 131956831289446) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323595) (lf 7453250308979743342630) (lf 130306155323595) (lf 130306155323595)) (lf 1728691)) (node (node (lf 1237129) (lf 8855392017465150701620) (lf 1237129) (lf 1237129)) (node (lf 135802505322647) (lf 1103486373450989606) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 7453376422963449479230) (lf 1744981) (lf 1744981)) (lf 3195149)) (node (node (lf 14966841503) (lf 9150485882748046737466) (lf 14966841503) (lf 14966841503)) (node (lf 35738289045536) (lf 7453277314084833198088) (lf 35738289045536) (lf 35738289045536)) (lf 15504007363) (lf 3277145))) (node (node (node (lf 1613957) (lf 15435874315) (lf 1613957) (lf 1613957)) (node (lf 90068884532267569981440010) (lf 13690912844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 999900282681540634) (lf 44535120437257) (lf 44535120437257)) (lf 132507192090855)) (node (node (lf 1695903) (lf 8633977040986658373676) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 1103478674856214536) (lf 12953460911) (lf 12953460911)) (node (lf 6376005711) (lf 7969885243834116915238) (lf 6376005711) (lf 6376005711)) (lf 2023655)) (node (node (lf 32437673615379) (lf 9150639001836842729524) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526453) (lf 1103500667773452336) (lf 12953526453) (lf 12953526453)) (lf 4353854988144777773078) (lf 3162395)) (node (node (lf 2886000675) (lf 8412616123096857378880) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 7674737322161552801800) (lf 13356277955) (lf 13356277955)) (lf 531485236082262086) (lf 918828887084204043))) (node (node (node (lf 1122437) (lf 9150359765465805717532) (lf 1122437) (lf 1122437)) (node (lf 26941055131685) (lf 128657088397396) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 936849888300892192) (lf 119311039013001) (lf 119311039013001)) (lf 62129856716849)) (node (node (lf 1237139) (lf 8634112148975479734316) (lf 1237139) (lf 1237139)) (node (lf 3557187603) (lf 1103489670241091596) (lf 3557187603) (lf 3557187603)) (node (lf 16040714439) (lf 972878686393663536) (lf 16040714439) (lf 16040714439)) (lf 17249001663)) (node (node (lf 8043618172539944263818) (lf 9150485880549023481910) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 1103500669249847366) (lf 105015911276699) (lf 105015911276699)) (lf 51683154083866) (lf 3326247)) (node (node (lf 12148056227) (lf 8486529200181396406336) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 828755799320117260) (lf 55531042086981) (lf 55531042086981)) (lf 1892553) (lf 1116992772475125814)))) (node (node (node (node (lf 1138821) (lf 1026930672914726919) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 981894675970048072) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 7453232285785140805654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407411962059)) (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478226456714) (lf 1071957877390688292) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 811059)) (node (node (lf 14295474309) (lf 8412616116499787612212) (lf 14295474309) (lf 14295474309)) (node (lf 12416622757) (lf 1103475378200330276) (lf 12416622757) (lf 12416622757)) (node (lf 1080978823225868432) (lf 972886383511928902) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3187075)) (node (node (lf 4228112407) (lf 9150666024534118629430) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 7305631303900850290696) (lf 105015911309487) (lf 105015911309487)) (lf 1859683) (lf 3260743))) (node (node (node (lf 2483101701) (lf 1035944471856726100) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 136352864600136) (lf 12416589961) (lf 12416589961)) (node (lf 8486430125394151096454) (lf 7969930271034297679894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906676941)) (node (node (lf 1187979) (lf 9150404810258172526636) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 882806693175001126) (lf 130306155323589) (lf 130306155323589)) (lf 2007253)) (node (node (lf 14564139159) (lf 119858847760436) (lf 14564139159) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 1103496269055787046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5906276420) (lf 7453376426261984362564) (lf 5906276420) (lf 5906276420)) (lf 3326221)) (node (node (lf 158331889238044) (lf 12482953274) (lf 158331889238044) (lf 158331889238044)) (node (lf 141300197744825) (lf 891813890416492552) (lf 141300197744825) (lf 141300197744825)) (lf 8634112179769926238370) (lf 3277151))) (node (node (node (lf 188423) (lf 16643981319) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 136353133035596) (lf 129204227498147) (lf 129204227498147)) (node (lf 119310502125765) (lf 7969903251635556663322) (lf 119310502125765) (lf 119310502125765)) (lf 16175194343)) (node (node (lf 10805715085) (lf 116559775957036) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 1103490769484300296) (lf 16174686381) (lf 16174686381)) (node (lf 7449731147) (lf 828759099868315690) (lf 7449731147) (lf 7449731147)) (lf 8121139288)) (node (node (lf 85232590831888008332066826) (lf 7822284278442500816950) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 134703731900490) (lf 16711622837) (lf 16711622837)) (lf 66526426882121) (lf 3178785)) (node (node (lf 11476983971) (lf 9150485886046581620800) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8191264170624869285896) (lf 13624729795) (lf 13624729795)) (lf 16577847527) (lf 1053936877918584843))) (node (node (node (lf 106507) (lf 7379517370382741323804) (lf 106507) (lf 106507)) (node (lf 26391299309604) (lf 8634103163766457532500) (lf 26391299309604) (lf 26391299309604)) (node (lf 1663051) (lf 7674737335355692335136) (lf 1663051) (lf 1663051)) (lf 7583957040)) (node (node (lf 10403111059) (lf 7527091336166825705524) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 1103472078725873686) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434569) (lf 7453367408067613327408) (lf 62127843434569) (lf 62127843434569)) (lf 16577847519)) (node (node (lf 17594132414476) (lf 116560447045686) (lf 17594132414476) (lf 17594132414476)) (node (lf 104466155454618) (lf 1103503968053215306) (lf 104466155454618) (lf 104466155454618)) (lf 122610245066907) (lf 3260715)) (node (node (lf 11611185285) (lf 918844280918343752) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 882806691430170636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876169) (lf 1116994971498381370))))) (node (node (node (node (node (lf 286725) (lf 1026926274868150283) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 8633995070778330677320) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 999900281742016524) (lf 125908377182403) (lf 125908377182403)) (lf 1117024664420122824)) (node (node (lf 1269899) (lf 7822320292945868685340) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 9150666041026793046100) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 7969930276531855818784) (lf 120410416455883) (lf 120410416455883)) (lf 132507191877809)) (node (node (lf 1482899) (lf 9150404814656219037748) (lf 1482899) (lf 1482899)) (node (lf 12282388627) (lf 1103500666028621846) (lf 12282388627) (lf 12282388627)) (node (lf 1513271052884099144) (lf 8781623053369664536624) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 140753999085758)) (node (node (lf 10537361549) (lf 12214517814) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244535) (lf 6051162634893771505672) (lf 35738356244535) (lf 35738356244535)) (lf 120410617757850) (lf 3260721))) (node (node (node (lf 1335431) (lf 1117002667811340360) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 1117002666804428872) (lf 11879637157) (lf 11879637157)) (node (lf 56630151028807) (lf 891813891356016662) (lf 56630151028807) (lf 56630151028807)) (lf 1071986469458690218)) (node (node (lf 112711552835717) (lf 8634112140179386712092) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 9150639022727563657306) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 7674737337554715590692) (lf 44535388921869) (lf 44535388921869)) (lf 2007251)) (node (node (lf 47832447049751) (lf 8412634130898297126964) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 1103490771363348516) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151171) (lf 999910180299456586) (lf 5839151171) (lf 5839151171)) (lf 3178761)) (node (node (lf 12819112095) (lf 900822185827434554) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 6493992579054663139336) (lf 12819292319) (lf 12819292319)) (lf 6913024067) (lf 3244363))) (node (node (node (lf 9463472261) (lf 126452897726550) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8634112164368642523208) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 7453232287984164061210) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929895)) (node (node (lf 1302667) (lf 7527172396562072010796) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 9150666053121420951658) (lf 62126769446959) (lf 62126769446959)) (node (lf 936861435992506508) (lf 999900283486847014) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147447)) (node (node (lf 1777849) (lf 131953475846196) (lf 1777849) (lf 1777849)) (node (lf 136901614297269) (lf 134702523826218) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232775721031) (lf 7969930297422576746566) (lf 52232775721031) (lf 52232775721031)) (lf 3293455)) (node (node (lf 10805813393) (lf 9150611983537613340730) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231119008) (lf 1071957875511640072) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 6778552356) (lf 3252619))) (node (node (node (lf 1368199) (lf 1080989262411497483) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 981901273039814740) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912455614601) (lf 7453232291282698944544) (lf 114912455614601) (lf 114912455614601)) (lf 131407411994799)) (node (node (lf 14026940553) (lf 119858310889516) (lf 14026940553) (lf 14026940553)) (node (lf 16174686353) (lf 1103512759717183496) (lf 16174686353) (lf 16174686353)) (node (lf 14027448519) (lf 1071957877793341482) (lf 14027448519) (lf 14027448519)) (lf 16711884985)) (node (node (lf 102814874558611) (lf 900819986804178998) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 1103489673596534846) (lf 1531963) (lf 1531963)) (lf 16711885013) (lf 3195173)) (node (node (lf 8338730055520019054755) (lf 9150539929242110165056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 6272586616372495335436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175128805) (lf 12080701492)))) (node (node (node (node (lf 286731) (lf 954873081225707592) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 8043735289215570313288) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 7453376395475658784780) (lf 125908377247941) (lf 125908377247941)) (lf 60480320978986)) (node (node (lf 42333143932933) (lf 8855337961075482624028) (lf 42333143932933) (lf 42333143932933)) (node (lf 792728653582860428) (lf 15435874390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314784459) (lf 7453250307880231714852) (lf 129207314784459) (lf 129207314784459)) (lf 16174948529)) (node (node (lf 1286277) (lf 7379562419573154644020) (lf 1286277) (lf 1286277)) (node (lf 1482805) (lf 1103473178908606496) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 891820490707484740) (lf 114912724066449) (lf 114912724066449)) (lf 2105593)) (node (node (lf 2214846491) (lf 128655075131446) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 828744803935240200) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 52232909938719) (lf 3178821))) (node (node (node (lf 1597579) (lf 1026932871938015243) (lf 1597579) (lf 1597579)) (node (lf 1368201) (lf 8634058121173113978952) (lf 1368201) (lf 1368201)) (node (lf 56630687883331) (lf 999900282413105174) (lf 56630687883331) (lf 56630687883331)) (lf 16175177963)) (node (node (lf 7527046280383705464964) (lf 7379508371979579588652) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 131956697071716) (lf 11879702699) (lf 11879702699)) (node (lf 43985633099788) (lf 8191264186018032074788) (lf 43985633099788) (lf 43985633099788)) (lf 2023603)) (node (node (lf 12282159251) (lf 8412670159695316156468) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 1103512761596231716) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 1071971072872398928) (lf 14698569923) (lf 14698569923)) (lf 3293449)) (node (node (lf 14966579355) (lf 8486403096093294919738) (lf 14966579355) (lf 14966579355)) (node (lf 4362584112) (lf 7453232278088559411208) (lf 4362584112) (lf 4362584112)) (lf 15369789635) (lf 3260753))) (node (node (node (lf 11074117765) (lf 15301640203) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 9150666034429723279432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 891813891624452122) (lf 44535120453641) (lf 44535120453641)) (lf 62129856897071)) (node (node (lf 1433735) (lf 109962706092076) (lf 1433735) (lf 1433735)) (node (lf 1369155863667154990) (lf 1103472077786349576) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1695823) (lf 7969876236634862157862) (lf 1695823) (lf 1695823)) (lf 2040055)) (node (node (lf 972878685320429704) (lf 9150611980239078457396) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711622839) (lf 1103489672657010736) (lf 16711622839) (lf 16711622839)) (lf 52232641372183) (lf 3277079)) (node (node (lf 1335331) (lf 7822320312737077985344) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 7674728314962298044424) (lf 5033730115) (lf 5033730115)) (lf 9003074083391570215076) (lf 1105931))) (node (node (node (lf 1188989884648439812) (lf 1117021359777448042) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8633913990596238000266) (lf 9150566961834990714964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564270277) (lf 882806692772347936) (lf 14564270277) (lf 14564270277)) (lf 16040911023)) (node (node (lf 7674638256168252833928) (lf 128654404042796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 1103478675124649996) (lf 3691421747) (lf 3691421747)) (node (lf 14966972619) (lf 882806693846089776) (lf 14966972619) (lf 14966972619)) (lf 2007277)) (node (node (lf 120409073868947) (lf 8486403093894271664182) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820293658) (lf 1103490773510832196) (lf 34088820293658) (lf 34088820293658)) (lf 52232909840411) (lf 3227943)) (node (node (lf 10773348923200854310916) (lf 125357211287616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 7453223273088327909388) (lf 46734412161093) (lf 46734412161093)) (lf 1974503) (lf 900819985864507399)))) (node (node (node (node (lf 548899) (lf 13422878792) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 8634031099575349706824) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 7453205264187376533526) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407546245323)) (node (node (lf 9887797121270128132100) (lf 116558702215196) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062946280693858444) (lf 1053967664244621398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129207314768067) (lf 909828290805055524) (lf 129207314768067) (lf 129207314768067)) (lf 974931)) (node (node (lf 1745029) (lf 7822320306140008218676) (lf 1745029) (lf 1745029)) (node (lf 3557179428) (lf 1103490771094913056) (lf 3557179428) (lf 3557179428)) (node (lf 8855378520966094717072) (lf 1071964475802632260) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17249018049)) (node (node (lf 2080595991) (lf 9150611981338590085174) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 828747002958528520) (lf 12953575607) (lf 12953575607)) (lf 14967070927) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 14228185172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 126457259802696) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 7674737329858134196246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177957)) (node (node (lf 647199) (lf 7379517379178834346028) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082829) (lf 828759099599880230) (lf 114912724082829) (lf 114912724082829)) (lf 1108019663920054450)) (node (node (lf 1515671) (lf 9150539922645040398388) (lf 1515671) (lf 1515671)) (node (lf 7010591510958326464662) (lf 1103489671985922086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48384216547396) (lf 7969885257028256448574) (lf 48384216547396) (lf 48384216547396)) (lf 3244301)) (node (node (lf 1318945) (lf 9150503897146556252218) (lf 1318945) (lf 1318945)) (node (lf 4362469408) (lf 7969786148149640167432) (lf 4362469408) (lf 4362469408)) (lf 15504007331) (lf 3342681))) (node (node (node (lf 13221798021) (lf 15704580202) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 1117004865827684428) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 7453340374375221149722) (lf 48933166948361) (lf 48933166948361)) (lf 16175194347)) (node (node (lf 1695919) (lf 8855337969871575646252) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 134702523547656) (lf 16174686383) (lf 16174686383)) (node (lf 7449747535) (lf 7674755353052736733222) (lf 7449747535) (lf 7449747535)) (lf 2023607)) (node (node (lf 50031738740763) (lf 102266795671606) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184565) (lf 134702926594110) (lf 136902151184565) (lf 136902151184565)) (lf 1777753) (lf 3244315)) (node (node (lf 11476967587) (lf 8486403099391829803072) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 7969885227341442498568) (lf 13624713411) (lf 13624713411)) (lf 531485236082262054) (lf 11543085067))) (node (node (node (lf 1187977) (lf 6715425576528734748700) (lf 1187977) (lf 1187977)) (node (lf 26941055131661) (lf 131955623329876) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399305) (lf 999900283084193824) (lf 14027399305) (lf 14027399305)) (lf 7584202832)) (node (node (lf 1269907) (lf 9150620983040286703660) (lf 1269907) (lf 1269907)) (node (lf 3959873587) (lf 1103490769752735756) (lf 3959873587) (lf 3959873587)) (node (lf 16040845519) (lf 1071957878195994672) (lf 16040845519) (lf 16040845519)) (lf 17248936159)) (node (node (lf 8043618172539877081226) (lf 112162400469046) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 1103512763877933126) (lf 105015911211163) (lf 105015911211163)) (lf 51683154018330) (lf 3162411)) (node (node (lf 15369281699) (lf 9150611986836148224064) (lf 15369281699) (lf 15369281699)) (node (lf 55530505150469) (lf 7453250294686092181516) (lf 55530505150469) (lf 55530505150469)) (lf 16712081637) (lf 918836583665713163)))) (node (node (node (node (lf 1204357) (lf 1026930675263766600) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 13422477384) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 828755799991205910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411962027)) (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (node (lf 8634058123378647646346) (lf 7453340379872779288612) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 679987)) (node (node (lf 14295670941) (lf 8486403092794760036404) (lf 14295670941) (lf 14295670941)) (node (lf 1098979476296319140) (lf 1103478676735262756) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728595) (lf 999907981276201030) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 6375596055) (lf 7379562422871689527354) (lf 6375596055) (lf 6375596055)) (node (lf 12819325111) (lf 7453205256490795139080) (lf 12819325111) (lf 12819325111)) (lf 6913040483) (lf 3293511))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 1515697) (lf 8486529204579442917448) (lf 1515697) (lf 1515697)) (node (lf 1035937878814244998) (lf 828750302701420570) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906676909)) (node (node (lf 1187975) (lf 7379535393577343860780) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 9150621013826612281444) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 891813892429758502) (lf 114912724033677) (lf 114912724033677)) (lf 2007221)) (node (node (lf 1319049) (lf 9150566944242804670516) (lf 1319049) (lf 1319049)) (node (lf 9076653869361651826838) (lf 1103500667102363686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530437) (lf 7674737355146901635140) (lf 119311307530437) (lf 119311307530437)) (lf 3162383)) (node (node (lf 1297071879269629980) (lf 125356808634426) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115691323553) (lf 909828288926007304) (lf 106115691323553) (lf 106115691323553)) (lf 1876069) (lf 3318163))) (node (node (node (lf 319495) (lf 16644104312) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 9150611993433217990732) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512069) (lf 8191264180520473935898) (lf 13490512069) (lf 13490512069)) (lf 16175194319)) (node (node (lf 11879456909) (lf 8634031084182186917932) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 1103492968507588616) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989319) (lf 7453277332776530870314) (lf 6375989319) (lf 6375989319)) (lf 991350)) (node (node (lf 85232590957989897477251082) (lf 105565330604086) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581241) (lf 134704134553680) (lf 1581241) (lf 1581241)) (lf 66526426865737) (lf 3211553)) (node (node (lf 12013854883) (lf 9150503900445091135552) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 8781559980984648679432) (lf 14161600707) (lf 14161600707)) (lf 16040911047) (lf 1080958476085461003))) (node (node (node (lf 221195) (lf 7527091322972686172188) (lf 221195) (lf 221195)) (node (lf 26391299309580) (lf 9150611997831264501844) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979623499) (lf 7969885240535582031904) (lf 58829979623499) (lf 58829979623499)) (lf 16175194349)) (node (node (lf 12013723795) (lf 7822239241346715402292) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1103478675795738646) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418185) (lf 7453376415266868084784) (lf 62127843418185) (lf 62127843418185)) (lf 16577847487)) (node (node (lf 2147721242) (lf 8412670160794827784246) (lf 2147721242) (lf 2147721242)) (node (lf 104466155389082) (lf 1103500669920936016) (lf 104466155389082) (lf 104466155389082)) (lf 122610245001371) (lf 3309867)) (node (node (lf 15369347237) (lf 8043699260418551283784) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342723) (lf 891813890684928012) (lf 112713432342723) (lf 112713432342723)) (lf 16712081609) (lf 900825483422728203))))))
set_option maxRecDepth 524288 in
private def p27061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x305c39dc3ad0719109615484251732304c0ce877280e301c47158eaf1d6232e465a8baf188e2fcc14f808106d200ec13b82530efe1efc39d809302f605046334eb1864a3ac46094e2b80e238ac038807f0332109465c8cb517e60a7c1b4827704a60e3e3bc87cb0f160e3a216c3cb085a17442678eb999fe16360348442884b0aa402f807f084a0da40ea82550ef61f1c3b78de6884b0aa40cc8eb918410fae2c680ba80e3332c67c8c5719d22f246188c0b00be0a7403f81d5032e03cc01d827704a2386c3bd87790efe17443e387cb0f7e1c8439587410f061cec00c807101760b3404b83eb084a3af627e8d331a6a35d469c4e2b988e31345f48c4b00be0aa403e82771c553aee72782549d731dcc5d94eb78c6a0a4a75ac6571d671c443854e4f9c9e1d62758c07f00be0aa41928b9318422f941b481d5007609543bd87c70e5601b2757ccc1064a30a23aac7c90ea93ab603e827b0082024a755c087035e3a72754c0f7006d3a9e17886a0834b069406c4d6b811235aa752c4f30bc93a8e02f82129d43135405d47458e8a02ea74fc0ed09ce036274ec0ed1d3713a406c4e239c46025a74cc2d501b13a5e16b80d89d2b0eb40dd4e938f2e1c9a392c05b01061c9473b4e91869a0ce2747c5a50c1d3a36003806c9d170a8c6f347998f321e963e587a49d13022415780d8893b022c24e4e8785c20362707c0bb1c1e04aa250c08b09413a1622a85009d0701cc71881c09d030c943b94e7f8d9a1a8273ec03b012d39ee717877a9cef134402d83d31ced39e602d8e77889e10d273ac51101b11d263a480ba9ce702ec39f87c90e4e01c2738c05b025539be71787ac9cdb0dac3504e6b8e7e02ea6f5cdeb0425399602d8e649cd338bc3c2443b87aa10ea733c05b00e5399601e806c9cc70a743b94e1980b637826f9c3ad059d1dce02d87510f7e1dcc1088013000e37ca3a8c05b0e5e1d4470c4e6182f206f26fac0bb1bea07026fbc019017637dc38f4e5f8f7e1dfa6fcc0891bf1397606b851a8f271f1c3c94e5b83ae0a4a3d0c78d0f41388e71180ba9cb31d0405d4d7b817635ec2804e578176141c6bdcd7b0e7d395671881ba9ca738bc39b412981e604a2127c081049d394670887609c9f1f143be4e4d8f621e3439e4e4b8efe1efc39d4e49810a037c1458e2c8e471c8c3d847478e8e02ea6d4c2f106291dde3bb8da90595391e17883709c5707547158de69c8b0d241e24e43844e0ce2720c235078938fe1e48e0781ba381a71ec2f106dd38ee27580d89147036c4514ddd8182031c6ee4e3985e20c4a71bc7c90eed38d60da80d89c1b020405d8e0d1bcd38ce3e3876e9c631d84717c7c70e5538563bc8e1505991cd63e587349bc7378c1664e2d809e02aa70dc08100be075470d8e2b84a21db4714c7cb0ef13836706876e9c4f017c70d4e25831e05ec05d80951c471cfc3e487329c1309ec16648a3810a011c055476b90e621e40f588a28e4b1e84391c0bb0e4a1d2238ec76b0ee61c7439187270f3e3822710c7430175382670480708f371f1c3cd4e1f8ed6386a70ec7730f7e1e7a70dc1d50425382e0798e0a9c3301b400281289c2f1cd470ac7cb0f05384e04584e501b1382e70580ba9c231f1c3a64e0f8e9a38363e387429c171d146cc81288f131c8c3c44e09801210d2703c08503123772702c7c90e95380e02e87709c03017401e8de180da02ec6f087269bff1f143ac4df19be21daa6fec197025137ee3e4876a9bf3075c13847978f921e5a6fbc7cb0e8137d66f0875c82eb021c0ba477181761cfc38e875d03791d3e3a787c50ee137ce094806d0e9637c63e487269bd302246f44d8d811636326f7c7230ee537b62d0860c9bd71dcc05d87230e8d37a615b826c82ef021c0bb4de783aa08420bbc0fd02ed37961658de381761e046f0c7c90e7d377e11a83c89bbb01340554ddb810e05da6ecc6c30dbd375e388865d0e0d078635e84090a89077e0ef81e10d6d37560e582e307910c460f483109ba7027c2664dd18d861b726e7c2c3075d373607581cc9b97148429c45538d9210a42a94dc99b2200da6e3c5250ae9371628886929b871b3c3834dc186fa0dfc184826a9b7f19fc3784dbd83ca0ae41354dbb856e09a26dcc2b504d536de31e840f09891476319848f0989144e28980c50a3936d62ac8db38a4214da6d8c37d070202240eb82b704d536be1c9837c9aef0f746bb4dad811613b41ee84a09b571afc1a9831e9b531f243c04da7818203142cd4da589e6368e0d9859a9b431c4c3784d9f80d210ea6cec009000a0004269844d0a9610cc0958d9b8f3a36663e2874e9b2f10f42edc5db0bc21ada6cac2fd063d364e06580d1006d36460ec81db0d6d363e03484ed0875363627784a09b1713dc06c4d8981f614ca6c3c4e91b0b06a42cd47b98f921ee26c1c6b90d9e1ba26c0c4e90a3535fe06981cc9afb14043cb8d7b8f921ea26bcc6cf0daa181a6bbc08b09da12626bac4e700d2116c1ea843c9ae3139c6b84d7389ce119c21d4d7188ce146a6b7c6a70de135b623f85729ad70ae41364d6983ba09a26b3c6a71acb19043784d6388fe15e26b0c10302e5357e53b855b15251b8636386e08a5b14ac29680369abb1b846adc69906253566164867c9aaf0bdc1c3836c9aab077415a82249aa714942b94d51859209f26a7c4ff14b9) (q (ReplayFast.packedGroup 6 0xc841968c8b1725380e73883a89b772f742718bde8e7701cc0ea808100e20e1439d8dbb1c053a7e3bf803b180137f60ea8dfb1c6e084412a832106ce0ea26ddc73b1bfa01cc0ea829b0282300413b803b1b753a362e8858d181d1cee39d8dfd18e636f411c8c629c9f056c72782548e7737f439d80709d1736441054e8380de37c462b4e7d9c5e01ba73dc3d508791cee0d38e07031209cc39d83ab01ba073273cc4591be539c615f87049cd70f3421a4e6381ae0ea272ac6f91a51380e5f582771c0537f66fe813f02822efa6fecdfd173d385614d8e1504a137f61218c729b730f5422f841c99b31ea42804cd78f821ea42824cd18c661bc2666cbdd0e062f7a645cc570e9e1efa633c2bf01b12ebe2e6841c84a70d9c1d583a880e737f4633807100e62ebc1298bf304ee05ec60ec03b01261d466dc873684a7094c660474d9c5e399a39dc29b01020b2c39d8785000e36e2129c29b070a013409b8c1d028e336412982750e99094e0c78e2d0ea2322c12987270efe399c01f844508b211446668cd719a2173425f83d50835094e0798e051c6e1f2c12986cd06d60ca2725c3d5083938b60e9803d1b7538ae3b181bc9c4701040e98e1f8126392c1284e1d89be151c2194e1b9cf601ba701c3b10e750f6e1ed83d90d6d130e027828d098602ba700c19b0f811d463a887bf1cbe3664128872d000e1dfa6fec141198137ce33a84d70a0537ae3878d829bcf0bbc1894dbd853600f413a81d31b7709443bd8db99c5e1dfa6dbc1ed0ed21dea6cbc0eb0a29365627f84ac9b1f148c6b9c3ef0a6d323e11c8c8e867f05e40554337866e1abc19f4d7184e6128c0574d699c3a10d26b0c19b1c0510ee02d843a8e770a6c39d4d5580fa388a69dc05f1bd534e60348d968e4b1364392471d80c21c72699c1911c0102ee15280ba99f313542834ce9853e37ca665c0691d3d1f2e0c88e708f93064473147c789a639e23e2c07d1cf91f0e1518e1a80df016c037415b80fe056a108c05f0421025e03e809684a30204128415d80fe057221ac0610869024e03e80928907020c241443380c210ca21bc061086d057e03f815e842b017c10a412b80ba04aa096c05d025912060418480812b01f404a409980fa026212ac08104a9094e040825280331f1c00c47698f8e1da23e0c7c91cd51c6e3e4871a8f7b1f243e147a38f921e8a3c6c78d0f811ede3c687b68f631e343d847958f1a1e523dac7c50f791e463e287b48ec71f143b1471f8f961c7a3b3c7cb0f211c863e5876680331c8400c471f8e3e006238dc71b003101b602d806c98af017c74547bf81e601746fe478b811236f23c1c0891b711de60448dba8eef01a46b9476f81ce35c23afc0eb1b0112660458498815f0214057449b8116126a24fc08b093d0896033822484e302241384269811209a2135c08904d509b6044826c8eb302246b4426f811209ba21ec069087904c60328130815b021405640ab810a02aa058c0850161173e35d85ce8a8b1af42a2431f8d7e0c7a374c6b90dd11d2e0438d6082e7021c0b94171810e05c221fc069087d110603484408e871afc6ca474187ba363a39fc0671aa90e3e15f8e3a80e301c41c781371a151cee3bb82508e571b2c35044438c7a1bc2036ce5500d90e3e038838f026e33ca1c7c071071e04dc671443b88b23a0a212c5b9006d0e3e038838f084a10ec09b8c5088770754040829f03320da412a87790f961e2c09b873b18e5109609b8cc0871f04cc0384161853e0eb416540bb810206641b48ebb02b501c603880bb0486342a05dc0bb189a32e466f8c2300fe06641b482a903aa0c941c78254817701cc05d824319c504a632084c481770a7c05d8c13064a0754040805f1bce1dbc3e3877b04a209d4621823718a102ee0ea8081053e0da412a877b0f8e1dbc02f829f1bce090c75740b38332017c192812880e7090c660407180e205846658cf918ae33a45e48c311a16065c0ea807f053a017c059804d032e075403f829d00be05e40c48c79071a399403680730176327c01f844501c2027c6998d39089e34d41ea85cd08350e360cb831d8e561f1c3b081bc817702ec1288213871a1de205dc06d007e34cc039808504e602bc25184bf1a720fac2278d3b1a6a01a42798424816702cc70d82510ba21dec3bc87c70f961cac3a0878300da01cc05d82cd007e109c75e40b383aa0a7402f808504e609d464f804f015602cc05f80c501c20c7469c82130f8e1d0c05d84d31a6a10ec02f842508861c9c2e887c91c3d10ee01a8033041636dc090442580da01cc01f8445087634ca109c05f0e561dbc0398213088a113c2e884411a690fae75084d50e7e1f243ae87a903820b24282438d8f961d7c0de416180e2109465c8cb5175e311c60e829f01020da40cc80f30e963abc3ac816102b60fac63383ad0f7e1de43e5878b07191efe040829f04aa074c3a6c23919150fae0bc805b01020a7c06e87bf0ef61f1c3a683eb1aa604aa1f5c05b053e0faa3dfc081010a095412981d304e638b464543eb8ef61de43e387cb0e9a1d041f5812a8eb3016c1b48081053e1d5c3ac87c70f8a1cac3be8e2a8eff016c036474b8332016c1b4829f02521d2c3e4872700b602043a887bf0efe38ae7468254884b0aa42128eaf064a304c6118c2100fe06641b481d504aa1de43e5878b0282) (ReplayFast.packedGroup 6 0x18e4625c7110de1056e1b4819902b531066608c3b847e01c261ac303070130ce15881b51d3930a60da8bb2984716cc3154c21879a10ca0a4c65901b101c60a4807119e52fee07a8130871f06c4032838e80e305240388ce297ef0f6c20e406d807605ec0364bb589e616325d9c2bf1b151df627984408e7716b431540738c5e18aa038c14918a201cc0ea829d00e209dc128877d0ec61cec3bbc18f071b05ec0de4071829201c4628428d9cce08de737850080e30524600873b00e605240388237177e063c1c6828c8c9b30646198c350eee30ea146c29d185206c414680c301c2348c7638bb2851b06c46de8c9716ba01340ea8081053a017c5da8d23051a02ac0578179097e344401f806d0efe0eac39387c11bfa133c15f8d29085e138428d84651a310a365ae81d501020a7402f8273051a094470a87c31c5239643268e54976b01347508273015605e42d38bb3827234922d3c459063a399a1c6c04d1b7a063c14e8c97071a030c06080e11a463b1c69285a70efe399c01f844f1a2234643bbc5cd0a8636e22d3c29d1d950e36026818f0b4e34f413980ab015e05e425f838d195a34422d3c18f01020a7402f8d231a8a09cc05580af02f2128c1c683eb0efe399c693803f088a113c6888d19085b0f5419fc4f31b3d08de11b80050e7601cc0a48071028a0cfc02380db031e020414e805f1a4a10b413988a3015e05e47288d270eee1dc2216c1d501020a7402f82511c2a1f0c3bd8e291c223964095864d0a9234a43818d26846f052419f814900e61cec11b8273008e036c057829d085a063c0ea80f31c9e0dac038808100be322c19381451a4a394469387771c4234ec70880190256169c29386a08eef06d45ae80db00c6021426780d9057e34a426b8dbb1a4510b639d8073029205e44518273046e0cfe09a8c28846f017c040818f053a07541288e291cb2133c3bd8e1101e604ac00c842b079634643bb8ccd1b3d052619f81491972313466f8bfb00fe0504636818f046e2ed401d8137085a308a11bcbfb19720a8c6268c6d02f61f2411b8c928f9309e47114149867e01cc14e81490f92312c5f481d504ee09443bd8e2f048631aa3e4cbb318822fdc01d817b031e01b43bf87270eaa04dc61080f30f92355c0ad4c41853a075465a803b188132d66de823917dd311e2738ec28863075402f877f0e4e38146fd87c10e361f2c71384cf079610c47464bb3988e090c5d94c8f89560252623c1d5053a090c5c6827702f6084c1284c4182f609dc70f414980e60a7419f8c4718962fa462081d504ee09443bd8e2f029231ae5cc8c5d80761dfa623c73b028231aa039cc4700e632d219fc07104860cfc65c8c4d19be2ed40a08c6d18ba323c6814ced89ce367a647c18f00fe0a8c0ea8385191e1dfc3938dfb1c6e315c713825505ee1b2c195807f085b03cc2164c8f81c20a8c0ea805f007200fc67e84bf015e09cc12887c30ef638a42e88e2f1cb235d4733842719fd10b615181d500be1dfc3938dfb0f821c6c2168e2698bb063c62e813718453176079807f18ba00f411c8c9298bb0a8c0ea805f0efe1c9c6fd87c10e36389c26784d30796174475c4c5989ce1452217c68d0d121bc219fc243067e32d46258bb3053a01fc09b8c21032e03cc0a08c6b191e017c0e88e65007a34cc39387290e3e133c7028dfb079604ac751842f0ba216346764c1385e20db2146c28d0de10cfe62e80e11cbe075414d824300e20e1475f833f1732013409b8c130f9206441918d3d04e602bc25f8c59007e1dfc3938e3706de095219fcc5d1d7e397c19f8137009a063c0708dbd1a7a09cc05580af02f212fc7588dbd1cc200fc1c6877e9cc308e46514d3d81c2075402f829b010209443e18e150ef638a42e886731c5e39643bf8e67099e00fc22284270a2e12fc2208d3c995b00fc3bf43bd877a1bc262ec24318ba3af45cc4c5d98ba037473080c10186397c14d8071067e063c6de81471d9232b4765c7270e5a37f43b183ab038132b67338459047232b2764cdbd047232aa763c43b08b20eac7338ec59bfa1c9a761c3d51b3d3b0601a841a9cc31cec6204c5d9cbe075402f82431d7e3b045cc8c5b009a04dc0a38c1318ba064422c8ea11cce09cc39680ab0ec63982760cebf1cbe0cfc0268137028e351413980ab02f208e46de8c19195632b41c684591ccd35160c781d500be0a6c04082510f863a843bd8e290ba238bc72c8e67099e109c22284411a893afe39d814118813af66de823918853aee17b836e9d6308e460c4ea1853602041288e150ef638a47178e5909fa399a728c549037a39440954e5f80e6311a666c29b010209447148e591a46134c2358d18867f1cec0c7807303aa017c14d808100e20cfc06180c101b603845ec8e7118ce1d1c3e08e5f0eba095412981c098cf135426b8ccc97b705e4090433f80e201cc39d8137009a063c0ea805f053602041218adf172603cc0a38bdb067e2f6463387471c42397c7088251025609cc2a480af17ba36ee26086fb0de1319e09b8b9301e62b7c0268c6704e602bc26086f10df21bec6dd4c6783aa0a6c3e182511c2a1dec3268e1117be04ac2a48ea0867f02140408bd30e8e1f0472f875d04a206f4139833e97a7133c26a84d309ae2f745e98bdf036a01a46334213831e084a757c1b50b353a863818bdc9ce3))) (q (q (ReplayFast.packedGroup 6 0x120a69ec2b1075134d62918d6c9a53022415b80d89a4f18cc3134d0b8202376a681c71f0e5133fe02e8e0e99fb015c01b4cf383a609e41274cdf8b6a333636c86b6997302841494caf8536074c13a8250995706ac07e813098cf13b46334ca5835a0ddc15b83a899470ddc3bc4c9f8da60d1c3744c938b3e1a82642c59f0b85320e0fd831e99031c5c3784c7b81ee05c263cc5290a8931ce31786f098db038428c4c6787ba10f238ac7150de1318e03e8081084307ac1404417882e008c2104c6181c202ba62fc6b30b9d316e34e85c098af0bf41c04c51881e173a621c25f070131062ad8538987716b43124c31891e160260cc16b0b05305e38c82e50791303e38c86f0981b14e434b86dc981716c42d7803697df14a42c04beb85a63a1a5f4c70517cb1a8c3784bdf8cc203625eec2c904fd2f66322861097a7156c36e4bcd84be189a5e4c6bb0de12ece36286dc97531af43784b9f84be0dea16fc2df0d252e660eb826a9727020c0408b78971b0b641e24b7d8e020df25bcc5a10c252c162918578801f017c3cf879b1bde38840078ea28f93021406e80d88ee70f5422e8d9e8e9f0144056474b835203ac74d473b8b661892326c03f089611d621a84319d2601ba215c0470159109e0d580fd02e1109632084ca87c315f43a543df82020bf40b843d181ee068c0c18170877318c439d438d82e205d4081858085171c9c0374255807a01ba11ec5bb084908c62b6859a84271b5c382415587c20f7c35b40b3864a02cc3a78210816f139c21e407189d211d428d406d8cbe1c12009c0131876338a01ccdf10421006617d831e802731040388019002600e40368be900760a8c0ea877f0e4e38dc1e8406d8072314406f82b105460ee41188c431cca01b4393818d1bf901b615882a30102017c7168e6504e61c9c17587c11bfa084c0da8c5e807301b40cd818f05460754040805f007202dc5f58c8300761dfc3938dfb1c6e389c12a85d102aa1c6c38183cb190a174c5da8c7a816f00e411f806d031a0ac415183bf047900e611f806d032e066c0c682b1054602141c680b7077e37f4393877f1cce00e401f843100ca0a2c619842b084d0a2e6578b7d051510c664b8b05051510ae06f80850562113c22c864d0a4e08d465784f31949109e6558b79051502de06f80850336063c05b818d05620a8c60b8c8300ca149c5d98c3309e632146408c7b0ba6113c38e8e26871b063c0c682b1054639943938dfd077e31ca196c17b037501b61c6832d00d9066626a87c080db06641c282c3180231cc1d7806c865b0e340cc82b105460efc0d3823d9bfa1c9c74f419983aa0a8c11e825506ce0cb4213823103aa0a8c11e8251086210ac396876318c606640de44318546020401e827917ca2fac0798430885739943bf803b17dd109e19683b905620a8c0d38dfd075208c439383211cca322c60c438d871a0a8c213872703aa38dc128827304aa0d9c39687631bf6315c190823f18e60ac406f804d015605e40dd83ab05d60ea4388842a8a4f01940d880d8885701346ee80af02f218e437881bd1631109e732823f046a325a1c6c2b105460efc0d38ec51cca08fc64b81891c91004e009838d00e10f461288279188608c4628438d847e31421b5c03b08aa12ac1b4c06f1ca60252195c7b10a0d06665f7817b18c5004e00c8c4100e2066400981331925004e0388c410032066415181d5002608f412a8369181600ec3bf872d0ec604cc1c68c78847b0a8c040805f0ef638a47178e331cb21dfc7338e27099e00fc01d8445084e17446068e7b181d004e0388c41003206640098d0b0026048c11e83d0864f18cc315423d8546075473287271bf638dc62b8e2704aa1b2c1b5832a80270a8c0ea808100be0da4009825502f21dec7148e491c5e38cc72c8e650efe399c71384cf007e111421385d1194639ec6524199854607540cc8c3106d2004c12a81790ef638bc732877f183200ec11e4199854606643b983251a1603cc19383d18462327a193c2a30ee60c940ea808100be00f473287271c0a37ec3e0871b0256389c26783cb085617442c68d34847b39245f24019988201c45cc801904790c8e33487048427138c26a8c610d0e316a00cc0190182039406f80e901da2e345cf8bd902f62e4c0c782b105460754040805f01e6393c1b3821307520c843df8d9918ce1d12109c3b9177d00661208b93177e0a8c00c8b8d02822e7c0bd87c904622ea200cc3b901e6065c15882a303aa02045e48b9f0032393c1b3821304a209cc1758e71075206d45ee8d6109c613545ef868717b1006604280f3032e0a8c0ea808100be05e46368e4904e62ea4128804d0ef638a40568e111cb21efc0958bd3064e0c8c5ec84bf179a011400c852707a21a825e4cbc902f2069c0e6432d83620ac41dc832d075132d63178cad8cae18a260bc18f032e305a5e4c1a7077e0ac415181d5032e03cc727836707520c846454b9980e22f2411ecb99047a31425e4c07118820a8c0ea82411791069603281a4833306640cb8c3097932f241b482550ef638440598b93972604dc5df4c938332063c63c4c6d82f21a4602680aa8d171a4434586f098d7035c28a415b8c721bc205dc1b50751004e00987270efe001400380ba80270da415287551c6e056c009825485170efc15880df009e0a2c05782eb189b) (ReplayFast.packedGroup 6 0x30b6420855d06ca217a423ce81019a111406880bf00d2019428d8f27108e11446a58c26908f01a403380651a3a30b46628d310a9e174c2f788469d0303347408f3d1e7f151c4204f3d80d201940318de29d0311140318ae31e51378e5c88d4b8a9221026a4c23f17b6111406880bf0d1e146a5edc06917b63524228844f1a55352668e84591a352e560328063172a34de2a7884099a707ac18c4ca986822dc23a8c03d04f61d443e24bdb80d2018c5de8bc3089a2f0242dc27b1bc5214e31d86f0868300a400d86bd0d7610720f8c6d706810096014801b088a10742df806900ce0194012844f184e32fc0c88baf192a00f40e88e650e521cb4390876303e206f41878bda906f31d42278c7088871aec22140cd819a216c41b885290b7216c2b484451e92033442d8ca9088a034405f806319a62eec2238f511781334e0a3885a99531114014801b1952150c7ac4ca9889e111406880bf00d217bc28d81471e99216e066856910be216c2288f5c90b703342b4885f00ca018c6698b951eae210241bc429108103362b4885f088a034405f806900c6216c06688370abe3cfc5eb8d4108aa0fcc6a38f611099033606685570ad23d7a066c85b01a203340348cd31a923d042a2485b8f9e01a40328063195213e442d8543175a334c5eb8d1d1a9230e411c8ca7047e340414e814118fe06446998e8109ae34dc3818d4a90b713e42b4885f0f9e1114034806500c600a400d8837083a157c79e8bad17ae347461c8239194e17e411f885b1a0213f414e8d33028231fa654c4450052006c7aa841d01a202fc222856919523d862fc851a9eab15a465480d1017e11147aa851a9eb71a6418a4cd38ad23d6c42f4ca990be01a468d81471ec12eb6034806719aa2eb46694ca7995211646534f619eb6351a7afc85f1ebb2ecc4204f5b8aba21027acc5eb08393d5e2a886dc8f3b1e743cd8d991c4200340954f558d7a10ba712c07f1c493d4e1548e809ea317bc28d4f4f807637827a6cd1b1e97112c6894baf8052006c5d7400f801e004421b4f498a8615aa7a3cce104ee33c27a2c48f0c493d0e32080a909993d06294859a9a77074469d4f3f888a15a42b54f3d888a15aa79ac3d30901340e2918536901f07ac2e345698ad23cbc3738d030ace111403480630052006c79a8bbd101e3cca79ac44500c600a400d844f088e3cd279dcf331779340e302881688eb340c0374007802e001c23a4edb85de3b6a79cc03f1e6f01bc1fe87670e513cd64078bba9e67113c22a8d0e9e6318fc378420f9cca1c9c10787c09e5f0d946f5464d879a19325d6c06900ce018c2268459175915a61b285689e5b39a41664f2b8ece0fea2b4c5691bd53ca605f80d118bf10bc28d434180ce01941cf83030681208e31f82071017317c18f45698e1e1b3c2b4856706ca3ca406880cd0b3602fc014801b1e56180428d880b101f17ec20e480b80c62f040348d1b01a2033c689844b101e17cc2fd88231016174c28e86711a5d3cae06880bf00ce330c300851a9e531c146968f2781a202fc76c4f258e5a1e7422784331e470024037400f853a003a69dc29d1a751c7638e8ea29e430c0c1be4f1f879a11242194f1d83a23c6e1558ea29e3310d405c8ea29e2f140473ece7d0f593c5626884a509020fec3c987a6887b364c21e4f1389ea10f2788c5b30c5901b6388806c9e1f0f5c24c4f0d8dae1c1a785c2a11c413c262be8dda9e0f03740c280aa9e0b0f9435b4f03817e02f41eb8055006d3c062bf8d769dff014c2e7461d89e218741f2849a9d3f054c74f4efd82a615d232ec65d1df71b543824ef98da60d3e1a786e89def0fcc77ac5a10b813ac636b83971d613bce2e186958d2a1b7a778c1a71a513bbe0c5804d015d3bb62cf85c098b7316c18a4eeb8c8e3ba62d2860c9dcf190405482929847022c0448c229dcb0b0c33c4d179a2e2f1c2258d209dc72eac65e844b197d3b860f485c29dbf0214044863f040e0a5276ec7170ace1ba26c1c35f0e2e360a13ec1eb04f93b6e36585a50d41375e36a8dd697eb1b041c287068fe709ec5fa46898fe6218c34488429037022c04385848d131b3c38b835f0dd2159c41c835f0c0a1c5c37485570a421a2440d4ed98d06146a6b9c08b010a1a24239846f098d1a2606580bd01160214017801d1ae6107426384cb0d12146a6b9c0cb017a022c042863d0bee39ea40dc81b1ae620aa3f9cecb0fe53b5e3628bd29dab01ec0a74cad8c5e32b2769c3f50b813b4631b86f09d9f07240c54ecd8b361c2a765c6c70dbd3b2617783149d8f07ac71c4ec588fe183275ec08b010e3af275fc47f0c253af629485869d7314946b14eb18e261c22750c63b05253a7e12483709d0f0bdc7434cad811602246564e9d8b42170a74dc1fb05293a3635f86f09d0f054c1b74e7b8a361322738c03b00de39be72987c49cc3148c29c4e5f8cae1a4a72ac24906d939460f181e50d6d393e37583090d6e07941c0471b80be074438d4e2d8106136c3e04e27835a0ddc0b84e2381d2069c06c4e1f81d238560d480d89c1f13d42204dfd83ae09a26eec1a705620efc1d4482d8a4615d22e2c5a10b89207e69480d9010e0e02405c81f10160fcc416481f87ea0fbc40f4dbd85920eba6ddc4310865362e31686330931093e13a824e9aeb00ec25380949ac315bc2404d458c16)) (q (ReplayFast.packedGroup 6 0x3d0414b82c30681185601b8c9900a60a5a0f8c1f11792160c35386ad0d6214c43f18c4b048e11f430a8a750fd617ac123871d0e1a0e1460989b88c2b0774243848b048e022c23e8933126a3c6c3f88f2703ae173c2058d9f17b2179449886470c292f66123847d17b1185630a89309ebb10a42ea4bc983e23d745e44f658c8e18427afc1d70b9d3d76123847d1ec611f42c186b10a62091c79487f102413d5e1f98db4979307c43f18bc90b0517c62f285f11b3d3c9e1388bdb819e00da2aac1230aa92f264a286ad0a3e2f243878a9118822aea4f5c9eb13f230b45d94bc9848e1c241c287e59826270a3f1c5830a621ad435886a706fa1bc43f1825b04ae091c3f2440d881a13323f5cb7914e11f961d1870f090e122c045847d1ec6215c01b881f014e1fc47ae47e38b061a9c378825b0a621ac424582470e1e022c23e87e3006e1fc479447e38fd61f8c3f286c517b51fc620987d38412173a1b8c23f052d07c60a8824708fa1f4c5e481f106e23d8c7af437188fa091c48589450c261a741b841f1890e122c0458f271eae1f9c0f88ec90fe13d5e12d816f1eae00dc20984cc9e4f121c7934f4183d20c62793c247011611f43878f411e4e3ca47ae8f638c263d8634e83149ebb2ab455d8ef303d23cfa7a0c85716f221325e4cf41179211f412381511e523d747afce4713853d765bc8e47137d3d660ff85ce8c2b169430a4f5784b605bc793803701da082414b41dd83ba0ad41384f558e161c2436a871c9ea71b3c3844f4d81ee04827a4c1a303993d061bb8edc9e7f0b6c14b47d3890e023405380a1011605443e98f271e7e034c63d4f3f84e200c40904f2992822de44a24f2784ae05b406c47d383021f4a78dc92f16f224ca78ac69f06293c2630985a1129d2f6e3f58bdb0db93b7637886a30e11388e0d981309ae73af46b94dcd879e3c526e1c07d1e15345e1f88eec81670aa40594c2b8c6a30aa032c04100c9003e02f800e99330ac47114c6389a2326261dc1af17292e4e1b18edc90cf06a46e647e98e263c223efc2fd06f51f5e3188c3a820706bc081465d8e2219721f0c1af07c11e2e30f878a8eb31c3c6e14421856a1d62140c4210c5e1f5c31888670fd218d43ef81eb050121b6027820a850301f404082810fbd219624e849b006a0f8c60c826e90b30084011826b01ae126a42ac6ed0e0a1c2c35683770b05001e2e98006909f1a6c2bc482f82d616123eec16b0fab160c35a838088431f5c3f4807d01021f5443687dd0c6e108443247d58fd21f5c41787d4906713dc418c2b901b120be04180810bde2154400c5a50c251f563ea88010946190c04180810c26169478d480789e61dca400c63f0c762e4c43347dd90da18ec3ee47d983d63bca3ebc7e90fb21f5a3fcc6af06f51f5e03e808110b218d431887d70842213a3fbc16b1a2d1f663ea87d91726213c31f87d68fb3020c0408611010601f4040827f0cea12ba3eac6ed010601f404087d90c6218fc31b863d106220cc3ea86111dd6184c32288550d3a1b54383827f070a0b244008e550fed1f6663186ed00fa020441786410c7218cc3ec886710ca09fc164880700fe020c04086111dd6184c32288550d3a1b54383837107261fe2631cc631e5218d43208f269e531f543198f289e7b0c0c19c4f2997261f72793cb9310611fde1c987f69e3717ac42a4f1387261c1a784c3971e19362e6c586269d031ad419e4de385fa0df238ec4f1057218843384007800e1c726a5c053024135261fa85c494c332142e185a114c1040e0818f089a6f074415482108857036c2154d178a52160a677c1af18f532a62db8036994f1c643494c99879e12942404c398bbe3c4a3c1c1dd0f05084e10983a8986f18cc2dc848d0c4930b64f1855b13e530ae12f8290984b072438983c697e701440554bdb8ab621025d7c2ef0d412eb62e98f1a8ed31cdc3b481ee972b15fc0b94b8f8d7a211e35c856a8d1b1a3428d48038e221c123e7c07d01062fca3e6c5330d6d0ede1e086f0876b067c2a7812a86830ed4401412d85920eda066c19d1ea5019e38786f080b306e4165400f8102075438f400d8f9a051c06880bf088a003428d800f00c62b5c217400d801e00340348063025a2ef45dd84471781003e02c87cd028e003c222806916b63ca202cc05908aa003c3e68069028e346a032c27b012d0166007800d0f9a01a40a38d0e801f113c22580cd09be00343e6844501a202fc034806700c60164032819f0a9e04b47a68cbd0a363c9c3478d1719de174c0078f3c80cb01940a38c24801b04b4006420f83a20842096c1470f9900961248d56801b003422283411e5100363e6854300c61f34066844500ce019402c802509be1f3c5e08c2b1986067c2a78baf0286326463a803d0efe1c9c3cb8e05025a1f2c0068015041e10da3e7c0cd004a113c03180651a6e2e3a012c7cd00d2346c0a1806300d22ef40128c708f9b03346a488470f9a1f3c5ca8f3f0f9f01a403180651bc62f5a3e6cbdb00d201943e687cf08b2352c61b47cf80d22eb40328d471a0230e426a829d0472329c0a08c7f0f9e34ca3e6c06700ca11442278cdb187a1f3468248479d02211c22280d1017e01a428d8c2d19522dd42174ca9888a30b406880bf0a36112c654842e8f9b137c02c819f0a9e1f3479ec29d0f8233fc39380050efd) (ReplayFast.packedGroup 6 0x6c46f8be90c8a197423e8a7a9dd305b41d185830d5a1c2253dcded1dd229ea499cf5517d2191432e847d12663ba44984f558bf23e8c23e8fa90e223e3c30081f11ea93ea65f486450e223e3c7d3cded1ec52fa63888be89f4719747d189510c0237644aa4fa38e22197423e8fa30db63e9636787050c8a37b44a54fa38cba252436f89438d86250a6e7c3851b9d3e8617283c49f3f121c0b587dd0b061ac435a8db106fa173c15b84b904d6062c7ba80271de13e7636c833c9f2b156c2af8a1e9f27264c4a688f09eeb027c7ba4ca785ca329a7b1cec913193a5e1738e969eb3156c49c4f0584423a426dbc6cf0e09237e46f8981129a29f26a4cded0c8a1c143678985129a2382679c1eb062525fe4bf8c2d9bda191438286c10dbd25fe53d897f13cb1b2c36f494b9296253c2d286cf0e0a191430649279256249c36789010e09023e494808f1bb2252a494cdd9125122ce6ec88b293c307ac74e494d83d6379a258c3f516f212c413c8d48854f0f8c782408f96f20fd46f682a709623524048808f03a636dc679488382d6220637886a70b0521ee36c8f3c86830fd404884b08037180400d894d0e2219743f38f8f06820e1453c892d11022794361887a91030ebc161897d05220bbc188487b8dba30b44f0401b929a1c443f3801b128a3d8c0f8cbd31819006e00d81f106823d64441801b129a07c438887e71eb20e147c7865d10f60ebc161829103d20c4c177888090f73e4c43d4f59929a006c23e8f591f293e6e76489929eb30b747ac4f959f2a0c6418a81e905da0a541c0808d02a206027cac941124a0fd42588f950b893e662d08ed29f2f0b0c1d94f9583d2023414a4f939bb221e24a6c5f912993e461c283ae9f03139427886929e1314c40b78582952f11f45bc49799d9225e21a0c393068126563578dae929b091c23e87111f1e1c5432e894d132a2de454b8a851bb22a0254bcb791eaa3e0460649958cba25344ca8a9714f926564008ec913292536784894d16f237644a84f8f873e1b5c384494d929a20044a54f8d9e2a14ea7c5c3f50a792a5e5608ed7152d3e2629083f50a6d3e1e35a837c9f03156c5488b79151907c60b585830faa14c41f1825b0936043c6c9401b83e21f7400d4f5983fe0a423fcc3d71eb11f9e3fc870880371f9c00d4f6b85de14943504f698ab62262480c6451bd9215e3708900803707c400d83810d52312a00dc01b02e600cc64084a0909b0dec0d68172803707c400d884c902f003440b401b8116122c24387d502de05b442b801b1e99215e5f5885703f20a4265cc6030ad5215e5f58037014e0a4a426c48703e2022c23e87e70e220d041d086f10d461c143228cb910ae37b44264cb997d632e406c4f658d061c12794c55d0db93ace2f286069d53139428d4abf8da217924f5c6e50de1270e25084e5099926e635e8c4a8fc7022c2a283d71d51184635e8da084271c3c7a941e18aca07820f8c1f10fc6084c3088f28926b00c4019827101ae12823f2c0d301aa24d2308c24708fa18447b48f6b1372091c7c389eb13861f941c283870e1a1b5c4c746119ed626e40ee8dad048e11f47b28abf1d663e043088647156d3e064dc8abc957f3e04308861316f2191c2ce8f27157d3d964dc8aba9e533ca47b581dd1b5a091c23e8eb3128a251c7b289429f0f3dbc3518da09e133c244aa421383e21f8c1094f858062376a7c1c55b15193e065bc8ac29eff102c7a14f7d8a1e03627b9c4f90cf900a60148f729ef7062c0758f79838603627bbc3e91de93dd60e3818a9ee703442504f6d873e3db27b8c0eb03153ca623e82471e513dbe38987049edb1b5c3864eb38daa16ac2f24e478aae14e216fc1531c8d084e7b587111d660adc13880350942035428582df04253dae27882b91269213e42786129e4f1b542f249b98d9e1c3c7a98705056e13c449ac271006a12823f1c7e303e226e449a8f269ed31a543094bd98abe28e25e9c55b15212f2619d8a9f835603f40b94935953e091c23e893514ee184432385eb14e524d623e8247153e24d4309859d0d361a7418b853b03d20fa42e7495381d6146a49aca9f048e11f44a98bc9126a184432385eb12612f265e486c117a624e25e4cbd90e1a0e7c765890292a7184c2d285eb12a52a7e53a8abb17922a7a7b1c39f1ea918561c986149e4f26e4123847d1e4e3d8c55d8f679eb61b7a7aacec913353c9e23e8f289e37148c76ec59f18830bbc39549b983e21ae4367870f0e0a13c425083e307ca26e23f1cc410fc5359e367806c988313c428582dd18813206036871117c9310638886929793310454847e385ba1f8a4dcc6cf19011f8e0f887e317920a244dc84a107ae00a426685111de2359a640c6b706e61c224dcc289094200a412b808b190226e26b3c37d0d5210ba640c511047603ba620c52318812f260f884a100520a5c0458257014226e606c87e787460d0238ac6b90e291f8e1bb83418e223b720f8c1f10116122c24380a906821f8c0c585830a621f9c14b81d700a63c9a3f3c7e701d2070c74447e38682121c245816902ca1f8a3f5cbfb029d1f8e05487e30fd60a5a3f1c08b0fc51fae3f382db1d111f9e01380cf04e11f8e0eb81fd1e4d18563898f5487831ae464043418152121c245808b02d6096c0c5858301f606dc35a8d6706fa0e141e086150fce)))) (q (q (ReplayFast.packedGroup 6 0xfbc6b688ab1307162c32e495d92ba3b240144977822625da4bfcecb12c925de53c8ecb12f92576370897712d6363c4c548b3801a22cc089887f02a2297431b8aa11ac62aea45cc021006a1062459c113109f0344371482788fe213a37ac6bb0b563332209c63d0046029420989328de7264c55b86371db62aea31bcaa10887148c53c40cf9292246c2af892c805325f42af896a801b110c31e800d02d600a437d837d06fe1ad4359830b0112161c37984131dfd00a631e8f9f105d0036221863d022600a41f484050816104c06886370e262054006897912fe22cc36086d70dea0df40a88187019e03444f284c909f214f418a82ef130625746ac88b8902b021404580bd019639ea006c0d1001a20545d9882693cb11f40688a070dba2792503ca6914f23ca450849e5960a2a82459c0310a6622ca4e1c97906f503464e18f9501a1270e5348a790aba28424cac087005a0d020c2c0eb1ba5033e49c8bb3129100a62fe86370c7a044c2b58029019d034651e8559152900a605f8028819f18dc31e811310aa033c01780330b5e173c11c823b030a270c0a78e07038e03444ca84cc938732ac09880d31b810616019802f07420e8c098814f0306381c26584cd090a3dea067c4430c7a24cc0c28085014a1abc37a80cf06f5061631e89331386021405288b312fd034626584c5030a146c06b8dc080530344014851b09891f762d881f70b9d033e3ee80cf04c225fa4e1c6b10d6a14cc2e781671b61031e367839311d21d6427b859b018e1e0a4dcc4ef09e218524cdc5a50c8e183a4cac4850a35263e1be837f011225e24c0c08701120dfa4bfc979006e059c1a04905920a1b7a455c8ab154125e6184830b006d2156181839f0dae21541bd492986fe0df404486af125125464ca88e892970e4c1e349339386132a498c4cb01c2146a3c1c1af0f0524a638983931b820dfc493c2b90e0d241636286c7130d1bce0b5844309161bcc37d8e4f17b63702480c6ed0e0d23de06b859a8f170dec3c586b691d31c4c1c9870891bf262c6b189768c6f1aec31b8c4a91671aec18485b10d6d22ae55e8a5d147a11fc6ca48a780ba382a44ac6470ced224e36c8f048f07034c0da8dc083031b4c181837b0f06060243fc303073e0df243dc303073e0dea43cc6450cf119ee164867a90ef0b2433c487583d63212439c2291e7918563878db686cf1854389836690ab1e0c74847f78d8a1b7a00dc60100362aec32e8dd91565006e300801a83030d4479e401b830225243888f8f0302006c35e86f10c7618dc7c98ab08fc71b643e8c5b70d6d06060c0847d0e2217e46168940893f1e0c1bd434187020df415b826a830306043e8801b093e0f5c1f183408fa3006c3b5c6bd18990d062a2855703c1086e359837a83c33d6c36e41818bf20d040c0894903c2334c47841e183022ac2047c34d011d06061a0801b10aa1f440c0801b0fee14a42c1847d03c2226c43a8b791bb2155c123854507d210442e287e303d21dac184821b0b6e079a0c0c52908fa0604371855710e50606294858302a2060418c831511d61a7413c86128fa3006c3fb834110aa1f4444d88750aae21da43ac6dd1aba1b0c32e876a8fa30d0442a801b0fa221dc2ab8d5d0dc207ac43a88ba90ef14a443947d18a52160c0a88a5b0fa223aa42ac01b0fee215443b865d10f121de4f2887710eb1c447c748558682006c294858310aa18e423e89411bda19145f448739eee151242ac151116224943e8c0910301078600681e10fa10e76181839d06f512c631d89b8868318ec4dc801b8c0212c400d87110cba3e3c1a0401b8c02006a3eec7dd04d5006e2fc88730962006c32e887508fa21543228a7a90eb1c447c7849d00da1b0436f8a6f14fe261453685a11ed50e0e181838290e712c449b865d1bb224c2258c5f90c02006c32e87111f1e12c44398aad10ea2b144cd8f1b154d21d625887111f1e197455989e5131d21ce4aa895113ca2412432c5230a422a2a258c5f910ca12c43888f8f08fa21543228fa690cb250423e89010962215631c8be88963006c23e849d093e035c0368d67006a1abc36088650c7609ac1c0815110e6215436e855b11c612c452a4855960a2152439c8731f062ac2439cb050dba2a8a432c01b1902127242aca59096223a23f3c3f507e6281a3eec5b11ebd07c602b841c811f088443d401b88fa006c37686ef0c7618dc31c808f0cba3e3c3f381f106832a044c089e5150907c632e81f10682352453f43418cba25fa0f8c93111fe279449b408f803618e431b863b0dde1bb423e865d0fce1f7404781f11156376445341f183e2298c560834111f1023e00d863b0c721f7437686ef0fce023c43986390c6e11f442a88a50962225242ac6ed1f1e197431c847d116612c443a47dd8fba2194278885490eb224c4f2887e90e7197431d847d10e621d447b87dd048e2002439c8b30cba18ec23e8b791bb2091c3ee8872916718dc42ccf8318191f9e3678f531ace1c1424d861d07c6160c1ba86b6811f05e400d86ed1f1e18e431b863b08fa023c3f3885919a625e23f3cf8f1d9222ea047c6ed0cba18e431b88b3011e12c4494892686cf0e4c3f3408f86ce023c4a548b38cba18dc31d86ed11663e9445a48b38c761974459485981223c240c081510faa2164090401b8bf21c444998f551f1e) (q (ReplayFast.packedGroup 6 0x3e9e26885029f4b015c1054f81820e00da7b4c4ef0931337e35f8cde878318cc1e046599f0219643124e358a2238d21cac1c5072a0f0a44bcf69112d3e8e1a180189e4b168479285c29f43015c6504c6d896e31b26a6c4db09aa138c6a64f9f8ade3112132c26504ae00327cac18702e539ce02d8e729e3f137c78f4f9389a6152c78f4f9189b20f4c219426d88ae12a41b441e584da09a40f286249f0b06540de4f7d81fa30ea7bdc5ad0c4d3de632b86269eef18643784f75870a18da1c4c389075d30662d98bcc96fb1abc356816b16fa30627b5c34d066d35a627081d11ad13d7e310849a9ebb06ec718ce3100dd21061af814e902f205c420485f8d661aac19e4817902e217c36288170dbe217a7adcbab0ba62ef27aac03d0e360a2a40bc605102d3d4e3888f0c9e530bdc1c383289e4b32040f4824705212f3631a8bcc92971c4c4a54d5d8c5e357278dc0a908491fc632087f098a318f46284eff8e1e3bfa1f5c19507d51e7602e879c9ad3174c6b48bac9e0b11546ddc03f00dd1f2e792844f1b321f2c00a80051b753bfe3678705057e3d4a76dc6d50cde1c1a76bc05508313b360758e3a9cff1c1c15c885906fe04040b94bdf85920eca32fc65f17bd39ee24385809c9f0acc70f4e0b87360e6406c4dd38c4e10842f24dc1810a022c2654db7810e022c2c34db589b615bc79a412f825e0cf2057c0db015d365610c81e6805300a44c94d8f806e059c4c742d3852a0a5c169827099bf0bec66f4d67881e13326aec6550c4d3376043808907011fce66e87f3191935267c282689943022c6504cfb836a0df20b4c1690ff133ae1578268940f03045034c8f8086323a654c1ad1bb532861eb803692ab255445a4c9787c6126260ec83717352f6667d8ca104ea33aa4aac90d049225525d7c62b0cb609a2085c10b006d2ae617f8301006d2abe1828aae956706cc0a74aaf860e00da553c4e90a2929ee086803694d702a42644a69978630746024a678d6a0ce24e9c9e30abe274a52cc70303660cda52ac0f901f61ada4f8c1c71ef11fe629885828fab16b431a825f0c4e1fe40b587d50e060dfa3fcc7f90c6a097c05481ff05291fe612f85ad0c6a18ac31384f10ff212624f6cbd9142e1574535498d931a157c2ad8a1c931b299c2ae8a0e896b12d4378495f82d6161a49fc645190117160f485c4927b129478b460b991a32743058c96924f0f5421f49258de60c7a473c3f511cd24463238f5c9207393428248ff8f4a1eaa477c3a302c60df2473c3f31415237e1fa83f313fd22ee2d08bae9163191c2b448598742249c1bd41e18392078242bcc85156d21562da8ca88fc71f8c01b485182d60df2006c11300191e0e38c8fa08de707d410080368c87162c23e857283c30d7c60b40c78c721332006c1e1001a031c42c8a70818f0784063800d156117fe72685008ad33a7433c8275190112ee12386450c1d078608880c70302078425d88551dae238c4a689868977044406381810de607860638abb152a25240f088551325078629085a11329060653c87f714d1047e274859a818f07840c080c7001a263425d8a71023e3b244a044bb801a031c25d8a5b0d722a3438786f10c8617fc42b8a348977003406389ef11d615a455782c9097621447c8870f17661e0c7a940c7818e22c44a288ef03d632142f98ab2916322c453d893e916300344588569154d22c606389f111de21e455c449f8606127c79e40c794aa031c4818a5502c62ecc1c28151030229644588911117607ac6f383130d3e237a45dc93d11fe2492458c5a11162239c45d8a6d11c524462b489111b7a26444a68946922316844af89ed13d229b44884a59823e29625d9c70f1ea6312c2cd4a598d721c3c378800d1766168452a8181022229646ae85691a9135766ae88b09a9327844888879128d29666a4892c9207044c35c81810d9e29542d08a5905da0bf44818d49062607ac6aec8e71176238c29189949a9323744a6897c920724f44818939125a148c73f4a558d72003438786f109762eca4cac2ef1cfd15a631c871489771c3c35c86f102d630b44ca86b514aa161c60c837f011612ec2c585990742062c2b481c701b13336189869d0b8521e61648dbd070a21e43ac4a5586120dcc52a4c818b42183a625c70f0eb213dc7a94995985a26541a0838106fa009c15b83a31eea0362616c597090e1612606c4ef0b352fa62848f7c97b700d429947df87421d6415c87de976718043214aa78e1e1ae43008a8b8c861bc20f0c1e114f705ac0634a6d85de149473f4a5986820e0401880350a66394252ac759057209aa49fc2fd06ae24fa503c0d50a290036088800c93cb19142c586149317035c15c895c92ef080c1ac874292bb1c4c766467b859219ec1d78645070a1d6249fcdb1063d24a62c58385042523fe23f8d630aee1a6c2c5860d0c8a185247ec47f1dd522ce323887683030e7c0c0400d8bf600344a48113001a1bcc49641e1872624a2006c1e1001a05ac43f8f9a915713bc24d41e1822617f406881e090af0fbc6da46f39dae24e2006c5fd001918de2c58708801b003431b8113019e1bcc4958923126e363c49f46f38c6e003408988b3019e1bcc42b88ab1b1e1b8447d48ab8dc223f2379c637022622cc06786e111fd18de459800d022625dc4ae8a5d147a18dc5508abb0de6) (ReplayFast.packedGroup 6 0x351a7a3cf47041533de6738c0904ee33da7a7c63d09161014265468780fa016c7a741ed89d61a1a00bc1d100be09ec020807d0eda005c390871f05ea07b285fc1151f0142f62cc85850b0206b4356870ca17703642cb8669217316142c0838d0d5a1ac44748f6d0e1a329431650b78cc61cec3168635084142d612290b385760892858c3570dd30c7c35786e8a15f167c7694b938d9e2e4a721c3971c8542b684e8708a1570e4c84e88e8a1530e14386504b8c62412a7f1c7131fc5429e2ab8f2ea14b239430288caa14741843588fa880e708f403950a188e6144a3e5c4d30f95427e0c881bca13b1c4c1e383c51c9e1c1a6a2c4dd1a89426e04682770fe542660aa8d9ea12f0aec05d509580aa2fda058c0dd0161424e0288bf6a123195c3f4508f89be151c2199011a0221582701ce030e11423627284989f0b115c718ce311f09422e1548e729ac3112c80744db89b63582844c04d0315421e1ad8c828fc70bec66f87e2a10b18ec5d4508381ee05ca0d1c0f7034605ca840c0dd20ff01340564f458c663d1283ec03504d209bc15c8c36a0f7123c65a50798b764182777c63b1ddd41de32b87068293196c0a44a898d8a2a2283ac1fb068941ce32082969c870bec7d183431c860f1270ac08b09de3852838c1af181933862148ce097af2f4422a8bd6a0df16cc2d68606a0db18ec3208516a0d703b46c050698c7e173a833c6350c4941962ad8f88a0c718d412f862aa0c3123c19340bf817e06140758fa10991417e376905d898a132c82dc0e1015529ae3208a6aa0b313540d087c09f2b03dc7ca4be3982205ec5f14d45879e351282bc0511941415624490538c661cea828c463209f177c7074dbf8d0236fa826c7271ccd33fe13982cc8f3b113c037401189a60644226854b0f3a004467f479d889a06442a5879c9cd7134c2238e6aa09716b42e750499bf61c9c732504783264112819c3d5206538b60ca8e2ca08b0eb40e04e3b81da38ea821c6211fa9410637e86b68c3f1bfc30f86b6a07f1c1435586249caf065472b42ad89ae0ab47104e3b856638ea3cec79d086540f62238c209ca3151c50f4d37864a34da343c6870a35362e7288270894315ec6c584a0a07706c409841a581d2069281cc4d1079e120a15fc2bf187213d401780d89caf135472b503783260a7c3e0503581020a947104df18bbe3ec26b8c46519d908461088df11ccd33f61ed8cfc8f3f35c42e9879f1bde3c726b8c5d3079a138421b450589ae19d42828d71059940ce22f8c389ddf18e477750318e22036432f806d09d21a4a5f0c6d70e220e7c3838657093d2f465f08bd1089e350a5f0c44708962f82817cad5075a2b62816c4d3089a141a734ce6916fd40ae02681209ffb014435d86bd1ff940a602a81209ffb0f5c7fe4fa7894a3e9a750cea1052938ae0cb8e2a816707440594e7d88b239f42834fed80a23fb267fccff0f3a409e00a8432a04b0e040d6837a861b325c24c830d0d6d408e0808170a04300847a3c03508393b162d28ec49087022c0448072907320e42ad88429e2318f47884e9b810a022474d4f11881e3702750c01d005a0b741054c57811602247884ba7810a02247504b8b8c7a20542058dc097133d1c5ff4b8797122e9c5c3827517152e9e13b8279174d30d6044808718692ec62a1841c974b02240438c5697132e245d2827b176102de63380b709910c3601a803306191f4636a87d0a03f00cc2978fb78b0e3edc2c0498f806e05bc4c7501d8112022c1dc47d38c7e10543e9501b852a037c05650198b6207e462842f585ea0c5280bc5f50e81405635d86a50d461ae4303822b0bc9404e2278b269cd3113c5ba42cf9cd20b3a808c7970f65403e0378e939d263e42806c4b701c2139428b500b8e5a1e442b0500984820f22803c97f143540160e89003853a3a8a800c0a1052d3ffe11c8ad69ffb12e420f4ffb844a09127fcc4a71e2d3fde7fb8b6f16b211441218ada9fef112422b8b5b04862b727fac6031fe71ae435e80d09fe31afc35c86bd019e1aec47881eb15613fbe2af8a709fdb1aec35e8e4a92a306a40d189509fd716cc33186269fd30b0c79244a187c615ec2504fe794aa00da7f2c713072e2e327f1c393078933be2c38cef0b013f8612d83809d8300847604fdf881e1512727c4f71c9d3f763318614905f123c4174cfb835e33ea5c8c05b17210bce1798314972301740308b909867016c14d8744804f00d401680270042270a057c61518661d62023c047015d357602a85448b4716cc6ae401784f6005c004876d0e6a1c8403281ef0b460fb42e04fdb809a31823fcc0f70ff10d161a280188cab195439d4fd981120ae47664a678d5a299a003c4e1000d3cde01f83cf09523cda7ebc67109ee1c227eac2b904e13f4e27384409fa321a43f081eb0fd91da6020827b0ed201927e7c5bb0c591e1e3b187869f9b00ec0494fcb81e604aa7e4ce5104d13f1e277857f1e1d3f160d6837707193f0e2b685929f8313bc7874fbf8ada05ca6face510ef1311e14f8df488b7116c6234fbd87a6136421a4fbb807601ba7dcc6c512cd3ede0d7817097cf020403f8be68b97172c7d24fb5806a00cc18683da9f67392414381e69f6313b41ee858c9f5f11342804fad87ae22aa7bdc6311ef53eae37682908f070d7c3c14fa9891e161a796cf2d00dd))) (q (q (ReplayFast.packedGroup 6 0x451e89f8a15059219ec77684ab050621dc0f481eb0c8a245c316914586b61acc18f491f87ea203e8a28eed11a6203c48f51459a06155c1ad8deaa2870d5c6f588218aae398240ec6690c2913ee51f867b09f6148c410881d10ee434c32287590c2a0e142c58bdf105a3bf40c78770a2631ae489851418216181c89fc5b30cc618b2480ca0b1bb22812085c10b12021ae43878f770eb144ce36e855b13f924060858607111b1b54331890121ad222e5098a45147e22168778a208fa328ac507861f945a237c77642df9436376450a410b848e0e14085861f0d721c3c3678df50c6a3a3486b87d113fe268c16f89148fa31f445158885141d1f463e88885134a0b7c48b488587ea3bb44d78c13123d1f464d682df1239187e15b861f04d2078c30387d10dde435a30fc635110a18d437886f920de1892085c2b702161bbc31a8d791f91042e15b810b04d207940f186630c3e1ae4303410b8216019e35c80668217042c442c6a522661892085c25d070a091c37886f90c4a1cec2dc913f0216221c4458885215e223289fd13f182626aa89fc923019e374448f410b8112042a340c5ad0d763d143408cd09f8b026c264421b84be086c8314c3198620ddc7d44c318c66123c3818628905f30c441786b1091e41847e2858491cf286c4738a44811f0e7c047513d8d6e08f640b823ca277041c4924c198cc63062492c81712491bce40b81f50de616e487b51399a4a189289bc5b91ed144d63318efaa267198c30349a7934e156c4d251318c6a1bc223ac03f08e905d6201854482370ddc0ba410b902e046c0854abf8b6618d43168421157d24462d28910800f0aac003512f879a0fea6b4c3cd1ad144b61038296a2571c4c1e451298b1619147b7512798e60032892c2fd1fcd0a2e6fd828aa247134c21951218ada126264ec0a920e5325664a85d31939447e2d986631e4d44763768624a237099c1c051198c6a097c621837f0d521acc37886f91799445e35b83791f9142ae1c989812155445636a906f0cc63bec19f85e4a227205c37951119c1642b26eac35f1ba9443e1148eb2a21b290472a88d0a217189431582b91f91442615b9038a20f0e14856434f8da60d3a306c6470c1a19da882c6d72209150635e8a550a8233fa882c00d073e3722881c8e30ab62372880c4a70f8943fe37583c897db09d45f650fd9ede0ea287dc3d508c203146cf48a780fe229a87cc57b09de325a63bc37b1bb5301e63b8c0702f6315285fc6dd0d2e15d45444e4d89a2129c2808e4d012d337e0458cdf217d43de35b85318a6214bc01b4cdf87c6337a87ac355078543ce26b86750a0d43c66a590290b9d43be2ad8dd0a1db357c55e41d583aa0a8c128445d88ba319a75bc25f1d6d43ae2108de906713d7e2788f5e906702244194e0180fe3802874c54917ad408e0d683752045378602d82a109c23782873c0c101aa146a872c5b90b763f2a306c4a50c193f9e1c9837a919f157c467406380c601247f350e38e221a4c38280e708ee2a9a870c3332165393e3838e4f0e1142762a58f909b37366c5eb4431889610c268ec0810536388264dc0ed0a35011e6988c9b1a5634740238cc48863308401f84308f333ba43cc8f9086873ac41cb834321392fce2648bf30989437e0548641126543760ff90689b2b09742dd8d94a1b742642f250d982a641da70bc0651c2e382286bc6630e7543562d59068a19f00cc0118120a16f2a2436f4db980ae17346dc508183e607f401b478785961e1c0e05077870e3aea838c3f30a79077611581dd051d0a9615482a5196540f639f8225057a3dea81cc6af0d521ad46c54fe581fe40ea034c5651b3e13cc7f28c3900d200843578f6f1f9a1c3280fc6bd02b53f9603485651b3e032c7e54fcd81aa035c0658979155e0ea27e5c109022e00da7c2c5b3216d3de666890ce9e6b00fc7c24f1f8916407a619c0811865196631786589317034c4c54ee989b23cd2740c4a5207107b607681ec9cff134c81e4e778c823a326e4c71120ed36361a48fe48b97076c2e54c6d89ca31b26a0c5471e3d0e563178f7886970d2c1ca4be7831242020d1c183034519563178654835701f45f34177835605da69fc3a11cfd2ebe3178bae85a718ec16945f18da217c24c5c399131520c62cc8ee889eb189431584f5106134962bf907099ff014c6e44bd7832e3f2a5d6c1c507851d1e13b8fcc8a0b01740ce8746808f14140238c048a0b07445d68dfb0e4e01043ce8bc3002e090467a404783a22eb43ba87a10ba639ac68a8e330f0a0aac0f4820d0a0a349425c8bd719ea091433a8cff008d14160e88bad0eea1e842e98e6b1a2a014471987850f620aac1e98e771a7e2f0c67a80db0a092f5e2e98f1d1bf61c9c69f80090f3a2f5a69fc5d31e3a1dd43d087c717af09045e14bd58afe36325e8c2b90c422e625e7c6ad1d012f2e5e58bd108a211342248bce97972f5c5e5845708a62f525e5cd3f08b22f2a5ebcbd71a813cee79d8d1aa1631c5c85850d3858e193c33c50d185863dca867cd6500190d3e2b3834ea19b0d7c4a550cb869242b638990ac9da31aec768406d8b2e01b2864c3970789431e3738c748447088c0f350c5843a08843384bc98dae21fc181839f1791430e1d0837ea18316ac6284f318d763cc2794c64117511f0e1c38dbd1e521f0c6ab4bd797ae) (ReplayFast.packedGroup 6 0x3a3432284dd0c661d6430a8971070a162c1248ef50c962f7c13f882c8aef290c4ea887911a115c6187870f04e615dc29185708c3f24a475d43ed8e1e1ae44d689a91366267c30f89091aca22fc2f981eb07d9187e291857110f222fa2b8c70f03f615c2067ce47193d00a601480cf1426286c30f891712fe36343ec88c88c871a6c2e1461f9436204c0ab897e8647205c30f40cf8052004c06789ab064628cc32189230caa3b1c46c465592461c4c5198d650d4619544168f751c7919560a88153112202a476746438e26293c29188290d7e055c4ba82f71aca23642b48a4d0c2f18cc74645698b4215a472a86a10c8a2fd2191c81700520c8c412861712e61b5c30fc3972195185e370855b14490c8e3898323072e1fa4322867905863912191cecb1f720c8a2f8c7131ac915de4668e77123113ee36b8e4287f3359445b43ed990a26ba014c02907d90fde6a885c3048e167431343ed94361b7c3628a0c805328a400980291356033c4278a4d1d3a07a44ee83f712ea0fb41a2831512450fde17b83871aae41dc72a824702a62364448836d8c8202a414a430d9fd219e213fc27f07f2389216fc1e90689033e52282df0dc500a60148a331512263436e40298a46004c18689ab0c6600a436b83f7019e29242d990d70cc6189c23e82470ae6162c386838506da1a7477083ec819f13ec3718f67019d13ee51b81110be2054c44443f7935600a42918c8503d237641f68c930d92289a1f6c2f1068a248a014c5230c660fb401483f713ba1b1c4e986dc87ef355c1238ecb1fd62922014c96f12ea1b542d990d70cc6189c23e82470ae6162c3868029070a1b7434c836c87db148c2cf83ed05ee1caa1f6c9750d860c8e36e855b12cd0c3651582df1cc1042e15b81e5064637d2009c10b0c02004a126ccb5226e0e52085c24d021628ac4638a0e8217004c186810b07da285c50d847f1bb2285432e858b0ae61a5c36f43ed87ea3e6452689ed1a050d0e23f8dec8217042c00983431436376450a865d0caa375c2d1858b08fa0e1412385730d3e0db21a1c0130bde0c341fa8d031dda187a186c10b0026284c5228523061a290423f8d631ada162c32e8a3f0d8616947368800861b29142918885147e1974321865485bf29140acc55b1441042e4d689b5135226941fa89a71a05004e085801313fe268c4fd85f30619004e0098a3502b2283c46f82de82b328d4085815906850dbe2f98a1482b33e6423f8ded0c8a056430a4343946a004c0858a170fce3bb42f98a468217042c126ca0b13f644cc36289fc82af205c36b83428217004c0858a0f134a204450b8a19101a284c23f84fb142a1b540ab41598b16354c506415788fe3bd45bc8ded07da0fdc126824b0c8a19240ab8d630aee1a7c2c590a906dd055e0ab81591bed13ee7758a1885bf3bd4517410b802628d41fa8ef502162932009c0130d2a1ba416f89fb0f8627fc186c5230c2d0b7e34a80130f861ba418684fb139e284c50a86cf02a2021c1b08817190a07a416f910706dd13ee1868a1300261a543e18a151432283c374870f02a244c446490770cf621dc4b2869f0c8a203c786430d80261a543e18a3507ea0c3451a83f50d2a222c27d8d82911728d41fa86e900261a543e1870f02a2222c77689d691170fd47768d030aae41dc77c896e901f0e141b746e980261a543e186e913451f0e36786b91fba16cc08181af1a161ada34ac0130c12181c2e8880f1116223434a8a0b141227343e189628d2b223400986071116203c2e886090d2a286450d89cf12ca1f0e36387c2911b269434a89a29117198c2d986d5044217946bb8625111a44fc31a81ad074a352234ac0130c0e1a5444588c79466419450e488b82a217c2407c6630b661b543898f6f0e0e06d40818ca91a1600cc35b8f690dde189234ac151145617c633185b3105a162c582913508fa447216fc2ed05e20c7c48b410b8d2a3b4a009c10b0d4e1ab435886b505be1c3c19180131fba198c86b8f85157e055427985f08027042c16f851f002627ec4d186178e1e185a009c2df02161c3c19186a7002644c4407467b9dda19ec25283e4901f3ddc3ac87790fa300c45ed46e9935a1f444d242df82161ad435886ad0d4e0b7c33186e921ae3e1437685e502aa4452374c6b10d5a325c6bb90f901ae0354793870d044243f216fc9010dd20b7a191c6ad192e43e419146e98216147c44583f51dda14dc30fca490ab6288a30bca03140a167c64281e90ae2245417886a10d9227f22b8c35b1c8e1ba227dc5571a050c367768a2c8217042c23e85710d721c3c2f9830d13fe27ec29186f10c2e18542c5857287cb21dc4f28572861b2844186861f14550c36463830d07ea1c3c898880e861b26e424c83e50d9e1c3c35c8a432262234427d89d50de2185c8a187e90619231e4d687d1a15e26ba2b8c10b1aee15c450589fb22661b0c3638a0512c616cc33182211e4d15c60858d770c0e28a433185b31e4e08848038523146a0fd406885368217042c89f91410e1e44c400989ff141227ec4638a050a4615c44e68d830aae14e44fd4571940621dc642864503d207ac31691451229004e89f870f22621f4489f8609146a247c4d28a191192451c4e78817142a204c3678c8503d207ac1b08917063e0d0c17682ff215a25941c290b30d960dbc00985711925)) (q (ReplayFast.packedGroup 6 0x357401b491d874a036248cc25b0521245e48a8545080621f248ac52b10f91f8e26290930991149e293814e8db306d406c466f9d6213dc3f443078db208841a6812f0d7e04543f1412f860e04ba336c66f0cda03621f2c6d7073e0f945e44821904222ba487c6950d6d05660ac8a128e7702a40c546678cca199c06c436386c61cea085c7110cae18bc0858dc89213195c3178dc91d6a1abc355913906f90ba61748dc4920318bc5d4424da10a1af489340298e2200a2085c10b049923ee1af8b8c91bf3f5c383401380263cbc46bca3d0dbe1b1450f449f82a63ae21f2c6f3093d004e009856707c9235646b88d50eb1235e0da88f707512356367870f0e063f5c0698bb291a70b4416d80d891a3030c6bf48cd8daa198c38648cb8e260efc44348c99192232c25384a517f9232e68884ab180123266018d230952344a463c5671e5d230e8688f428497092c64048bb8d9e1c3c30a8eff1176380a1f2c55707c90ac617582b105661c3245fc6b10d6a436a45dc0d50ce121561af8890902f0e4c4c082fd224a378c1aa8dab1fc6252c142805303ae0abc0e281cb020e068c01b826b092e21523e4c2e30f91150640b85409067205c41948b7902e4442457c81721ed14c640b85309123205c855488f902e337a446c81721c9222e40b8cfe910f205c7274885902e420243ec8171f9521e640b8fcc89eb205c27a4855902e42ea427c817215920a640b8e9680e7205c0394825902e3852410c81710a91f8e40b87e28293205c0a442bf902e0afa40fc8171c25204e40b90569023205c67e480f902e3e82406c8171c75200640b90308fdf205c4c747e7902e302a3e4c8171d3102be40b80ae8f87205c7ec474b902e270a395c8171c151ba640b8ecc8dc3205c7c0465f902e197a350c8171b1d1a7e40b89f08d3b205c6504699902e29ea34bc81715711a5640b8aae8cf7205c5f44679902e25e232ec8171de1195640b8e888c87205c70f461f902e34a22f2c817103d15de40b8c988ae3205c5f54569902e1f222aac8170e9514b640b8c288a47205c75540d9902e036201bc817006d147640b852c8053195c12f802886bb08d43494029849a1c12009ca1106ba00a400986cf0e1e246c764896b06ca17cc181839f1f1e287c6f58a370676162c29085570d9215521aec029002628d41ae8deb0e86155c0f486430a710fe60b5887e87ef0bf41ac8c8287db08f45e643e58dc628f2009c0130c0200a21e0c6390cae123c83d8f4503ca1aac1c6c2b71b910d8e3a085e48697195c3888eb50e0a1ab435586d70b0632941ca43478d7e31ca009c34b1432284c1a38029002615b41e08363142e3bd474e80450be628543238eeb1b9a19da1b1c48f0c66435c50a8eed07d214741b190e70b2e0e3461643c18e1e1ae46b288c919a2285c08889e1122d0d8e319848f126214721a5ca1f00520d946f585571b950d1e5088029146a429c5008f89143d0c8e36b83228053213c51e40138026180401442598d5e1acc17f8dc90ef20e52009c013005218e438883471426286c12c88c90fb23a3448b4259802600a41a389a504b2221c0688a0f02a6286c6e890bf130628521a3ca2901a2398217bc817195a195c31c87110d461a9416e8dc90e0a0e5432c8693036a0adc73a42598e22359435182dd193a3b9c0eb825904ff09c47ea82b70e0d096640b87111aca0b745d38ee70d4a1a8c31c86571b92196412c86931c6a1c120abc6390e223a32067c5b31ba500a600980290d721c3c067827f134a284c0ab89171aca0f0446489e1142d055e40b88130d9e0d5c0ab90ad12ca0e1417b8347119239541e08a1684ff033c01486cf002609fc5188a430a460d8c1a58a2512e61b341f2892111760f0452543e5902e26cc4128a31215a0e147438111111d09fe067802900260fb41fb83f9069609fc51589191d8e23321a5c363072e3ac43f48bb314b208ac1a5427f946a09fc1b1868907c909fe29183630e1e30941e083970ad20bc42b8894d04fd15c645b89e112e115a647d82f7115e15a44a243f9802600a406783ed07ee1b3c38783571c861a242b8811107ca23344b48a1d05ee148436685770d42324c517859d07f228b21f2c8170d9e42b41c2852307ca3a1c44443e587ca21f22bbc5a10492183c32385f3145915c640b83570d9e42b43878e4312da0bdc1c283c122190fde4d683c1136222fc45885f3135d0fb6009834700510f962b8896a86df0b640a183c8819f00a438786b90026033c50c8a1307ca245c6b288c903d632141b743e580261c3c73b88c910f2273a067c02900260fb4067834707ca28ac51889d1123223340f5887713c21914517863307ed0f961f28a4311ae334c49043f98c66435c33187411ba50f9629183e507f2230c669890e87f321e429186db115e0bc42f988d319261b2485243e593aa234448e83e510ee0bc423e86450eb20e1488683f9182515c60a9861f1df90d1e38786b91ac9033e2b880cf145628c44e888cd068e25a41c38dbc868f1c3c17d83471d1a0c7c31981e91d3a28ba067c70f0aee033c4ed88d70caa25cc0128617149519563878821193d0fe612386330c51033e06782f70a461c3c746863307f2230c2b489d887f30bdc29183871b7a09fe46a85a10d421b3446540cf8e1e148c06786b90e1e148c251895b07f21fbc43b82c907ca) (ReplayFast.packedGroup 6 0xb64895431b847606aa10fc71918e506ae1a9831b1f4636ac17f81ab0e32261a0d5c11506363e8c3448dab0d2e0bfc1a9874300320d1c12283550356072c0e2821f207a181a10fc21f01b2124c7c243558e2e17cc41b43478032045418d8dab0d660c0417f83530e860b646758553068e3e8c344869706ae004c303866706aa2f2c3a085df0c59199e1ab856a8aa7412c34e83b886af0c6c16c811506a61d0c6d582ff19d60c0435980190aa617cc2fd85d5068e092c0094347882e1a74193431b80320c6c38c834686ab144c0f68c36863707ec0fa8203022a0d4c00c8229046a0d5c83786070ad622741aa81cb038a0c6c09988991f3a1a244928667186e105c4bc435587860f240d583550dda223c3bc862a913b0d4c11a83570ad6080c30381fb03ea045400c851321ce18cc44e8c23039624943338c3686af0d4c6f5823502860d5a505c493116d27066a78abc934f3354667844719b50e4665f844f19850d561aa839103550ae615c82689323189c314808b04790d5e1ab87170791261e17285ef106d25e65e58012859f105c125401986aa0064167813f182d0b3e1aa80190e320b942f782cf1f4625d618f82ff106d0b3e00c85f90026006418d81150e3237540fd80ab0f0608a4300856b01a217bc2fc82e506aa1afc4ba82cf1c1e2f2c37f8bf6859f0b9433983ab059d25d61aa83ab0ce61a0c167496f99122fc413c8cb29223383c1f3401980320d54120813f225500664b78fa30d120d4c6d582ff0d5e00644ba90b1122217ac389884f106e0efe1df898e815b18fc0564911941e2444560801315322a141f98db292eb0064505856a92df0c3c00c82031222283244cc6bf0636041c44c49678bc242620d5c35521ea15ac4c7401986aa259c00c81ab0db603444bc48af8d7e2e9417e88ae92cf080c0d589118db6269c30341ab875606aa44fc4e71935227635f814f0fd60f2487a831b066a223c5fb905e9137039489540ad822a1d0c35f820712ce0a4405680c31b1522662f081551b26426241bd0b50789154e38b8dd50aa63604275861484973cec1258f4b1781005e0e8801720051b3631e8ba88c1712f45d445d58efa383c30a45898bf6004a1b7c24911c106ae0d5836f0ad603441aa87130b1234ac51e8a79157a353c77b896f1561162638989870aa50dbe51e8ab7152a244455e41ab86aa06ac6f542cf9a622f0c67a8cc5180a0aac1678c5c83571c5c1aa81ab06de3e8a2a9cc9b12a60f221b7c1431bbd092e7998447177506ae09c85f30356222444e88991222227a0d5c5f306aa205c36785570e2e154c2ea8eff04263dbc4ba86451c1e19c427580c5137217ec009811506de37a405581ab1426050c0a283c9180e2e4460e8235032a0c7c0e086b505da1d744e085890332092c44d45d58aae1b3c2f985530bf61df41aa88170d9e1c5c00981150d120dbc6ea884f1bd202ac45b852d12ea06ac26789b902860f241208235106e2e443058be3032207043b0875d1c5e1f043258e65178d154e4c88ab5152628ec53b86cd0b4a10a4290855322521752509ca130286431a509cc5302f6300a41bc143028a0f245cd906b106e31d4403845518dd28364a28a1314192856075851885670acc3384a138c0a2aea507ca3914ea15645484a0d95760464505c5fb002617ec5488a751eae2ab234dc5370d3617024e0c9bd138224444d549ff993a0db41578d8a926b32747738f4314d6075c044805707ae203c35081691269277636b89fe85a7277405682d293db0af438348239e22314408481170fcd081e76f820710460c7c08a89ec92fb3b2c4be46c38d861b7a4bec97d0dc528262b58cc4940b02240428294940718ec04480851d420a4a4ffc7110e1127f62928c4082b33fbc0ac491590521a4a3eec63d1e22103c7ef87dd122927ee7d8847a93e30e048129082923300d416e88850c7624624f6c4050d2d279608e810d0fcd278e7a1869d14d5277631d80c305c240e414848c391863272429c71110a5276e39f824492f3269c4bc49d9813a03624d2c2fd13490ba631c82e88b2b13542ca44a189de128240bc111102d046e0d6811a93af0dcc884433186623f924eac03d211502fe04f80be93a7034c69f426d808609b24e8c03f1ac1273e161909a833306540cc4595832a1652250c3e309411fbe4c087ee939b134c7d749c3832a06fa467c8cf11e11d2e4c0874a92231b2448848cf919e237245fc6ad117d26d611f8c9c936719040508f3e93630a5c14a89af85a209c220fc055083d216e03e885a935b3a744f649a98a36131a4d3c5f50dc61b6c08c80d08bcb0e8c1d085e4924b0d6434b86e1006224924c7c14f131e40ea4d2c3592275261e27484eb1df525f64c3897c93473d64496499f89d213ac87e498f81ea053a4c6c409099926260d981b10e11261e2ad8986930705b44bf85850d6a33ea4bfc16d0b0d226e44d88eb155a3a7c54e49798d861b72363cf8314e11b0e36186c692eb06b463d497380a600da4b8c56518f11b1e36286c7131125be31e8e8c91ef034c47b496d818a0baa4b5cf7b077219a424c4969874a19847a9439187220f0a298c5310b010816101834483ef08140fb803692cf18fc89649658186035c28c496393d2156c4f1495b89de2fca494c5110a160362491c0c501aa0732490c03504d107960f28628923f))))) (q (q (q (ReplayFast.packedGroup 6 0x181400983591bd6180485085d50232105c0a2824a82b308f40ac86d7040a0bec0838119022a055435f88690de60d120acc11906b2081c11e815502b217f45588ab7190a07a408a8359098e0c7a12ccdcb14ad05660838119022a055435f8963040616b43fe87cd11720f6481e84390d5e056211ec11902aa0064083811506b21afc2ad825905f61b5c1fa810b10d208f435b8d8907c60d144f98dfd142626a4322861884b30964301825900f6046408a81070ab6055400c835913e6210c50988a9190a1864322883b03d200641a9886513221bb418f86af0d66380c606862c90cb1cfc432483b822a00b441d48a9939222a455290d9133123f64bc8a6484b3045408c81070ab60d64303820784b2081c18f455b8bfa1ff447e88b90ab525ae850824a804b27dc4cb8ac1138e009447948d9949223644598a4c90d320fc4358835215e21a241ec9231079258e20b801301a215ac28989748567234c15985990e0923f63fe896b07ae0ee247cc539114922b60318a6f150a294c47e8a82914b261454288e1004a26ea41ecd851079089611290b313d921ce355839490cf0e1c460449f958e299454d88ad1552127c4e54843908627da424c8f91dea23ca422cd6b1bd21c1a421caa3114a271c86c8996907b380c0d387088f9b1ff42fe8ed68c3321dc47841e78c32285a0acc7fd0bfa079c76b88b907ae05620aac15520ea2412249c4930cd218923ced0bd217102ee05d870482ab05542f58155040a1b0a37ec03d0f391b861ed87cc8dbb1bf47b486248ab71a740acc2690cd61f5a0aac1550bde05621f2c2e717e5056608c81550c060f940f4855b02b21b746e886c5151d0f1e11e83c7006d1b6e50c884280e700dc24b80728ab70554317890505f60d6435f8be10dae32b41f281f504022874114812e87cb0d14482435d81ce0912103c6570c5e1c441ae81f500321afc0888cb9040e0f9408586ab072a37f43bc80d31d6a08ec43387ea87cb1c4432b850b07ca0e543558dc91d5e1c121f2cdfd0ef2034c2cd8eb4840f07d41f28497040d0f9610081f5195a1b820aac1190dc6055436d82df8bea03420acc9ad02b1055648283590222045408383e5120a1b5c08382fb0ab61afc16f8155005a00bc2de87cc82ab04540aa883b806a24920aac90500321b8c36b8107022a0bec35f803707b6055441d43f58dae0e9410e833885bf24142ad86e30db61b1c41c82df022a044478f892485bf0b7c1fa455b8ab60d643a189050dae0e7c439483b8db6155c4b180d11abe440c03d82c91ee611ea2adc01906b2241437181150db6286c1a281f5020e07a436b82fb0d7e20f4017855b0a661adc2ce85c3107643bc422483d8dae00dc11e82a704520ce43bc862d0c8a258c6af88772205156e41e855b1091287611e8037054e1894315866b04d1286e08a86d705f61afc41c8345020e1bca1f2c743174a0bec35f83e494331ac46db49dfa0ee277c6ab4a179bea1c1a067c6330daa198c067905282171c4432b810b0e09033e80b80ce941f1c4463949e78b721b54331815504523c9a4efc24702a2428a4e0c3412106034c13590248aa7091c4cd41e78b5a079c2a949af950a23844dd8985004a279a4cfc0d7044925d64e083ef1a8525b655987ea92a7248c4a9489d9d52132a213c42717f606cc2c14817902e26da432cceb0489213e1f78d14902f277c4bd88db004a298a1b7ca8506de26ea3fec20320950f1e83e8a0a840f16e41e340ad822a07ec103863f09f6320c17f86af0d6a26bc05646e58c6a1b9474644fba0360a421f7c4fb07de29fa263c6b50602131a15cc633064e0ae431243ef87de0fcc52f44fb87e20fcc52942498fc209243fe44c79f6e022c24b8924890b353c51e4439a09618c434e910a86a7034c060835287ff035c4b643c78c5e2ebc31242eb81a60304175435385d63fea055c5130495006638984fb0031018e43285388033044440b8a0f022a1a2449280190bfa1c4c6ea807b142e0d4c21c81fb015622741ff84850daa0f1c06b8062878f1c4c39583c505aa0f1a242c84f116e0e641cd899f090a131a44ec01900f61c4c6ea85fd022a249421c81fb143110e6389801906a61afc6d589750d6a1abc35982d9116e10e444e8a8a94331afc545406381aa121403143c78e261cac06c82b3078e06a43854a178d121c4c1a98115102e37544928a190d5e320c6d58a1b006a285a50cc5b9006a22dc50c86690926419a50cc891109e22dc3bc8a18942f1bfc3bc8a170e55286e3898e40943319a450bc493135116362c6847a942743b45438ac31f1629921face9d0b8e298464283f51501018e1ff8062907320e44314a0f8c060062506c19f18a925d61a2801906a617d44ba4a0b891a0c9a500c235078526a62dc862c9137226c531498794f2297455890af156d018e82f867b00c6131a4bcc3f5150d22761ff848507cd226e5428ac5215e2b0244cca7107de296a447c3f107e6294238bc085011602f406589a88ccf12945004391806610721abcbb71a0a113c680435589ce146a00cc11100310d1e80f841a86373c74751829d1a0d006608c801883570e445d540639c9238fa00cc1ab06a60c6c35f831f0d6600643578fa3027e226c34482ff00c6282c0d5834706a60c6c35f831f0d6600643578743027e1ad488586ed20110d1e1a981ab027e) (q (ReplayFast.packedGroup 6 0x1364710420f853a083a410c0850116132240bcbbf178a15bc5cb480b99762ee468480071a1920260eb801904151ff662186b320c51f7e3548380861b191c18647d383d6006448347cd8f3a23fc631479f895635f473543a9818603041d4479d89a21294742437586ea342a1dace050f2e153c26f902707691e1e0d381a904250e4600f83908e97030c63540af83da02ba38cc4f71d491bde018801f04151bce65f84df198d0926124886e8447096c111453f8a7e15aa0fdc1fb0c2916c631f85b103f2173a28ec6b10fa61472372c885051d14fe36b86bb0b9214fa17ec40f05f908860f4904a83cf24a4264415584420554331911f0dda1bbc77d84f303cd13d627684f48dc30f540fb469d80a6082a335c929018d14fe20a853f080e243a182c89d0a2507ce18281f283cf088436b8155223e198c2fa86350e8222fc0f3448d891a3c6a027c04f20b5167636b859c8b6b161c2cd452b8a5616d2242c48515791966181839f173d0fde1fb803683e707cc6ca46198d22132a2c6cef50b8e3bb44a281eb11e9079624481e48a1f0314287858c8c2f1a2c264402784b6009a306c3a71251170e120823b193916de00e802f083a37022dac403186e1234488459d873e3cf22adc63308061234262440d814a103212ec25d06d9131e2468036820f18cc0838d6f098d041e0b581068a9b147489e45318b2e39ea290c521141a3042290c197033630ba27dcc371a4e099c01b44c7891e257a1adc35b16e90bfe1af82fe893f127c350439b87360e6438c872b10021aac32c449185da07a424844a1814e107224fc2670e950b661af807b05b20a442fa89da86df1e8c66c421b891e418c10d86b106dd124e388862f1cbd055636b8663044217d40aa4491973e373c61544758bea250a21cc597092a1e72213c60300250b8e17182d50d1203621fbc02d1231088e2db822287eb16e424942e98e320ba21f7c6b109410f662dc8a0a82eb14ac0ba43c980b611d21c6c0191d150dbe618882e86cf065c453436386be2eb21adc44b16e1079e86b913f0dde079a1accc3506450d4e0c6859a868b223c44c431f8d3a14c2183c5211d4d0c0631290f90e190bfe0e483c884470c1411142fd93ca41a2101c1c50396080a16fce6f18b90b4e14f83ad0f0d0ace49c855d123509660d780d8847b11bc2b54205813a3dc2101d01d022908061d3891c83eb13ac274870a83bb34941b341558b660d8a014c25f10e600a208ac66b0cd20362088c71307323b6a083c48f1f52161435886f71e8902ae5e98a7480c7195c3178cb50c4a1aac1024025931637f200cc0ab0daa006417e8ba50d7e0d641fb89a5022204543a180350b6a279c45789c0803302ac2f9801905f60554031802506b202ac11086d5025e045435f834503ea09644104025815614a475e83068033044408c80ab00c60d640aa8019190617ac17f83010bde045412c80371e3e077200cc0ab0bde006408c820102aa041c0558025135e17d406890710025018e0aa80ab02320b7c0314201815605542f580cf03bb17d44b141078bd602ae083835b03ba1d0c10081f505fa421c2fd80ab0d7e1f7c6f5870f0d9e155c1018b991ef227c4457859d02321d0c0f485c314e2372c54641dd8222041c1ad823d0da60bec6f5813903ba0cf211ec203020e0d6c05580190c0237ac11e8f1f1ae60454492423d91aa22ea101c1070e1e185c05541078406041c17e815506b208f418f4207813e132a101c977020f044408341578c721c4432b8cad12522452083c0ab02ae041a0a9c2a70995041e08380190156190474d907502aa04544928f1f02a5056646788e120e223ca083c207015605541018f1f020e04640ac8259909620fc41c8dca8407081c36b8155020e04641018259047b07a411e4259868a081a101c155022a0bec05580190d7e080c31e82590b5a1f9c43787e110d62024459887084b31b842e7423d90ae2ac2103c0ab040e055400c89f3138a2af455b88f1132622cc4ef8aba840f055400c8153938a22844f98aa102a641dc4c9406380c629e2102c711108a0e3405d41fb9dfe19c2055c111015507761148344815704641ac80ab0e86080c0ee811906b202ac3a1820302aa261a0eec6010c0a37ac2ea823b082e25ac0094159a2260d12056c3ef11cd02ae1ac80ad1bd6051430285d50bf6004c08c84170c0202aa056c159020e046408a835902aa0064102907503f6320c05686b50d5e0bfc1698869006e258c222807b15622adc642859f1dda23f402282070ada09642ab823d13620774376824519de1244159425991363bac306889504b23732103c8ad0aae081c11ecbe720fe03043f54207936207743768245107a0b444c788de840b0464102860306b20554068856b0bf2004c20b884e840b05540ac80190232081c10285fd13e6284c55b86190c8e2aea102c155040a258a103c01902aa056408c82070bfa27cc0128ab7102e42bc4524207803205540ac811906b203442b589630406081c11e8353063e202c35a82ff0dda33bc21382251f622af44f9851311b2353c4d38d43196230f46a3861911f215343cf435387d214f45428a8306de266c543423d8d5e0c7a103c8ad093d05661ac8159040e1b946f540bb8e22195c05d8dc8840f05540ac81fb022a18d427d824720ea00644f989c51aae264a0acc1590bf6) (ReplayFast.packedGroup 6 0x323c2b6856f02f2046c622453f8126036c7338baa89db3c1465e4413812601646618501094e12945f88cbd01be32dc150841289c701646618cc70126002c5f880db01be03745d58cb709c643cc20d8cc9198240cc3ce8cbc89c72eac63280591986024c246c05b0f5a1ea47178199000601ba20dc09300b2330c8798df11991002e02c8cc3198e135404980c500fa002c60d805d033e1f043a487a90f1a140425184ab094e32f46608d770ada16442a481a58ee63312005c0591986331c26a8093018a030c05e800b18ca038c0d28bab196e00ec0378f170e6212ac3d88cbd21e6104e8198cc888172eac01d8059198613540498ff8801701f402c8cc3198e135404980c308161e8c0cc805b0002002c5d580e5196e104c66084a71c9a120c139827b04ee18246448b991965104e02d8bab00f21d02205c09300b2330c39387a90a0212ac2538cbd19821d04230826c8127016466180c5088a024c6628453089a32f47618cbe865b116c6604093865a1114827832d018a332404987731979024e02c8cc309ae11545d580e501b632dc5f886750956240c049432d80b205140d5416587ae3d7c24d841b196618242e68caf1911024e032823b1911016607080e717e22eac62e80591992039c0708bf101da32dc394873502ca024a0edce27188905965d58165198a00ec0ed8ee300aa1a0c85084a300ca025c644827304ee17344048cb283b71114827416588ae114465e9033197d024e0ed8cc50e521cd4393879700b233240738bab01c22fc401d80eb18ca03b465b80c1065a102c65f816508da32f46a08cc708b6024c756874704e6104a22dc17902f6311407b8b9482cb016466484f90d060592209cc8917a232ca205c05919920f742328c38865b33041968cbf08ca3304196840b197d0cb60ed8cc50e4e1e5c02c8cc901ce2eac02d80e117e201f40758c6501da32dc26c8f91206e151c196440b9982016466480e7175603845f89033197a20fc79b41db80b233240758c65081641440ed440b832a064c196ccc705fb1c0c65d41db997e1cb43b180591992039c5d5805b01d631940708bf101da32dc0ed84d90de633043818d25197631141d6832c83b71c9c03e903719761c0c66383b5055d01660738bab01c22fc401d805903b63b8c03781db197e13842058cc701da32dc15080e71756016c0708bf100fa03ac632872705fa1f040c78c4483b7076c662840b198e016465e80ed196e0a840738bab00b603845f8803b01d631942318741198213742548e25188a0bf462e440b81da32dc15080e7175603845f8803b00fa03ac63284e3032a3862136cfbb1755076e02c8cbd01da32dc15080e71756016c0708bf1007601f40758c6508ae01bc39381db198e138c0ca87c083b703b407380e117e203ac6328059197a2eac01d845700de076c39687630e521cd4717805b196e03140618b3305fa31140bd818f04da1d1c04a80930376370c6608cb3094609cc1d684e121f237f465d8cbf06e60f742328d3885fb1ca439a872700b232f40768cb70542039c5d5805b01c22fc401d807d01d6319417e90370f8232ec0c88c1b01fa102c2548cc10afe3df40bb81790e8e0ddc659440b812e025413b81791c4e32ca17ec4dd198215fc6d341db8e5e1e2439487351c5e32dc1508bab00b632240328ead04f612a40bc817b0596330462281b901ee370c61d84e3198d01660768cb70542039c5d5805b01c22fc401d807d01d63194599845b197e138417e8cc508a201bc39387290e5e40dc3e087350f1232ec0ca818f0322331c6228c1b03b63224756827b00b1076e07e80c1017a2fec198833510220f6c0ed8d910a8215f43e842fd88b632fc27080ed196e0a840738bab01c22fc401d807d1c3203ac6328191055f04e460d42718d721c3c7bc425d904a155453541c782d64462083c1070019059633b8a3a820b116478b404790d20594023873b01ee041404380a90d76071c10484051e9e3c6c15383790fca342a0e3c5f9008e1cec07b8105010e097420987e720d2101401b825b038d097664e82af008e1cec04380f705fa0414054817904e605ac13885b10816090411f85fb047a22520b2c0470e76021c356886903fe3274157825d02ca123424388d2891b29ac291858084bb17e443480470e76021c07b86ab0fe207fc8348405006e096c08281c79bb6030406a87e510dd041608285ad0fe24074104825d006d0416202848c808f050c0e380a90c7e14fc2648f43080a2084082820906da070c64e865509da13c42078f7f0bf60344023453f8bf621c42e1853e90e307fc4da453f8bf22e2c43981c7015205e431f8273111e21c417e85fd060a14fc44ac0d114d121c648285f9171621cc0e180a9094609cc447836d193a0abc665822b0bd62adc3e18871178e0b7c60448719eb60b7c438488f820a0822439c4050b5e4372438cbff0ba62fc2023c23f0456011a437ca6b1e36102c28d486b875e0b0c7a08c9c90d307fc1b6467b84ae0a4a206c6410cf610344f1407382de01ca432cf610c1d215e2e68416909f15fc7b446d989d21b62425c84b109e2e842268ba2909f113c2288c86909731f45ce845918fd211680e83229087356c36f483d907a288c4218dd9144d210e41f85fb144120fe2df8012907b17ac0094209841207e401b483b912e2282417c0610106))) (q (q (ReplayFast.packedGroup 6 0x330c2538cc121f22ccc0af41bb80122eac01d803301260164661806f0e521cb439887350ec61ec43bb8c45037e32f411b84a3094e06ea11bc09300b2330c06080950a02134419641bf80122eac01d809300de1cc43d887290e6a016466180330182323c3ce832c801300cc04980591986030406d80e317e231940df8cbd095600240bc817b188a116c8418cc10ada13441b78c628013036c5f88059198606fc65e84ab001232fc0728cb70126323c39e87b11be63324235904e837f002487d8cbe8013036c5f8807d01c631940728cb70236331401980591986094465e80090946129c66083d71f82213c2b68c4502f6063c0df815d01e608da0dfc4d300c21d6c6ff87550f621d143ae902d058e06fa004c0591986134c08d8cc50066024c4e687ad0f561e6c3d2873505fa002421984138a9608da17ec0db17e2038c63280c1012a0bf40bc817b0ada0e268418c4484a3036c5f88059198612ac4e687ad0f363e4c11bc1351835046e0a2825117e2046c65f8bab0712016466184d3012608dc7dd438984a22eac5f880930a8200cc12880bd018a030c08d8cbf01de31943218cb70f5a128c1288bf100b2330c01984a7198243e40498b3321e633240afc61d208103be5f88bab0076016404981b7083603bc39b87570ec21e9c1618fbb02be1c9a1bbcc4503773f1c660415f80fa016466184d300c2369c2b682fd094e33042bf8c4502f6063c0dd815f07121f0217ec0c1012a3ba4196426d9f761ca43b387270f2e00ec2558e7f1b9644ba128c09301b62eac73380591986046c65f84d301261c9c39887b10a0e00cc08d80dd02ee32f463280df196e01646618cbf09a601840498675199211bc17e8385075a40dc1e187fe82ef037463280df196e036c5d58059198632fc269806101260314061803f0c9a01bc2e887270e6238bc3d187b102ee19cc33a8cc90e0619c465d8609032640d47408cb30c4233020bbc0591986037463280df196e134c03080931f4e33046928c4500fe063c81b81659e1632ec3818cc8823700cc0628b3308d2259c3be404b84e609ec13b8c891966015c2714033998e046c65f803317e2012c63280e301fa102c66040fd81c62eac01d826d00b2330c26a80931e2e03a465b80e31756016466184d50126031425184ab09da32f465983d70936182407e85410ef503f613b829b00c2094465781cf1912203c2a08d1d0336067c62280fd1835012e136807d00c2016466184d5012603140ca81770332388472c87a9083638a42808bab0946129c25580e5198232f465b804b08e205920bbc26d00b2330c26a809308262eac0728cb7053e0a6c65d8cb3091a1eb43d5879b0f4a1cd429f8cc107a6129c7c884db0902153c622856d18360ddc0bb453f80b2330c061862109da019464481d71732410c13983770a7e0262276c4a309563d7c1eb8cbc891b024c02c8cc31666140428384a3094e19cc2468cc08827065402c8cc309aa024c062841b0f5a1eec28084a3094e12ac6608cbd1f863c3a136c059198613540498cc9082632dc0728bab04da3304253850108361eb2136ccc9082632dc0728bab01d201840498059198609b427685ad19f113b62098cb701d231940ca80e51756016466184d501260314327879f197a106c3d687bb0a02164c251856d1e1d106e049854084db319403e80591986024c0cc872704d9104e03e806100b2330c04982a10cea43cc72b87ad18ca38bc071826c8067046c65f8061198e024c02c8cc301be037465b8c6500663304041841319920a8433a8e568827330406d8bab00b2330c66380930836104c65e441b89aa00fc49e441399820f4c04180dd18ca065406f8cb701b62eac03080591986135404980c50186104c659829b1a3a1c9472b879b0ba219cc21986710a8e0ee4662846f0025104e0288cc101ba319406f8cb701b60164661841308360a24271c5cd1011106e5d586fd1911104e0ca806100b2330c26a80930e4e1cb43988e2d0ec61ec428382c7038100ce06e8c65032a037c65b806100b2330c26a809308261c9c3988e2f0f2e1ec468e80330a0243cc65983cb09463d7c664441381ba31940ca80df196e018402c8cc309aa024c59984130a02141c87984a30ce633242468cb31a3a106c3cd8032891b3d7c38e85dd054d106e06d8bab01263c8a019c09300b2330c06f8cb721e6332426a850109461874283867301ba31940ca80db175603140608b3308661f1c2a785d118361c746598c330f6a164c2b68c9709321adc01986d70261104e06e8c6501b62eac02c8cc30126123406f8cb7018a2ccc14f82a1053632ec6648cb30c42104c24d86ff054d104e06d8bab00b213b4661411b80b2330c66384e3023633041ee841317e2036c06f8bab196e0a8414d841b199232cc3d68f5f1c5e13b625c84ec8827331c271811b1982024c20987370e7a38bc3d8841b196e03941364413998e138c08d8cc107ba02f42098bab01ca32dc150829b199232cc7af8621094636b40328c890ff2075c4b945ad8f5a15067178fba8827046c66080b500b2330c26a809308261c9c39887b90f6214042518fc31aed14fe0bd8c448827024c7dd411b80b2330c26a809308261eb43d58e2f0f4a1cd408d8cb701be03941368bf08237024c02c8cc3053e0a6c65d8cb30a7e2fc408d8cbd1f7643ec5d5411b98c6) (ReplayFast.packedGroup 6 0xce005803f00de1ca43b3912f07f632fc1e58cec801700fc222846300de32fc3948767225d002621785128007129c280400180022fc406d8bab00b6037c65b8033198e002c632819500b2330c00484d50006024c06080691966012c1398e6705a61c9c396873119761d8c3d88375038233e462282c71c0101a602d819509aa1d3468e404b80022fc406d8bab00b6037c65b8033198e002c632819500b2330c26a80030d661abc35a80c31666078c134911706e6311465d807f075a311a000c033198e002c632805919861354049807d009614043d587a90f5e1cd43b18069138602540008041007606646448bab046632dc162809880d3002c6328009018205e40bd83888097016466184ab197a002402c8cc3018a128c2538f0f1981002e0048033198e068c622819b0006002c0ec80c1018603142b48bf100fa038c5d5803b01d232dc02c8cc30066331c26a80931f7639cc394829f05420a6c39a8cbb199232cc4eb837304d2188413991011981002e06080c3018a15a45f8807d01c62eac01d80e9196e01646618033198e13540498c891f7639cc13d872905420a6c39a8cc91966440404b84ed1981002601980030d6a15b42c1800902f201646618033198e135400180c10202408c0b88cbb06f20684659800b17e2036c06f80dd175632dc6328c33075a1d8c0e0400b800600240bc902319760404060817106f232cc0198cc70342016466184d5001632dc0728bab00b6106c81a400b800600240bc8101018205c41bc8cb30102408c65d82a50066331c0d0800b1756038c63280692089002e02c8cc30066331c26a8093007639ca004c0ef18ca038c0258bf10066331c00480b50016102c65f80fd1981002602c8cc3012600cc66384d500962fc40778c6501c62eac0748cb7023603e465e80030b2203fc60d833119760a7c004411b8a821eea07fc033198e03142a78549034a32fa07cc4ab0bfe323a077c033198e06540de80698066331c0ca8059198613543ae87b90b25012e02c8cc30066331c00180db01be03745d58cb718ca016c025833119760f0c1d6829f13861d7440290588097037463280db1836427c3b08e2f023500ce001809300b2330c0258c6501de00cc65e80ff175636ec01f87270e521d5439a815f188a01a46478f5d02ba2fc2034cda7046e2fc4026800301f200cc65e80ff02ee024c02c8bab1b761c9c3d18165198602f42b68c6319820f7434b902b00d231e20afc033197a024c02c80ff175636ec39387a302ca000c66180c1020205cc61d815e846f00cc65e809300b2012c07f8bab1b761c9c3d1816518ca000c66180c102f6116c6228cc1020205cc0dfc56d18c503fe0b280330096319400180c101b62fc407f817b188a04041ef8173009204840a28c7882cb012c0b281bf01b6062a0dfc165188a05e40198cbd0006012c63280ef012601646618bab1b7600fc1b587271eba2fc43aa815d81be32dc1d68da7197615b4198815d01e6306a0b2c179006632f4001804b18ca03bc35986af0d6a024c02c8cc301862ccc0b28bab00b636ec1b58e2f17e2037c0bb809d013e32dc88b8f01196633042688d1c82cb05e407fc033197a000c0258c6501de024c02c8cc301ca036c65b8bf10956323c39c873d0ec61ec46f98cc90e063a5465d4033806601dc5d540ef8326064465d8331183500ce0258c6500b2330c06280ff183600cc66280ef037e32fa077c54b0f9500ce0258c6501fe306c0c8806b00b6000c02c8cc3100e32fc26980ef01be32dc0198e2f1a3a32cc0f18165010601fc6608c450202204a0b2c06b009631944038cbf01de037c65b805b01fe306c0c880591986134c0198e2f02ca01ac0258c65100e32fc07780df196e016466184d300b640dc393811a81ff000c06080ff02620bec1988cbb0096319404980bd00aa04e434a8cc5046e05e48148401080e004a11bc19300b2169c661404b846e32f405e80c50186190c65b80c10ad22fc40718bab00061abc35a809300b2330c5998fbb0e4e38dc02584a3094e33041eb88ab0c1203e402a80371116078c6448caf196508de05e80c50186190c65b80c10ad22fc40718bab00061abc35a809300b2330c59984ab1ce209cc13d8c8901f2014c445838d079616fc79c415f8ada057a0ddc1a30ada15fc0afcc631981046e5d580338126399a008c019024100265d5803b00fa024c7394003837632f408d8cc500122eac0af8bf101ba319402c8cc301be32dc02d80330126030405e8b33046e32fc269825119920a8433a90f3002239f43d48c1b000600f481b87c117f6322465d818f01ea0cd462283db111615f47ca425180122eac0498e6702be2fc406e8c6501be32dc019872d0ec61c0c8238cba846f06ec65e80c5037f0f5422f8d9e837700245d5815f17e2016466180df196e00cc04981771b761cc43d890f30f3a332466083dd0bbe2ed20afc1bf197a057c05e80c50066030c0dd8c650c8632dc0048bab02363314049805919863eec73887270e6209cc13d82770f461ec46448cb31cf22e6466486090c423a0466041bf82be02f40628033018606ec6328643196e00245d5804b8126012c738415f817a031401980c3037631943218cb700122eac04980591986128c25384ab198232f47d6860902be332426b82a10cea3eec39387bd0ca5057e251803300b2)) (q (ReplayFast.packedGroup 6 0x134c0058557088a000465e803f1e0a0f3432687270e5238bc702826d17e201fc62281871a4a1a44094907e80ff1f2c2a8819100b601fc07987bf0e3e0be42d485d7055a0ca203ec3b50eba427a02cc001094612ac83f8bf0806705e40c480e4801701f4005814318c9002e03e81450182002c65e80df01ba02040198ee3016e016466140dd801632f400084a320fe2fc425580dd1985020641e800b197a038c1e6808081c701f40a28bab001632f401f806f0e521d9c2ab8dcb07f5037e03e81451756002c65e817901be330c07180e586d62fc2071c179030e31140c7814517560c7478240df836e030400080e3188a039406f87270f4603bc6c085130a3631b466384e7198232fc2518db481df3bbc38a40df801632f403e8145175600fc59980df00dd03960c580e3801632f403e8145175600fc0bc8b33030e2fc406e80950e6e38bc7dd80df885e02da06ec001094612a4503874b103e3302060c07d001215aa05bc07d001632f400080331dc60d54661407d801201f2005c009001601f66628deb01a1002e03e800b097a00242b58b3313d5002e0048145001606ac2c4856a80fb0514004856b0aae002c1f4841700fa06ac29e8a1080fb17dc289400b80aa00245998e4b001600ac49385ab14aa1b440688a0880570064814400b801201541ea84191c96002c016802b1716179c21e400b8016002402a8e4b0b920f545998a550bc210fa005c00900aa392c1ea8419008e002c622807f094600dc03e8cc52066332405b813f026a090463285fb0bf20cfc60d8cb7119e1dbc663805d05420fac66140b78dc240cc6648c89198a073c1ea84a30b7e2eac01e80b70bf217ac19f889f18ce331c6618d4d020902de5d58c89094632dc73287690e622fc43d884bf1cf2330a03ec00902f2002c62281450272050c5d58c1b18ca38ac6dc872d1cca3222005c00900aa392c04380f70fce0f5420c863d0016061c2f580b68017015472583d5083218f400c90f0801314d40048cc30016331406080dd197e037c60d80e301ca2eac03e83d50226053c44481b701de15843d987911c0a1cb45eb8fbb02f903be2a4833f198d01f60728bab0012330c06080dd197e32f478287310f621e7403e40e58012330c0058cc50182037465f80df1836038c02e813f18ca064440c80ef197a03941ee81750cce3302077c0091986002c66280c101ba32fc06f8c1b01c604fc6328819032201741ea80e5848230e465b8cc921e6135c150872281c70174000845308b232f45d5823b048240cc09f8c89196e33240898c6509ae0a8433a819110b62fc43a784a30972335c0418cc081bf002c66280091986037c22c81351755037e00580c101ba32fc07181130e82037a071c42d18f2369206fccc1198e2fbc5148a9f1f3d03760058cc50012330c22680c1107a151c2a58cc7183604640d98bfb123616746d489aa8183002c66280091986030465e8c7901be32fc23d841301b9037e2358bab1e0a1cc43d8879d19823ec46bb85df0946332426b8e8481bb002c0608cbd088a33140048cc30a6a037465f846b1756402c78240dd818232f4222800b198a00246618535202239fa06dc13f18c90306222800b198a0024661853500021024200847108be2eac65f80c117e2044c83f40c19f761cb439887630f6203042a3854b198e306c0998c650eee273462284a7109e3302060d00b1f7502664b681a901b204440e6400b8aca002a04bc469197d002e04b84a30015025e0048cc30a8632f40198535028a2eac01f8f050e521d9c89783fb010332fc1e7807d8e823302019c455028a2eaa005c543197a00246618535006632fc0a287411756330422a803f1e0a12941e7800a8067150c65e8009198614d40008447079a044c0a2907f17562fc401f8f050956002e7958728801300040058009197a00cc62c8aa7197e331c03e81451dc620f42a782ae80fb331c65f8cc508923942019c009197a00cc66083cf001614d4000844508e63314089907f17e2010c25483fb0f1e1e543cb87311f762eac2338135197e427460d4033801600042728515006601a62398cc48067002c27280090aae31e464b8544801311b40058b330011002e019800b197e05d46b8400b806605d46628535001632f463c8449079a423c03e8cc70a12166c0c681b5035e06cc19b8c45183603cc2a5812b0ea61edc04b400b80663314204840f001604d40348baa801712cc66084d9097e1f3c5f8800b00c200cc66284a31836152c6328c1b03220424089814f047609046448cb70082019413d87370e663554708903705362f5c65d81db1965002e019800b0c160202049ce931f7502066628cbd18f2361c0d18133198e311460d85491b363502019c4a3006501662f68fd28067150c65e8145175614d4000856500663b8c2738f511fa5002e251800b198a05d402c8cbd18f201f42328cc502ea016465e8c7900fa142422285450a6a32fc1e6808118362f3c2a58093198e0ed43d98097920a158a049cd871da902068478da3198d01f66768cbf089220f42a585471836331c0d9811e80b305d466284bf0812103c02c813519da306c5f88cc50dda32fc2a5823b0482322414b8cb704f6238a02cc00116662eac02c8cbf00d31144009405989ce317a025c4771755002e29a8001028a150c5d58cbd001600cc77184e70d19) (ReplayFast.packedGroup 6 0xc0c04c8831073e25a436b89dd186a0e0c7a989290fc60f840b7865f09921314201809b006e077c7484099860618e4034800d0d4e36dc4bf858106f60e74381892907ca1a4a026c639012a013426484c500a20fa441080690c02180c2f780931062004c493901f083a0e4401a852f063e161c4af85311e0e228c414856b01a21a4c04c884910960d5c38183ad17b102863e98996813327e477a89f6809b18043018095012618e403485110d1e1a0c0838831009a3af429489290b0e0e840b782c1042e02642a18618813305d448f40979ade160204ac63901263a3400d857f0fbe056a026ca3d02b2013454a8f571561024e049848f0c7202544408487011201a437886a906820df467d826112521c0c48a40958afe1bc435f801a812718e437880890c721a9c35486a312fe024c26488591251024e353895f0d7a1afc2c3816f205501a631c809300d2260c3888ed11cee280c16e8095052e0a440508257106624a4349409580d218e438886f11da239dc50189830126025412b828903cd025616e86a9140618e4149837b014214b4349850b0bc901a604986390afe121c0348095012e1bc204ac6a905ba33ec1be83810c3e02842888094812f0b74034848b011618e444282971f56029c12d803680d3024c24584870afe022c31c8031003e0c2c3f78cfb0702187c2b8825701420a5c3358711003e3b4430180688127024c784881b0b021a9c2978097014e0fda04bc9830c72132430b867b1251025631c8293052e031c12d880e8127086c00c801a810718ec0b5885316fa1c4435482dd00da220c42885e50e060814349408184ae103200ac18b2112038400a407f92d21c4431c86930c1a3c3203ec0350046082a035ccaf007a386a034c34703e101660558aba80973d6c5e3404380b206040258a730032010c49640598be60602026c60114f2013400c892c809b1f642fc8a70809717ec5384043999a3bb46ec8a790d7207ac46e85bf0e1e18145088d65068900ae3898f12802b13048368c60802333a481b8780801704541f640098bde3f4a001c08309a212946bd4001801611140018015197a004400481790002128c25b8bf100860da4025400180060044272800100561462019c9a3129100ae0018b33085d002600880030002002425b907e8013002c0608015197a002c0018465197e11145f88fbb0e4e1e5c2398cc51a82331c39787890e521cd4035801109ca00040048c89005614642518e7100ca09cc4b78cb70caa0bac0d481b3108100ae339868f0d0632dc66482a11c110026005800300221394004800100a6111400c85fd0c06048428c80310946082c1398e708023000c0058069005604d45d58015197a33041e78003001611142328cbf09b200445f88fbb0952024c39385470f46331c24084e9036608c2008ccc10016000c2328cbf09b2005465e8001005604d45d5803f00b6020c2228085002205e40c4818718ca31140378f35031e1c9c66387c109d206cc14c80d880230134004802b01ea0042015ccc1002a32f4001800b088a306c239846508ee331465f8bab0a9600fc8074015800611b4005400589ee0362001c033197a330c00580030266306c00284d3002900160198cbd00fe331400580050a96005622f8cbe800b000c0028cc7006632f402a8cc3001611140048001166600ac65f8015033a065c65d8c4501ee060c0d183d11e9230ec7a6856d0e860edc66084c30f32129c5f8402b806632f422f800a802b01fc6628cc3001611146ce80150e4e00ac0378baa805704fc001c00b00f6000a00ac7971c0a10cc00a812a8007330c6328005198e00cc65e807f001611145d5802b00fa2fc47dd8059029e1cc40d987b108b63304268800280fb000483f84a309723304268828c80572eac6618c65000a331c0198cbd001611140bc805900562fc202cc03b1f761ca439687350ec602546ba877709460dda015c179175601fc6628cc3030e31140c785a6800b01fc6628cc3005605e40028c1b026a2eac03e805918c901f60028133183501660ca85a6800b00ac0bc8cc309aa01fc662800b088a067c2a4807d1756025c7028059025631940028e3080fb00ac0bc8033197a002c2228461197e01f406d402b9986135403f8cc5001600ac6328133183601640408097888a413202cc549033e38143dc90e90b2231142b681a2805701fc005802b036e3b52015c033197a002407a802a806701fc6628cc3001611140198cc709aa025c6328099183604d45d58f051e6a1cc40bc87b100b23a1204cc4d50a9216543da878d0f5e1d9428080b7213d025e6618033198e135403f8cc50266306c2a48097033e31140d1856d0b2204fc3dd8bab1c5e3c1204bc033198e01fc6628cc30266306c8748d990e5a3c14040c13f175500ce0408c65027e0004004800b00fe0fa40408c650266306c6628cc3175611ec0198f0509e61c9c70287a3037631143df83211bd6006441c90cf01322ed2040c3e900fe3314661800b00122ccc04b8c1b036604d45d5847b1e0a3694393872d0ada1e8c5fd87630f9a37ac0408cc1107231141ee8fb10af61ddc2ed8bf1009a1a5204bc00b012e030603d8baa812f048c03f81b700d6053a03fc00b00fe025a05bc17900b102062798d25035e33040df859a80ff002c23781391836050c6328cc3028a2eac3e5854f198e)))) (q (q (q (ReplayFast.packedGroup 6 0x66a098c00115ae2c845ac8b5b16be07441e68d6909a610c40da8b6501e21c0c0988b630a9e2c0205ac6a30d5204e419e40b3835a02d40d981af00022c845848b5701662c020d6c07b088a06c40d640b583ba2d8a01cc6a30dd6053c4c482c30fd607d419083851626000456b8b2116c200e405a82ab16ca20345af81f7875e10ea0fac6a30d520ce43f541e583ca06dc16186a30dd61ae406f8887070a0ecc4f941e58d46232a0eec6a30dd618da0d6c1ad0d7e2b5c5808b091cce1c9c04c8e051d921efa0ecc6a3116d072e2e88ad700022c842278e6516b61c9c2ef8dfb1e3a2d920e4c0e9039900e60e8803904a9071e11f86bb0d7a1bbc56b868f0c062d7c0b2845908aa113c5b08b5916b6105c22e8fed0991068e5688add0ba62b9a0cacb5f089e2d6a0c2c15321bd05962c488d682570f3c0ca410d98a204340fb411b84f60b2a009c04301be2aec00c89450b7e181400983f31f1904561168b6082230224045832681af027c0c2818a814718cc08a8621040d0276184911a8017097c31a809d052a3adc16d81fd00161ff4045811a8017097c31a809d052a07f475b82db010e002a04ec085013a028c08d800b82ce058c00540b18c061d2a014c1c70051029e0f388d28097157c0214005800a4332012c0250095025e002894a80971b3c36b8f9b0209009636b897c800b21541c98981000a1c4c0e4802500321abc7f38daf0f06076447d81dd01ae165c1358bef00423d32002c393039607244a880250e2600143578fe71b5e262c0b9803111f609aa002c39313021c4c474870713a60012012c02503961b5438986630e0e0eec1c98c57226a16cc0888097116d00961af8203004a18046c18605172642840a580130baa0b3a012c0df0396071401288630229009610182050032009402581e9046a3f8c0b2404b8fd201ec06f82d911e2072405887e9038a012c21c82e31fc604aa025c1c901621fa40e2804b014e3774095c20f0489029e38981e480971c4c1c9898111220764053870a804b1fa4101820501be01ec2228019156e07143898635004a0f14383870b0d1208d411582d50f921abc09584f30002012c40584cf192a00f415488f100d206241c58133034636ba099c9c703d62432012c1c90c6a02c406f87e9040608140128ab707320e4c6ee81331f62186c4788149171233dc11485d3000104ce3f4807b01be1c4c00c8133048a20dc2108fce826737f431685cb119204ca012c60300f6072c0e481c50e26259450a84e92142207c33781f509d610e438283bf207e0e4c35586350c5a1cfc0128244840b072c38986070cae18bc653820503ea365a101c0df0bf221142fd85fd156e080c28984851ef61f5c697873f1f6200042e98d1a841f10840a4c7f302922fb45fc42058c5e32b484883931bba0e6a0fcc2391401079e38484f70e0d0796383870b12ba029e1fa80a680a307c4028415387b6054a0edc7130e0e0ba439541d986be07644a8894a83b30d7c3e48fe283a71b241834133826624aa03fc68f0d0601fa0e0c2e1200106fe411856a81a7034c06b83990cc225720dec51d03f2088a0ddc63d1acd041e35286bb1d6500460838010836b041c1e441ab820e1dc20d2c1071bc1067608385048337041c4ea4199820e3c2a0cbc107033106560838df68313041c7394183820e3d520c0c1071a7505f6083871a82f7041c72c4177820e38820b7c1071a6505b60838de482cb026471c809282bf06b40d7821282b7231c021815b214e41c20aec5f9084d056e85b8aa10c0a16220acc15904f209ec5a24159963a09dc58f41498fe6273c13c8c90827f177c3034135856e022432e8526826736a44db4059a1da191c02c412b8b2e190a094c4e904b1048e18a84910631041e08380df81be1b8a083c10710c100a6014871105ee359208fc35119c9046e621825f06160dfc1d1800a820f1c3c35c86f100320a02079c0d703c9029631984c5099a0294079410580320262080c0dd013103fe7cd809881fb02a41828f4281f3396c14b40f7806e19e47f040f58c86062a079c08b098d03be6788d09075a31c2013c027001900160d480048187030c72e4051882e1074028907281cb10fc2208035133d038e2bb888681bf037c00c86df1ece11d206fc0191ece0aca06ecda90125036e14d81d3049d034602683c0818f115c6dd40c18cca415205bc1d1063502ae3568300814f1aac36e40a1807a0a2c107409b8aa60dea04cc0990142246a04cc93901362524797856701323d5c02140a1813618144a4409b8dbe1b1449c40998bf6250204bc8251f0a1c62049c097138a181404940978fee26f2049c093138a1b8c04b89c5012717ec0494097813226aa049c9ab0126271404b80998aba26f204bc0930dc6271204ac8c307d2316a049c9ab137e024c387834f00863d5c4de40938032242c764895680e722f443388c480d3028445e404f8b5e173a026c71100d2041c0268069009e01cc34080531011013e02686391d1a01a42fc807d0126013c5ea86f10d5236c2027c0690bf2013431c8e8d00fa180c5d48639009e07c426240938c723a3400d8096809f18e428681f1009e132a026c5f901260134039c639091e1b6c85190790c5201cc0b6865b029224a47e2404d8c72024c0268c0f0d523f9a026c093012a0264482804c8133180c31c8069001a) (ReplayFast.packedGroup 6 0xf34717805b053a02846b4817d06422e0c07887031702137c81d81771842049c5834011816e012c003800f002200cc236819b0192111403787270f2e37ec02c84450072031c5a88b31169e0f340ac40c7888a40140638b37079a350421a8b4109c21c0c5a140c9801e012c00380b7002200cc236819b088a08b403787270f2e2d6c5ac864d1a8213845b1870316c902ce075865c80b311145938b25079a350421a8b2d09c21c0c597403388ca012a008c04b08ca02dc0258445000e003c01c86bb0d4a1ae435e86ef0d7e11b40cd80c9107202cc019806f0e4e1e5c0928245069a241443a88f1052e0a440708c6d056e1b6431280590021049615d822d024a053c07581a701b104960d8833317f5032632284f90d721af433b90ec816f012c00386b915c6119456e80b70e06037c5728547152902de0258465016e05bc0d140b780961ae42fa80b581be2ada025c00f0d761ae40b28b8f0c0e174405b8ae3159e012c56d844915ba139c2f180b480972b3c57180390d761af43778417097e0a5c02540b78d761ae40078b8f0c0e17440b2813109ce049435d86b9001e2e3c30385d10262139c7618165000e2e3c35d86b9001e181c2e881310bbe178c05b845701922cdc09fd049200902de273805b00722d545c18b3f054202dc00b876d1c662be43d280e1201a3fb428b8b7b16e2128c6a284dd169205dc0c6861e8263059401c86bb0d7a04c409f816c82df08b456b4007800e11cc5c78006818f00e45a890051671001e00385f5018d05660e88f18818f031c00385d1001e00e435d86bd02ca04c40ac8ae302db2d545ba844b16e2105c25f8af916c2005c1168b3e82b3059401c86bb0d7a04fc56a8ad915ba0a7c030844915b6105c25984bf09462b7c56484d9008209ec6aa819303422b343af8ae4827f059401c86bb0d7a115c2288b6f16a2105c25f84a30ea22bda098cacf164e114459541259656115c7618b24819300e456a8457169d031e00386a30dd6177c38340b58072146c28989b301c2012c5aa8b3f002e2be2025c1650d7a012c7f840078d461bac003870880232ddc5c18b73170a0f3470e40078d4a1a8c37586ef000e022404580c90c56237a003c00f016a066c27c86bb0d72181c2228465027e031c003801100de1c9c394872d0e5e38bc3d187350ec61e2409284a309d20194098829f208e2c5c57484b716323ba4417856d06a504c625186a30dd62d9c5b48af3079a12dc5b584d91dd2120c2b6860911ee237a08dc1eb1225004635c80390d76181c2518465088a003c0cd8adb159a2b6456e8acf205e0a7c0c9813100c20f3456484b715be1364417801102f605b43cd87930f4a3ef41fe88b10905001e007819b0d761ae430380c70072001c5668ad9159e40bc56b822d15a2046c3c28e331a6e04dc565411b853e058408d82731fb62b22003c6b90d76181c232844509f201bc3978789000e04965938b23161a064c67481a50ced001e35d86b90c0e111403787271bf6001c58a8b13045a2c3c69b813715f5001e35d86b90c0e1114037872d0ec61c9c70284650d52411c5b38b69079a2d5c1168b350142001c14e818316da03c409b8b0302de04945eb84d916162dac2bf81af0e3a31da063c03908e6003c5a78ad516aa2d3458f80c70e4e37ec5a5822d166234dc09b8afe827f1ae435d8607088a003c01c86eb0aaa2594251813f15aa071c5778fbb1ca6056209fc6bb0d72181c232800f016a066c0d6813f164d06b600780b503361aec35c8607088a072c03787290e6a15544b284a308e611943758065036a2dd40d68af6836b003c05a819b027d06b60da81ac83971aec35c860708ca003c05a819b027e2b720cdc19b15b60114567413f8aaa259425186b90d76181c222800f0dd604fc567806f0e521cd40ac8aeb038f06d470341598aaa00e43e28159056a0504122413f8aaa259425186b90d76181c2398445016a003c3758131027e31b40da81ad15c62dec03787270f4623dc2b68ee8836b155405488fb11a106b606f86b90d762ac435e86b90d7e06b209fc4a30d721aec3038473088a003c01c86bd0dde1afc14b8af515922be41e6806f0e521d9c1fe813f035b23c40f58032827f24141a68af082631ae435d8607088a00e4377808d04f6019414b87371c5e3eec4788ad7069a1b0a05ac6bb0d7211b4303400f8472003c5ac8ad70d761af435f846d10ae07c425180b500fa09cc16f400f95ae003c35c86bd04520004098846502ca115c2b58b6082632d9435d86a50d461ae48878b5b088a001a007c039045204c435186a916962b5c0008b5b007e0a7422583cd02ca01bc2fa84730e4e1ca45b087971a822d8c381833916ae04fc38e8b471d06003c19280f11c462c0209fcb6115ae112c01f8b5d09b227440c4818d0a962fec58041318d761ae4232813e816b2d6425f8af0807308d409880b500721a3c44f419b807e00f45924131826208fc5af4131848200e40b286bb0d7208fc11581cb038e181a05ac0390d1e07b480a40ad81be02b201cc6ef007202d411a8a04816b08fc01c80890dde1a94045862b0d523374042801d005a1aec35c86bf04162d1c5788b210bea092413c8dd90fb502ce3638ab0807308d4115807b047e079422286b90d7a00e411e846908e602cc05a81311626000456b8b2116ae2d6c5af819309a6)) (q (ReplayFast.packedGroup 6 0x18e4459806e80f327dc4fc89e1122500b631986410c7a181400c834906460d640168089003a3f44124820b191901c6320860511e101be56189e1128d01ae20480790bea143a011c021004616f2032c40f1e222794086855b186e0f6487380a280b7195c401405984960592025ce8f048e3b9414840418006313201dc4ff02c900e61f981648067037c550815b0bf62a72018c0031ac9005e0128890801f345c0ae40098b7600c41338309013a41844264003800601ec7f9800f001100460738070801f000c35c86bd08f215aa004c00304862d82003c0e709d63b62001c0111fe6003c0038009000600e437586ef209e1a4a004c009000f001c0b286bb0d7a105c4238016800f001c5c78b74800f1af435d86ef0b6e0594227884716fe000c3418b830a22001c27486a30d521bac35c80df03b601fc38385e5212e17bc59f85d3156d001e00186a30dd63d9400340179fee0d6a004c009000500463018002800f001c00180390dd61bbc349860302ca413c0088b8f1cd100460018603000e003e35c86bd0ad62b8a003cff50007000c1a686b90d7a1afc4be80fe8007003c01c8007000600cc0b28065002209142fa803900b61aec37586bf0d4e399c393872f0f1200ec1d583c521fe375417f81c516be000433a829d16ca0b2c381801704e62d8c2c086f709aa05cc7008b0880771cbc3c481e900761ae435f8001053a0b2c020804b1bb2244a025c6bb0d72210c66989f680831aec35c8ab71de627d201dc7271bf607a402d86b9058e00ec0db800100822adc76582148083376435d86a30d521ae435f83b1190a0e144a783391bce265a01dc2c705921cbc3c4872716be2c4c33a819702c22d945b1870316ad003e003800300ca0044019800f00760a74733872f0f120104166403b967a2c3c025803f00762cdc5768ffd1cce2cec39884d10655012e037872f0e621e243d88ce919f22cd45a0870321e62d0a007c141001d010606f86b90d7e251c35d8cd31585003e35c86bf128e00e400380030066019400886bb048a000414e8e670e5e1e24166827301be2b0c05081cf129a0842001c0030d721af456b8147001d00f606f8a86801f43b45714003800e003c01e8adf00ca2b8456d801115a20a7402f803315ae050409b8acd15960644001403d8066059400385f5001e27ec019816500ca001c57085f50cea2b9c38e8ad31ffe2b3c13a8039002209143778291001e2b6c568805f0d72155c2348add11e2374402c401789e2022c0ec400f9ffe004401981650072117c00781a315a22b742e9800715c2134c23782450bea2b3c35d86bd002e11f47fe871d07ae2e1c5648ad3008200f43d585010946107a01ec1d11c521c8402581d4802f0d340038ae109a601940088ad1053a017c0198adf07a6005c891879b028204dc01e8176802f2b8c353854b0a8e2b2c5728cab036613dc2da400f80660594008845f15ba2b4456781d100ca400c00b877515921e84007403380ca004400380390d761a8c35c86bd088a00cc5708ad1053a01ac56d8417094602dc1228acf0c0e07442e89003002e1db43ba8e331bde2b243d287a11fda3ff456e810715be134c22683d3105e3ba421b8ae30b1e2b94381813d15b2067456540b780663ffa035c0331ffe001c0198ae1088e2b7435d86b9088a181c2ef8ae709ae17442298ae300ca00445688039048a2b3c09e8181159606440a68acc8067001c019844500d608e45af406b8d761ae400386070ba2004459e8065027e2ca2019c44500ca004435d86bd08aa113c0198b371672105c7f68db92066128c5768b1b16860a8433a8e168067113c22a803304722d6435e8db916b500ce032829d08b211542228011000e00e435d86b9048a181c0358033164a2cac7f69033100e04f45758b2f165a2bf426b819f0d0d01ae2e8813e80cb001c01c8ad500222cc401c8b531696051c09b814116aa2bfc58880cd032207da02cc3e915c2108c2698e6b08f61e6c09e814d1a3a00f65658191159900460038011045a2d7a008c22d045200e40b780110d761a8c37586b90c0e111401e873f00ca2d2c5908b4700b20954035829b16ca1c9c3978609057a38dc3c486711fae036c16580d504a5019601c8229002205bc01e873f16422d2c13a8b46807b037c35d86b90c0e1ae455b8b2100722d2c10c821d088a1aec35f80b700ca00f4164811b13ed019601c86eb219100f601c8b4b0cea2d9435c8ab7088a2c8412a872f0f121ca439a803d0d761af405c82cb01e223cc06388e101922bc48578064818f1c0c0638b6309aa0622064c03916961a8c35486eb06762d5c0f38709075a06cc06440f1964200f401c8b4b0d461bac377829705221c745ae84d1031206340638b5703ce0eb4064c5691625031e87087031602067c5b140b980722d2c35c86bf053e0b1c5ab8913073e36a44d040b784aa1cc43d8803d0d761ae435e86bf128e2a1c56181eb1e5a02e4857850281431ae435d8ac30d7a1bbc35f8fa510da2d6426688fc802305bc00385e30021016601e86b90d7e19d44a382a10d763cb40f580df1585012e6f681ee802317d411680108067404c5944011832a0592007cffd1f7a2b7a003c04b08e61a8c375800709d613a43824007816e012c2228007001e0044595846d08ca2dc40198115167d00ce01e803916aa01bc393879716ea) (ReplayFast.packedGroup 6 0xa608884fa8043198c36a802a80371804007c041003617e406f80190bde02d400781c110ea0712007c5f901be17bc00780b4803717bc05a87110bf200c425880df0036003c0e5401b80321c44018801b0bf2037c2f780b5215e07040c4859f03a606f200dc01b0e22093401280210c7617e4041802901be1c1c0b786450d0a3c92010c01b0e22093402085ef016a006401085f901be013485781a5034225340cf404d81420702010d1050037006404c85f90232018c010801b009a180406f805b001e02860e2894d038d016e2f786010169006e30085f90bde180c0b280b501be016c055801b0e06018c01083a1074604643888d17036618e4494869310520b9c4ad405b80c6046400c805a803717e400d83e901be0494102401b8e22006c38280251202028200dc01900c6008432b801b0c8a195c341867f02de00cc2fc84c501be0d0c0d940ab80c600844848601014317e408c801902de037c74e809901be07ac0ce4063826a180c0b281190bf217bc3888f0d073e010430080b501be345c031406d98e21b9c63f4063803207140c48ec70381016e06f819703ca25340ef40358032032420e40218c02006401080e502de17e43178657195a046401a80d100c61aac2dd805b1b9201b430185991052124c8718aa70752045434e824480c703441ca806319d609a4058849280c718bc32b8625092a0e540688cad0bf2075c0318dc91d6a02ac01285991052180c76080a080c70e54131862f0cae189406880630e0243e40634063824e0d2a01ac11901ca05bc32b862f0e22018c08586ab072a189405d80d3006a42347b484990d263ad406a8d3c81a709a43bc88f71d6902ee65380d312424232031c0e502de32b432b862f00c60b9465380d305d2142c0ab839b06c5018e072816f0cae18bc38880630d260b5c5f280ba80c70464072816f00c61c4409840e5803217e406f80e50bde02d430181651a2e01040e040e582ba046407280e70bf2037c2f780b50ed6345c0e240e781ce17e406f8ec702e5039e08c85f901be067c3018165119e41c2072c9e101cd02862a28145028e0912010c5ef0e7e08ac114820305220082039c2f105de060a010c2070c06059411685ef016a006439f802103ea07540728ce0804317e4103816f0406180c0b280df0bde1cfc10680b50e2201cc0f0820f004205dc05088750b3e05f43658d170bae3bd40e2864507d21c141f7905c82ef05942f780b50b3e1b0443a817708521762107c22d045208ac11785ef0e2220da103c5ef0e7e1c441ca86ab0b760892039c5f901be17bc05a820d10ea05f43658072840717e406f80190c5e05bc04c89e1040505ce0b98182840718ec10685ef016a06140be86cb00e60bc410183850f05080e2f780b502fa1b2c106832880e70614178817d00e60ca20a9c1c103d60712041c4b10c06020c073c5f901bd020e0b2808301ce05bc2d180b50b3e17041f9804281cf3bdc021408385ba020c12f82b7011218ec38883a31e52009410181531001020e0d9860302ca097c2fc80df07e2081c0b78373056e022431d820f010610ac38883a31752105c012880100da15ac07080e7027d083e31d85c5052d081e12f816f0bf2037c2d0824700663afc0d942059dea05ba101c16f0bf23a7406f41fd859e05920fbc5eb0169037e06f8ab08267037c09940ff81be03fa034c0df00d101ce06f807283eb037c4aa41f381be258a0f8c0df090907be06f844283db037c41a41e581be1fb20efc0df0fe9077606f885c83b7037c43141d981be2a520eac0df1275074606f89a0839f037c4f941cb81be294a0e3c0df12f5071606f88da8383037c49541bd81be295a0dac0df14c906ce06f8a5c8363037c45041af81be244a0d6c0df1219069e06f8906834b037c49b41a381be25820d0c0df1309067e06f88e0833b037c478419b81be23120cbc0df0fc1065606f8abc831b037c4c9418981be26da0c2c0df1181060e06f89588303037c3fd417d81be22f20bdc0df133905de06f88e482eb037c45a417381be0bbc6798ab082df037c55d404f8c7a1014027416982d200ca076c30300dd029602a80a480ff3274320836d04b605347a180ed00fe03f20a6c403029905b632084c90942131207cc10f13c502060b181670152190477380f9010105862c0803282b715640b24159805a181a0a9c1e90381053e3208c35060602a40358003029b104434c4141986a0c0c0de86f4827f2f2c23d8164827b17cc2ea40038006054a09bc0030a9904d60018dbe8263000c25a41278006087a092c003141d042e001810a8237000c15341198006214a08bc00313fd045600183bc821b000c2f841098006222a083c0031b1503c60018f7881cf000c84c40db80064252066c003102103260018fb4818f000c7e440b980062fda05bc00314a9028e001878a8143000c0ef407f80061a2a03dc00307b501e60018da080e3000c378406f80061ada016c60500de00b4482406f823200b407f406b80060c0c00680a90dae0fe40c2402d822601bc204802d1b8201ec1a68565111a045c48b854502ea01ac10c81f314ce2f3c348905d131a12241c781350c4d01be204802d1b8201ec1a68565022625c408b8109122e15140ba806b12661a5410c86b10d223ecc4428244805b037c2fa86330c7a181400c8ab700e200b403c8abb0c7a))) (q (q (ReplayFast.packedGroup 6 0x430a013c0ab030603cc37d8f86803f021c06880f28017000c00d800d001611f400f86b300f2012c312401f80f2000c006800b08fa007c013837d005202d400c8062804f0124001800d004e00941338ca303de006c0a885750b161c34025c645032a067443b81ce8093002c23e8003003e02d400c800d0772014a005c00b0006009c0f7800d0af205441bf83810d66189c014c6f900e1002e001802703de0094006801b0ae6162c474857902a200a403285b907ea1894322800b0bfa01242e682390096131406b851a8093013c2e781f107d219dc25681b48017000c123802703de007c005804880cb009c00181ef0ae6162c2bc815100520994044800d00ca1acc33c86250cd20102032c019004e000c0f785730b1615e40a88029003e02d4006837d00e21be4031c7d700a7037c0ce805190ea0262024c0b50036006406f80991dba05f4034817b1aa2068a020c69f211100a6013802511d2002c00f873f0006003413382650112006c38e86230e1a0e8c1b9811b0092448401480530081012624480d9013e1a7c0c54041a2420574062817300c600a40248055048a051c09f4029816e364a00fc027004a000c0068feb21ae11f402081ef0ae6162c00f88cd06e6046a00fc003004e01040f78019001a006c2f590d708fa308c7f5802500a2099c33185b3003e19e401480fb00dd007e00f80c10ae615e42c58151119a422405980a480a3037c23e85f503e202b40a985c68083000c006801b0bd6435c01380e7028100de24f80370df605a2013c00b0006003400d80190c22009c7f585eb0132037c123803303d609f402082c91bce05ea020c94d034500ce001819c804f000c0ce810500060034308801b004e037c0ca81cf059217f403281f10cf9002e001887b186a002c006826710fe059c36b8303023a04da005c003001a002c7b680330dae0e7c18180a310fe059c055811900f6412c1148e908067000c1cf800b003200344668099033a037c013c8750169002e43f80ab02a2162c41680428007002c019887f02a202ac43d82470006061c3228f6d0b16044c07c4003806621ec12d8257048e21fc0b3830311de1b5c61a839f001618240138641015201ac0a7840d0006033403f80508067010401983a30742009c00580190132020405580c7017e062c0ed869e817f02144ec40338016006404c8027010202ac019818302d2021c045810f01ed020606f85a103b214944ca818c80832604020824704ae096c0408285050e01fc07480f5017d03e64168827039503d600580190132009c06f819f0156031c07a40e98082091c12b825b01020a1403f80270016006404c86af06fa068405540bf83121c3203fc981004e037c005807f004a02fc49f870c817f02fc39d81670a4603e205fc0e904b902060208115193a02fc12b89810016182407e808104ba06a406282308103020449a40fd993a02a4320825b13021cec02983790d42000c08980248103190412d82571302006c075816502c602043e180fd0e1a0534012416586fa1abc38681c30dd102fe320825b04ae2604055837d0e76014c18580bf04ba059208ac041048e002c00c8099004e037c0d080ab06fa1ad408a41a181be091c0cfc5a116f211fc0e38a6d0379062601380df0016168425d8040830f009c06f8c81001501061bf837b02c602ac357804103121bb40c3829283131c24053c1e7046101061bd86af06fe058c4c080410dda029a020c37f0082089c0c382948083006c1bd86b30d5e0dfc05581631302009c06f800b05a2234c16d80410e1a19b4278880d016a29ac0cf830d036901060a8801b0b160104277871914d602d40cf8dc70379002e005816e82cb05a4019808701ed05062fa81f2822b2a5c0794027808e1f540c4802703fe045436b830310f63db41238165016a43542f4814100f63b5a0b2c6451d1e05ba025c513009504562fc81890faa00640b78099008e17ac05a85a5033e071c4fe81bc809707c401ec1651a45009e3ea816f008e162c0138113009607b2013c115004e00f40fb404b9a6a010a01ec5f90b161f540b7804b08fe3bac69a803c80971f540b785f9008e06d4323804a804f18fc3ea8ba9082a101c37d80270d3104563ea816f038211fc02385f9022a02340d081f1095d06862f4819f016904560e087d5008e04542fc81a50341070602387d502de17e40da804b0c8e07da0d2c63f03fe0dc20d0c8c90bfa144a0c4c01901321f5402380ab1e62062437d837d0d6a0bb435980f31f5a0c4483441898156060c0b4803301161ac41f18188833f3b140cbc6470329012e02385f90c7e06d42f581ff009602d20c4c63f01ee082402a85ce830702ac08541779d3a05ba0b9c0d5018a032c27a415b82b6372a0b5c0391b6500ee4a3803b03810456277811482cb34b42b78c5282a712b40a9415d89ca44820abc4e9046104d633480e5018e40fa094c4fd02c9049e2278164824b10a40b241198ada14ca08ac56d093904462b68dda8067160c019410b8b0a00ca079c5870065039e247803281cb125401940d38af600ca068c497006503262458032818f165c01940bb8afe00ca058c57d006502ae0b58032810f14bc0194081810e020203fc02d00fd02862dc852a8107006c46f406380360ac202dc01b03f5013631980f2800f11dc0034041810e04a2015c01b1af1) (ReplayFast.packedGroup 6 0xae40028019002200241f480210aae0c542c6853d125d004e0038021027608bc03b80288023013c010400f8012008400e802f004e2ec2004c01b0012021404580bd01961c5c28d88c91055002604e80090042013c01085571cc2010a004c011000e004c02c800f01c2031400280250036144c004839f0042013c033801700b600540198149003e132c31e804311da00ec475401f80d204c200ac007074a0e7c0338425051e034c0834011800e004c02c800f01c20314012801b0a2600241d2839f074e019c114812f002208c400b8df9002a1b940648424802b001c0048229002601640078011073e03140138067025e03ac00c807d00e200540818108802b008402c804f003200546a54011802601640078005018a006c289805b0c6601c2007c005000e004c02c800900360804007801080270024010813b000e019c03a8077045e080442f8bcf067a01e41f3808680130084003806b209e0014009805902760022009c06d00d2006c00380670186439c0ab8017010500462758072801b006402c88570b9a015c81089e30415002e02e8061184d00261178f6a800f008409c80270042013c01580070042155c021800b1519001e0158005008e00e409280650036007c01085570032309c02e804f001201140c880350a26439c0038bbd001a343c38b803f004a1dfc67880ef1c5e00440ab8703002e34840cc865102b6004c53e401180720014010802b008e049401a801b0a2600640038bbd094601cc275851b01c22ffc04c8f6310ea0b7a003c01b0022001c0394035805600140238021028a0084027806500560064006805880130084027802b000a011c00d814b0012144c0fe40098042013c0a58009005600140238039024a2ef4047806900ca006c00c84a30122024c044808d013e01642b4902117fe089416f824504e63e92004c08f00560014023806900ca006c04080090ebe031c02c9021006a089400e805701c6091201cc02b000a2a3c010804f1556014401c804280a300842ab8db30085007e031802b0042013c021801f00a1005e00d851300d218cc00b401f803e0082038c06900e1010628d8c9b06b9003602a83910242105c04880348013003400440038082000a04fc00d0391027609e80028137047c001409782be000a04ac81d0005024e0068952812309c4001405b80b6000a047c787000502360068922811300344684087801a21e2040c00d1c0501fe625800280f326e400140738c2a000a036c213000501ae3ac800280d31c3c00140678da6000a032c6cf0005018e00689e880a700340e64051801a27ba027c5670005012e00683fe80930d9400140478baa000a022c0030baa049403640219bd6000a006c00306c2003200fc55702d5005e07381350041003600f8017001a024a01dc0391dd900b600189b90a6e340c28f80508057181400140278bf6000a012c0af000500864988512803f2e4c001400f9b021df402c40099c06029c7318230800b17cc001c0050012000c0ed8049005a406428e8fdf03fe06fa004c0090092003c0ce8195000a000c207801f03d2430482580b5116605ba00fc2c9000a000c1418d59011a13e40dd40098042073a002c019013203740ec8019013200240b780df0b42007c4ca801b032a00140c6401f80323c5404c40098092006c0128003005a190440a801f18320284004887c804b037c00c809919a60672010c0250bd6037c00c802100760124086819c8043037c0bb8049021a009401080ce804b006c012835f000601243898891005a1b3401540258032000c02480250fba208c0a181e903f20e5c04c8073062d009602481590007041406e800306be005a001c01b032a0094013819b020a010c0018f8d19a60c641f4822101bd009e0828025000636a40e8865900950096001810500860c3c7c683e9063207a482580df19a6067409181008007006404c816f0006168406f85a503ed000e0218f150005002e01c869a800b0e7c181816f011e026c05a4003800614e441d80190a7604040b781cf003203fc0ee8303073e0c6417a82f3008a3c841bd8151048e05fc307861303721924325812a8007012400f8005000605e400c8025001a06b40e8800b10d60e1401388930d6a0bb4189815503d2045a013c04701be02d464281e90129002e00c8185030206b46de812d03260c6409985eb0bfa02d48698d59025206aa002c01b0329000e002804f000600640d64003809e002c0138002809f00640d781a7070e3aec0a88d57048e013c024873b1dce06dc7cb404f835e069c00d8947070e36f40ba40498006003600c8da90131000e00d800d0126000c0278097036606540ce81b1039e02445ee824710f60122028c0c702c1013e1a68048801b00340498019013205bc00d804910f6091c432808f032e02d2025cec90345012600c80fe801b024c00c865901fd0016764818c80070014001800c807b00f440b81271a3e313c2b78d1880831734033805700321bb4320834f1e8d00ee0f58098806743ac0f1826e8053080419b4005800a18c40054005800a0064001800d001618bc01d801f0066037c2fa80288077006405a80df00a200ca002c01f000900de08c806e8053334c4a381af00763562013c0030c66003200fc0f10dda002e001800d001602ac04e8071003e009c07280290116010401b402984ca)) (q (ReplayFast.packedGroup 4 0x540088417001e006c009801701e608c401e80030081005e0078001000e002c100800900220e448108f02801b001c00580090022019c19780da8017001c000800900220e448108417001e01a400d806700d60cec19b8303218a015401883c68003004400584e909ee0024003807f073e01e420b8001009a30dc0b64001800e00140088021001613a427b8009100e01fc1cf84cf01aa031400a83912042105c034801b00ce09fc00e832f0662000400c80170296014c018800d0096091200ec00b018e00240088391000e019c05c807b004600da00cc05f000e0c8400e8019031e0644608401d800e0c8460f8c4919ce0aac1b3400b800e01fc1cf8079002a0024008902100e602547ea810b00e613ac03f80d5018a0afc03c84cf000e0c84010803d027608bc005852100020064671809b0ade312200cc2a31c19005e0038321182a31a46458c3e802b002400883e90042155c00a802d0085005604b800900220e440348007002a005c7c78170802f00540048011082e0e4400b902100d203c4018801902c21ac400282b900b500660048011082e00541c8801701ce001402d40158012004420b8391002e02c400a4017812e04440488fbe802b005400380110012019c35980da802b004405d8009082e4084034800700ce03b403782ed0062) (ReplayFast.packedGroup 0 0x490056009c0108139000e00345e7800b074e002400289270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27061 : (runProg 6 (evenMask 217) (s27061,get4 s27061 0) p27061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h48 h54 h58 h61 h64 h74 h76 h84 h94 h107 h110 h112 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z904 84),(R (R Z5656 u48 48) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1740,(R Z6995 u28 28),Z1740,Z1740⟩,(R u116 (R u84 Z2710 84) 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4959 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5779,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1893,Z7474,Z1893,Z1893⟩,(R u116 Z2909 116)⟩,⟨⟨(R u65 Z430 65),Z5319,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z6194 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2052 u8 8) u48 48),Z7714,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5469,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6690,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2342 u110 110) u125 125),Z3545⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),(R Z5674 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1764,Z7232,Z1764,Z1764⟩,Z2761⟩,⟨⟨Z289,(R (R Z5040 u48 48) u112 112),Z289,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5821 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,Z7535,Z1923,Z1923⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u74 Z491 74),Z5360,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1341,(R Z6362 u28 28),Z1341,Z1341⟩,⟨(R u57 Z2086 57),(R Z7753 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3321⟩,⟨⟨(R u7 Z725 7),Z5519,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1594 127),Z6788,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u57 Z2512 57),Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5694,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1816 u107 107),Z7301,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z320 71),Z5233,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,Z5858,Z1177,Z1177⟩,⟨Z1966,(R Z7591 u28 28),Z1966,Z1966⟩,Z3018⟩,⟨⟨(R u76 (R u74 Z584 74) 76),(R (R Z5397 u48 48) u112 112),(R u76 (R u74 Z584 74) 76),(R u76 (R u74 Z584 74) 76)⟩,⟨Z1393,Z6438,Z1393,Z1393⟩,⟨(R u74 Z2171 74),Z7799,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3384⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),(R (R Z5567 u48 48) u112 112),(R (R (R Z783 u8 8) u12 12) u48 48),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,⟨Z1642,(R Z6843 u28 28),Z1642,Z1642⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4667 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,Z5743,Z1060,Z1060⟩,⟨Z1848,Z7387,Z1848,Z1848⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z364 71),Z5275,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,Z6010,Z1224,Z1224⟩,⟨(R u7 Z1996 7),(R Z7645 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z625,Z5441,Z625,Z625⟩,⟨(R u84 Z1438 84),(R Z6554 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2264 u12 12) u48 48),Z3471⟩,⟨⟨(R u65 Z853 65),(R Z5608 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z6874,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2647 116),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4464,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z5660,Z909,Z909⟩,⟨Z1749,(R Z7000 u28 28),Z1749,Z1749⟩,Z2719⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4995 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1108,Z1108⟩,⟨Z1900,(R Z7491 u28 28),Z1900,Z1900⟩,(R u116 Z2916 116)⟩,⟨⟨(R u76 (R u74 Z470 74) 76),Z5328,(R u76 (R u74 Z470 74) 76),(R u76 (R u74 Z470 74) 76)⟩,⟨(R u121 Z1279 121),(R Z6254 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,(R Z7734 u28 28),Z2057,Z2057⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u74 Z689 74),(R Z5476 u107 107),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1555,Z6719,Z1555,Z1555⟩,(R Z2347 u125 125),Z3550⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5680 u48 48) u112 112),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1773,(R Z7251 u28 28),Z1773,Z1773⟩,(R Z2769 u125 125)⟩,⟨⟨Z293,Z5049,Z293,Z293⟩,⟨(R u7 Z1146 7),Z5835,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,Z7548,Z1931,Z1931⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z514 u12 12),Z5368,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6382,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2115 121),(R Z7758 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352⟩,⟨⟨(R u71 Z740 71),Z5524,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1600,Z6800,Z1600,Z1600⟩,(R u57 Z2522 57),Z3689⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4604 u107 107),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1032,Z5700,Z1032,Z1032⟩,⟨Z1820,(R Z7333 u28 28),Z1820,Z1820⟩,Z2828⟩,⟨⟨(R u71 Z325 71),Z5248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z5954,Z1197,Z1197⟩,⟨(R Z1974 u110 110),(R Z7596 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z589 76),(R (R Z5401 u48 48) u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u84 Z1425 84),Z6478,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2196,Z7827,Z2196,Z2196⟩,Z3390⟩,⟨⟨(R u76 Z796 76),Z5579,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1658 u94 94),Z6850,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u116 Z2589 116),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4688,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1070,Z1070⟩,⟨(R u116 Z1852 116),(R Z7424 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z368 71),Z5290,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,Z6042,Z1228,Z1228⟩,⟨(R u71 Z2012 71),Z7654,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3120⟩,⟨⟨Z632,Z5446,Z632,Z632⟩,⟨Z1461,Z6574,Z1461,Z1461⟩,(R u76 Z2288 76),Z3491⟩,⟨⟨Z864,(R (R (R Z5618 u48 48) u107 107) u112 112),Z864,Z864⟩,⟨Z1712,Z6926,Z1712,Z1712⟩,(R u116 Z2695 116),(R (R Z4287 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4475,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R (R Z5665 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1756,(R Z7178 u28 28),Z1756,Z1756⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z267,Z5000,Z267,Z267⟩,⟨(R Z1124 u94 94),(R (R (R Z5798 u48 48) u107 107) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1908,(R Z7512 u28 28),Z1908,Z1908⟩,Z2924⟩,⟨⟨(R u76 (R u74 Z478 74) 76),(R (R Z5345 u48 48) u112 112),(R u76 (R u74 Z478 74) 76),(R u76 (R u74 Z478 74) 76)⟩,⟨(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),Z6306,(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154)⟩,⟨Z2072,(R Z7742 u28 28),Z2072,Z2072⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z5491 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1580,Z6757,Z1580,Z1580⟩,(R Z2423 u48 48),Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4539,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),Z5684,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1782,Z7259,Z1782,Z1782⟩,(R u126 Z2803 126)⟩,⟨⟨Z297,(R (R Z5201 u48 48) u112 112),Z297,Z297⟩,⟨(R u71 Z1163 71),(R (R Z5841 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7557,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z545 u107 107),Z5377,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,Z6406,Z1379,Z1379⟩,⟨(R u121 Z2128 121),(R Z7765 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3359⟩,⟨⟨(R u71 Z748 71),Z5528,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6818,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2542 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4652 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5710 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1827,(R Z7356 u28 28),Z1827,Z1827⟩,Z2837⟩,⟨⟨(R u71 Z329 71),Z5252,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),Z5978,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1981 7),Z7612,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z599,Z5408,Z599,Z599⟩,⟨(R u76 Z1430 76),Z6506,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2209,Z3428⟩,⟨⟨(R u1 Z814 1),Z5590,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1669 1),Z6859,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2613,Z4074⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4724,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1075,(R (R Z5768 u48 48) u112 112),Z1075,Z1075⟩,⟨(R u116 Z1860 116),(R Z7446 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2874⟩,⟨⟨Z387,(R (R Z5296 u48 48) u112 112),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z6062 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2019 71),(R Z7690 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z646,Z5450,Z646,Z646⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6614,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2313,Z3503⟩,⟨⟨(R Z888 u20 20),(R (R Z5634 u48 48) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1724,(R Z6961 u28 28),Z1724,Z1724⟩,(R u116 Z2700 116),(R (R Z4342 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4487 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z945 84),Z5669,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1760,Z7209,Z1760,Z1760⟩,Z2749⟩,⟨⟨(R Z271 u8 8),(R (R (R Z5022 u48 48) u107 107) u112 112),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1129,(R Z5812 u107 107),Z1129,Z1129⟩,⟨Z1919,(R Z7526 u28 28),Z1919,Z1919⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 (R u74 Z482 74) 76),Z5355,(R u76 (R u74 Z482 74) 76),(R u76 (R u74 Z482 74) 76)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z6326,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2080 u112 112),(R Z7748 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z719 7),Z5501,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1588 127),Z6773,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u127 Z2443 127),Z3644⟩⟩,⟨⟨⟨Z35,(R (R Z4564 u48 48) u112 112),Z35,Z35⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5689 u48 48) u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1792,Z7274,Z1792,Z1792⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z316 7),Z5212,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z5847 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1957,Z7582,Z1957,Z1957⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨Z1389,Z6422,Z1389,Z1389⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z7782,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3376⟩,⟨⟨Z761,(R (R Z5544 u48 48) u112 112),Z761,Z761⟩,⟨Z1637,(R Z6839 u28 28),Z1637,Z1637⟩,(R u121 Z2550 121),Z3750⟩⟩,⟨⟨⟨Z88,(R (R Z4659 u48 48) u112 112),Z88,Z88⟩,⟨Z1053,Z5730,Z1053,Z1053⟩,⟨Z1836,Z7371,Z1836,Z1836⟩,Z2854⟩,⟨⟨(R u71 Z333 71),Z5256,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),Z5994,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1990 7),Z7619,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z618,Z5429,Z618,Z618⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6538 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2244,Z3446⟩,⟨⟨(R u65 Z845 65),Z5594,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z6869,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2637 u52 52) u179 179),Z4231⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4947,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,(R (R Z5772 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u116 Z1864 116),Z7455,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5308,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1250 57),Z6086,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2030,Z7699,Z2030,Z2030⟩,(R u127 Z3246 127)⟩,⟨⟨Z652,Z5458,Z652,Z652⟩,⟨Z1490,Z6654,Z1490,Z1490⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3519⟩,⟨⟨Z897,Z5648,Z897,Z897⟩,⟨Z1732,(R Z6982 u28 28),Z1732,Z1732⟩,(R u116 (R u84 Z2705 84) 116),Z4399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4442 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z905 84),Z5657,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1743,(R Z6996 u28 28),Z1743,Z1743⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4984 u48 48) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5781,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1894,Z7476,Z1894,Z1894⟩,(R u116 Z2910 116)⟩,⟨⟨(R u65 Z431 65),(R (R Z5320 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z6198,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2053 u8 8),Z7718,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u74 Z679 74),Z5470,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1499 u125 125),Z6698,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2344 u110 110) u125 125),Z3546⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z5675 u107 107),Z958,Z958⟩,⟨Z1765,Z7242,Z1765,Z1765⟩,Z2764⟩,⟨⟨Z290,Z5042,Z290,Z290⟩,⟨(R u7 Z1141 7),Z5826,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z7540,Z1924,Z1924⟩,(R u121 Z2949 121)⟩,⟨⟨Z493,Z5361,Z493,Z493⟩,⟨Z1355,Z6366,Z1355,Z1355⟩,⟨(R u57 Z2089 57),(R Z7754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326⟩,⟨⟨(R u71 Z733 71),Z5521,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1595 127),Z6789,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u57 Z2515 57),Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5695,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1817 u107 107),Z7314,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2821⟩,⟨⟨(R u71 Z321 71),Z5235,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5860,Z1182,Z1182⟩,⟨Z1969,(R Z7592 u28 28),Z1969,Z1969⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 (R u74 Z585 74) 76),(R (R Z5398 u48 48) u112 112),(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨Z1421,Z6446,Z1421,Z1421⟩,⟨(R u74 Z2177 74),Z7808,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3385⟩,⟨⟨(R u76 Z785 76),(R (R Z5568 u48 48) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1653 u94 94),(R Z6844 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4668 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1062,Z5748,Z1062,Z1062⟩,⟨Z1849,Z7405,Z1849,Z1849⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1225 84),Z6014,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1997 7),(R Z7646 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z628,Z5443,Z628,Z628⟩,⟨(R u76 Z1439 76),(R Z6558 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2266 u12 12),Z3472⟩,⟨⟨(R u65 Z854 65),(R (R Z5610 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z6907 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2649 116),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4470,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z915,Z5661,Z915,Z915⟩,⟨Z1750,Z7003,Z1750,Z1750⟩,Z2735⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4996,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5794 u107 107),Z1114,Z1114⟩,⟨Z1902,Z7495,Z1902,Z1902⟩,Z2920⟩,⟨⟨(R u74 Z472 74),(R (R Z5333 u48 48) u112 112),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u121 Z1280 121),Z6258,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2059,(R Z7735 u28 28),Z2059,Z2059⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5481 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1565,Z6720,Z1565,Z1565⟩,Z2401,Z3608⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4528 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5681,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1776,(R Z7252 u28 28),Z1776,Z1776⟩,(R Z2770 u125 125)⟩,⟨⟨Z294,Z5052,Z294,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5838 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,Z7552,Z1937,Z1937⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z515 u12 12),Z5371,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6386,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2117 121),(R Z7759 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353⟩,⟨⟨(R u71 Z742 71),(R (R Z5525 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R Z6808 u28 28),Z1606,Z1606⟩,(R u121 Z2535 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4616 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z5702,Z1038,Z1038⟩,⟨Z1822,Z7337,Z1822,Z1822⟩,Z2829⟩,⟨⟨(R u71 Z326 71),(R Z5249 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5962,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R Z1975 u110 110),Z7599,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z590 76),Z5403,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u76 Z1426 76),(R Z6494 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2198,Z7829,Z2198,Z2198⟩,Z3422⟩,⟨⟨(R u76 Z801 76),Z5584,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1659,Z6856,Z1659,Z1659⟩,Z2596,Z3868⟩⟩,⟨⟨⟨Z141,Z4704,Z141,Z141⟩,⟨Z1072,(R Z5757 u107 107),Z1072,Z1072⟩,⟨(R u116 Z1854 116),Z7428,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z369 71),(R (R Z5292 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1232,Z6046,Z1232,Z1232⟩,⟨(R u71 Z2013 71),Z7656,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3200 126)⟩,⟨⟨Z635,(R (R Z5447 u48 48) u112 112),Z635,Z635⟩,⟨Z1464,Z6578,Z1464,Z1464⟩,(R (R Z2289 u107 107) u112 112),Z3498⟩,⟨⟨Z882,(R Z5621 u107 107),Z882,Z882⟩,⟨Z1713,Z6940,Z1713,Z1713⟩,(R u116 (R u84 Z2696 84) 116),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4476,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z5666,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1757,Z7182,Z1757,Z1757⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z268 u8 8),Z5007,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1126 u94 94),(R (R (R Z5799 u48 48) u107 107) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1909,Z7516,Z1909,Z1909⟩,Z2928⟩,⟨⟨(R u76 (R u74 Z479 74) 76),Z5350,(R u76 (R u74 Z479 74) 76),(R u76 (R u74 Z479 74) 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6310 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2077 u112 112),(R Z7743 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z5492 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1583 127),Z6758,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2425 u48 48) u63 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),Z5685,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1787,Z7266,Z1787,Z1787⟩,(R u126 Z2806 126)⟩,⟨⟨Z298,Z5203,Z298,Z298⟩,⟨(R u71 Z1165 71),(R (R Z5843 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1951,(R Z7568 u28 28),Z1951,Z1951⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z5378,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨Z1384,(R Z6410 u28 28),Z1384,Z1384⟩,⟨(R Z2131 u107 107),Z7770,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3372⟩,⟨⟨(R u71 Z749 71),Z5529,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6823,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u121 Z2544 121),Z3725⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4654 u48 48) u112 112),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1047,Z5715,Z1047,Z1047⟩,⟨Z1829,(R Z7357 u28 28),Z1829,Z1829⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z330 71),Z5253,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,Z5982,Z1212,Z1212⟩,⟨(R u7 Z1984 7),Z7613,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z609,Z5410,Z609,Z609⟩,⟨(R u84 Z1431 84),Z6514,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2210 u171 171),Z3430⟩,⟨⟨(R u1 Z817 1),(R (R Z5591 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z6863,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2632,(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4932,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1076,(R (R Z5769 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u116 Z1861 116),(R Z7447 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2878⟩,⟨⟨(R u1 Z398 1),Z5301,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),Z6066,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2021 71),(R Z7691 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3243 127)⟩,⟨⟨Z647,Z5451,Z647,Z647⟩,⟨Z1484,Z6626,Z1484,Z1484⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3505⟩,⟨⟨(R u84 Z891 84),(R (R Z5636 u48 48) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,Z6965,Z1726,Z1726⟩,(R u116 (R u84 Z2701 84) 116),(R (R Z4344 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4488 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z947 84),Z5670,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1761,(R Z7217 u28 28),Z1761,Z1761⟩,Z2755⟩,⟨⟨Z286,(R (R Z5036 u48 48) u112 112),Z286,Z286⟩,⟨(R u7 Z1132 7),(R Z5814 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1920,(R Z7527 u28 28),Z1920,Z1920⟩,(R u57 Z2945 57)⟩,⟨⟨(R u74 Z483 74),(R (R Z5356 u48 48) u112 112),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u74 Z1322 74),Z6350,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2081 u112 112),(R Z7749 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3317⟩,⟨⟨(R u7 Z720 7),Z5504,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1589 127),(R Z6783 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R Z2449 u107 107) u112 112),Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4568,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5690 u48 48) u112 112),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1813 u107 107),Z7279,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z2813 126)⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5215 u48 48) u112 112),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1172 71),(R (R Z5848 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1960,(R Z7588 u28 28),Z1960,Z1960⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z581 76),(R Z5388 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1390,Z6426,Z1390,Z1390⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z7784,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3378⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5549,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1638,(R Z6840 u28 28),Z1638,Z1638⟩,(R u121 Z2551 121),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4662 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R Z5732 u48 48) u112 112),Z1054,Z1054⟩,⟨Z1845,Z7383,Z1845,Z1845⟩,Z2855⟩,⟨⟨(R u71 Z361 71),Z5266,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),Z5998,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),Z7623,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071⟩,⟨⟨Z620,Z5431,Z620,Z620⟩,⟨(R u84 Z1435 84),(R Z6542 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2245,Z3449⟩,⟨⟨(R u65 Z847 65),Z5595,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z6870,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2642 116),Z4236⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4950,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1088,Z5774,Z1088,Z1088⟩,⟨Z1866,Z7468,Z1866,Z1866⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5315,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1265 121),Z6174,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2033,Z7701,Z2033,Z2033⟩,(R u127 Z3247 127)⟩,⟨⟨Z654,Z5462,Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),Z6658,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2332,Z3521⟩,⟨⟨(R u84 Z901 84),Z5653,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1734,Z6986,Z1734,Z1734⟩,(R u116 (R u84 Z2707 84) 116),Z4413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4443 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),Z5658,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1744,(R Z6997 u28 28),Z1744,Z1744⟩,(R u116 (R u84 Z2712 84) 116)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4991,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5784,Z1103,Z1103⟩,⟨Z1898,Z7478,Z1898,Z1898⟩,(R u116 Z2911 116)⟩,⟨⟨(R u76 (R u74 Z467 74) 76),Z5323,(R u76 (R u74 Z467 74) 76),(R u76 (R u74 Z467 74) 76)⟩,⟨(R u121 Z1276 121),Z6210,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2054 u8 8) u48 48),Z7723,(R (R Z2054 u8 8) u48 48),(R (R Z2054 u8 8) u48 48)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z680,Z5471,Z680,Z680⟩,⟨Z1553,Z6706,Z1553,Z1553⟩,(R (R Z2345 u110 110) u125 125),Z3547⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4504,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5677 u107 107),Z969,Z969⟩,⟨Z1766,(R Z7249 u28 28),Z1766,Z1766⟩,(R Z2766 u125 125)⟩,⟨⟨Z291,Z5045,Z291,Z291⟩,⟨(R u7 Z1143 7),Z5830,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,Z7546,Z1925,Z1925⟩,(R u121 Z2951 121)⟩,⟨⟨Z509,(R (R Z5366 u48 48) u112 112),Z509,Z509⟩,⟨Z1358,Z6370,Z1358,Z1358⟩,⟨(R u57 Z2095 57),(R Z7755 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328⟩,⟨⟨(R u71 Z736 71),Z5522,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1597 127),Z6794,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u57 Z2518 57),Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4600 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),Z5696,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,(R Z7322 u28 28),Z1818,Z1818⟩,Z2825⟩,⟨⟨(R u71 Z322 71),Z5245,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,Z5864,Z1184,Z1184⟩,⟨(R Z1971 u110 110),(R Z7593 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R (R Z5399 u48 48) u112 112),(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨(R u84 Z1422 84),Z6450,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2183 u110 110),Z7818,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3386⟩,⟨⟨(R u76 Z790 76),(R (R Z5570 u48 48) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1654 u94 94),(R Z6845 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4679,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,Z5750,Z1064,Z1064⟩,⟨(R u116 Z1850 116),(R Z7413 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2863⟩,⟨⟨(R u71 Z366 71),(R Z5283 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1226 84),Z6018,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2007 71),(R Z7649 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z3114 116)⟩,⟨⟨Z629,Z5444,Z629,Z629⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6566 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u76 Z2283 76),Z3475⟩,⟨⟨(R u65 Z856 65),Z5612,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z6911,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2665,(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4473,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5663 u107 107),Z917,Z917⟩,⟨Z1751,Z7010,Z1751,Z1751⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z247,Z4997,Z247,Z247⟩,⟨Z1121,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1121,Z1121⟩,⟨Z1903,(R Z7502 u28 28),Z1903,Z1903⟩,(R u116 Z2921 116)⟩,⟨⟨(R u74 Z473 74),Z5338,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1282,Z6294,Z1282,Z1282⟩,⟨Z2068,(R Z7740 u28 28),Z2068,Z2068⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z705,(R (R Z5488 u48 48) u112 112),Z705,Z705⟩,⟨(R Z1577 u63 63),Z6725,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2412,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4530,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5682,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1777,(R Z7253 u28 28),Z1777,Z1777⟩,(R Z2771 u125 125)⟩,⟨⟨Z295,Z5054,Z295,Z295⟩,⟨(R u7 Z1149 7),(R (R Z5839 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7553,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z518 u12 12),(R (R Z5375 u48 48) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1373,Z6390,Z1373,Z1373⟩,⟨(R u121 Z2119 121),(R Z7760 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355⟩,⟨⟨(R u71 Z745 71),Z5526,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,Z6811,Z1614,Z1614⟩,(R u121 Z2538 121),Z3691⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4650 u48 48) u112 112),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1041,Z5703,Z1041,Z1041⟩,⟨Z1823,Z7347,Z1823,Z1823⟩,Z2831⟩,⟨⟨(R u71 Z327 71),Z5250,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1205 u8 8) u20 20),Z5970,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R Z1976 u110 110),Z7606,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z591 76),Z5404,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6498,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2204,Z7836,Z2204,Z2204⟩,Z3425⟩,⟨⟨(R Z808 u112 112),Z5587,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1663 1),Z6857,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2602 116),(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4711,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1073,(R Z5759 u107 107),Z1073,Z1073⟩,⟨(R u116 Z1856 116),Z7438,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z370 71),(R (R Z5293 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z6050,Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z7667,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3201 126)⟩,⟨⟨Z641,Z5448,Z641,Z641⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6598,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2295,Z3500⟩,⟨⟨(R Z885 u20 20),(R (R Z5625 u48 48) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1718,(R Z6949 u28 28),Z1718,Z1718⟩,(R u116 Z2697 116),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4478 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),Z5667,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,(R Z7192 u28 28),Z1758,Z1758⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨(R Z269 u8 8),Z5010,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1127 u94 94),(R (R (R Z5800 u48 48) u107 107) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1911,(R Z7524 u28 28),Z1911,Z1911⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 (R u74 Z480 74) 76),Z5352,(R u76 (R u74 Z480 74) 76),(R u76 (R u74 Z480 74) 76)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z6314,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2078 u112 112),(R Z7744 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z714 7),Z5494,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,Z6760,Z1585,Z1585⟩,(R (R Z2426 u48 48) u63 63),Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5687 u48 48) u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1788,Z7272,Z1788,Z1788⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z314 7),Z5206,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5844 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1953,Z7572,Z1953,Z1953⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z5379,(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨Z1386,Z6414,Z1386,Z1386⟩,⟨Z2136,Z7776,Z2136,Z2136⟩,Z3373⟩,⟨⟨(R u71 Z751 71),Z5530,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z6833,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,(R u121 Z2547 121),Z3729⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4655 u48 48) u112 112),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1049,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1049,Z1049⟩,⟨Z1831,(R Z7359 u28 28),Z1831,Z1831⟩,Z2852⟩,⟨⟨(R u71 Z331 71),Z5254,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),Z5986,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1986 7),Z7614,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z611,Z5413,Z611,Z611⟩,⟨(R u76 Z1432 76),Z6518,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2212 u171 171),Z3441⟩,⟨⟨(R u1 Z823 1),Z5592,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z6864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2634 u52 52) u179 179),Z4211⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4935,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1077,(R (R Z5770 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1862,(R Z7448 u28 28),Z1862,Z1862⟩,Z2888⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5303,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1245 57),Z6070,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2022 71),(R Z7693 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3244 127)⟩,⟨⟨Z649,Z5452,Z649,Z649⟩,⟨Z1485,Z6638,Z1485,Z1485⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3506⟩,⟨⟨(R u84 Z892 84),Z5638,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,(R Z6972 u28 28),Z1729,Z1729⟩,(R u116 (R u84 Z2702 84) 116),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z948 84),(R Z5672 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1762,Z7221,Z1762,Z1762⟩,Z2757⟩,⟨⟨Z287,(R (R Z5037 u48 48) u112 112),Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z5817 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1921,(R Z7530 u28 28),Z1921,Z1921⟩,(R u57 Z2946 57)⟩,⟨⟨(R u74 Z484 74),Z5357,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u74 Z1328 74),Z6354,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2082 u112 112),(R Z7750 u28 28),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3318⟩,⟨⟨(R u7 Z722 7),Z5506,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,Z6786,Z1590,Z1590⟩,Z2507,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),(R (R Z5691 u48 48) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1814,Z7283,Z1814,Z1814⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z318 71),Z5220,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5850 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1962,(R Z7589 u28 28),Z1962,Z1962⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z582 76),(R (R Z5390 u48 48) u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1391,Z6430,Z1391,Z1391⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z7797,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3380⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z5552 u48 48) u107 107) u112 112),(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z780 u8 8) u12 12) u48 48)⟩,⟨Z1639,(R Z6841 u28 28),Z1639,Z1639⟩,Z2556,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4665 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R (R Z5736 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1846,Z7384,Z1846,Z1846⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z5270 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),Z6002,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1993 7),(R Z7633 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z621,Z5433,Z621,Z621⟩,⟨(R u76 Z1436 76),(R Z6546 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2250,Z3469⟩,⟨⟨(R u65 Z849 65),Z5596,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z6871,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2644 116),Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4954,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5775,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1871,Z7469,Z1871,Z1871⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z5316,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z6178,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2036,Z7706,Z2036,Z2036⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R (R Z5466 u48 48) u112 112),(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6662,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2334,Z3522⟩,⟨⟨(R u84 Z902 84),(R Z5654 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1735,(R Z6993 u28 28),Z1735,Z1735⟩,(R u116 (R u84 Z2708 84) 116),Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4447,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z5659,Z908,Z908⟩,⟨Z1746,(R Z6998 u28 28),Z1746,Z1746⟩,(R u116 Z2713 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4992,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5786,Z1105,Z1105⟩,⟨Z1899,Z7479,Z1899,Z1899⟩,Z2914⟩,⟨⟨(R u76 (R u74 Z469 74) 76),Z5325,(R u76 (R u74 Z469 74) 76),(R u76 (R u74 Z469 74) 76)⟩,⟨(R u121 Z1277 121),Z6218,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2055 u8 8) u48 48),Z7729,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u74 Z683 74),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1554,Z6717,Z1554,Z1554⟩,(R (R Z2346 u110 110) u125 125),Z3548⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R Z5678 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1771,(R Z7250 u28 28),Z1771,Z1771⟩,(R Z2767 u125 125)⟩,⟨⟨Z292,Z5047,Z292,Z292⟩,⟨(R u7 Z1145 7),Z5833,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,Z7547,Z1928,Z1928⟩,(R u121 Z2952 121)⟩,⟨⟨Z512,Z5367,Z512,Z512⟩,⟨Z1361,Z6374,Z1361,Z1361⟩,⟨(R u57 Z2097 57),(R Z7756 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3351⟩,⟨⟨(R u71 Z739 71),(R Z5523 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1598 127),Z6795,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u57 Z2521 57),Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4602 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5698,Z1023,Z1023⟩,⟨Z1819,Z7326,Z1819,Z1819⟩,Z2826⟩,⟨⟨(R u71 Z324 71),Z5247,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,Z5869,Z1191,Z1191⟩,⟨(R Z1972 u110 110),(R Z7594 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 (R u74 Z588 74) 76),(R (R Z5400 u48 48) u112 112),(R u76 (R u74 Z588 74) 76),(R u76 (R u74 Z588 74) 76)⟩,⟨Z1424,(R Z6454 u28 28),Z1424,Z1424⟩,⟨Z2194,Z7823,Z2194,Z2194⟩,Z3388⟩,⟨⟨(R u76 Z795 76),Z5575,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1655 u94 94),(R Z6847 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4683,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R Z5753 u107 107),Z1067,Z1067⟩,⟨Z1851,Z7417,Z1851,Z1851⟩,Z2864⟩,⟨⟨(R u71 Z367 71),(R (R Z5285 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1227 84),Z6026,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2010 71),(R Z7651 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 Z3117 116)⟩,⟨⟨Z631,(R Z5445 u107 107),Z631,Z631⟩,⟨Z1447,Z6570,Z1447,Z1447⟩,(R u76 Z2284 76),Z3489⟩,⟨⟨Z859,Z5615,Z859,Z859⟩,⟨Z1706,Z6920,Z1706,Z1706⟩,(R u116 Z2693 116),(R (R Z4286 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4474,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,Z5664,Z935,Z935⟩,⟨Z1755,Z7016,Z1755,Z1755⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z265,Z4999,Z265,Z265⟩,⟨(R Z1123 u94 94),(R (R (R Z5797 u48 48) u107 107) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1905,Z7506,Z1905,Z1905⟩,(R u116 Z2923 116)⟩,⟨⟨(R u76 (R u74 Z477 74) 76),Z5340,(R u76 (R u74 Z477 74) 76),(R u76 (R u74 Z477 74) 76)⟩,⟨Z1288,Z6298,Z1288,Z1288⟩,⟨Z2069,(R Z7741 u28 28),Z2069,Z2069⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z5490 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1579 u63 63),(R Z6754 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2414,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5683,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1779,(R Z7254 u28 28),Z1779,Z1779⟩,(R u126 Z2800 126)⟩,⟨⟨Z296,Z5196,Z296,Z296⟩,⟨(R u71 Z1158 71),(R (R Z5840 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7554,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z522 76),Z5376,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,Z6398,Z1378,Z1378⟩,⟨(R u121 Z2126 121),(R Z7762 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3357⟩,⟨⟨(R u71 Z746 71),Z5527,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6812,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2541 121),Z3692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4651 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5705,Z1044,Z1044⟩,⟨Z1825,(R Z7355 u28 28),Z1825,Z1825⟩,Z2832⟩,⟨⟨(R u71 Z328 71),(R (R Z5251 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1207 u8 8) u20 20),Z5974,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z1977,Z7608,Z1977,Z1977⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u76 Z597 76),Z5406,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u84 Z1429 84),Z6502,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2207,Z3427⟩,⟨⟨Z811,Z5588,Z811,Z811⟩,⟨(R u1 Z1666 1),Z6858,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2611,(R (R Z3947 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4716,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1074,Z5766,Z1074,Z1074⟩,⟨(R u116 Z1858 116),(R Z7445 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u127 Z2869 127)⟩,⟨⟨Z386,(R (R Z5294 u48 48) u112 112),Z386,Z386⟩,⟨(R u57 Z1239 57),Z6058,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2018 71),(R Z7689 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3204 126)⟩,⟨⟨Z644,Z5449,Z644,Z644⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6602,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2310,Z3501⟩,⟨⟨(R Z887 u20 20),(R (R Z5632 u48 48) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,Z6953,Z1723,Z1723⟩,(R u116 (R u84 Z2699 84) 116),Z4321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4486 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z944 84),Z5668,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1759,Z7196,Z1759,Z1759⟩,Z2748⟩,⟨⟨(R Z270 u8 8),(R (R Z5014 u48 48) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1128 u94 94),(R Z5803 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1914,(R Z7525 u28 28),Z1914,Z1914⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 (R u74 Z481 74) 76),Z5353,(R u76 (R u74 Z481 74) 76),(R u76 (R u74 Z481 74) 76)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z6322,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z2079,(R Z7747 u28 28),Z2079,Z2079⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z716 7),Z5497,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1586 127),(R Z6769 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u127 Z2441 127),Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4562 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1010 84),(R (R Z5688 u48 48) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,Z7273,Z1791,Z1791⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z315 7),Z5210,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5845 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1954,(R Z7578 u28 28),Z1954,Z1954⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 (R u74 Z575 74) 76),Z5380,(R u76 (R u74 Z575 74) 76),(R u76 (R u74 Z575 74) 76)⟩,⟨Z1388,Z6418,Z1388,Z1388⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7778,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3375⟩,⟨⟨Z758,Z5540,Z758,Z758⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6835,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2548 121),Z3732⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4658 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,(R Z5723 u107 107),Z1051,Z1051⟩,⟨Z1833,Z7364,Z1833,Z1833⟩,(R u127 Z2853 127)⟩,⟨⟨(R u71 Z332 71),Z5255,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),(R Z5990 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1987 7),Z7618,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z615,(R (R Z5424 u48 48) u112 112),Z615,Z615⟩,⟨Z1433,(R Z6534 u28 28),Z1433,Z1433⟩,Z2242,Z3445⟩,⟨⟨(R u65 Z843 65),Z5593,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6865,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2635 u52 52) u179 179),(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4937,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1079,(R (R Z5771 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u116 Z1863 116),(R Z7450 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5305,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1248 57),Z6074,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2023 71),(R Z7696 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3245 127)⟩,⟨⟨Z651,(R (R Z5457 u48 48) u112 112),Z651,Z651⟩,⟨Z1487,Z6650,Z1487,Z1487⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3517⟩,⟨⟨(R u84 Z894 84),Z5641,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1731,Z6976,Z1731,Z1731⟩,(R u116 Z2703 116),Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4490,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1763,(R Z7228 u28 28),Z1763,Z1763⟩,Z2758⟩,⟨⟨Z288,(R (R Z5039 u48 48) u112 112),Z288,Z288⟩,⟨(R u7 Z1137 7),(R (R Z5819 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1922,Z7533,Z1922,Z1922⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z485 74),Z5358,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1336 u94 94),Z6358,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2083,(R Z7751 u28 28),Z2083,Z2083⟩,Z3319⟩,⟨⟨(R u7 Z723 7),Z5509,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1592 127),Z6787,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u57 Z2509 57),Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5693,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1815 u107 107),(R Z7297 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z319 71),Z5223,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5855,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1963,(R Z7590 u28 28),Z1963,Z1963⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z5395,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨Z1392,Z6434,Z1392,Z1392⟩,⟨Z2164,Z7798,Z2164,Z2164⟩,Z3382⟩,⟨⟨(R (R Z782 u8 8) u48 48),(R (R Z5566 u48 48) u112 112),(R (R Z782 u8 8) u48 48),(R (R Z782 u8 8) u48 48)⟩,⟨Z1640,(R Z6842 u28 28),Z1640,Z1640⟩,Z2560,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4666 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,Z5741,Z1058,Z1058⟩,⟨(R u116 Z1847 116),Z7385,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z363 71),Z5273,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,Z6006,Z1223,Z1223⟩,⟨(R u7 Z1995 7),Z7637,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z623,(R (R Z5436 u48 48) u112 112),Z623,Z623⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6550 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2256,Z3470⟩,⟨⟨(R u65 Z851 65),Z5606,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z6873,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2645 116),Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4955,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5777,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1879,Z7470,Z1879,Z1879⟩,(R u116 Z2905 116)⟩,⟨⟨(R u65 Z427 65),Z5317,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z6190,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2042,Z7712,Z2042,Z2042⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z5467,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6674,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2336,Z3524⟩,⟨⟨(R u84 Z903 84),Z5655,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1739,(R Z6994 u28 28),Z1739,Z1739⟩,(R u116 Z2709 116),Z4423⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27061 ok27061)
