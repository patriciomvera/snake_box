import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 101166210482214) (lf 57349)) (node (lf 15369412741) (lf 117659287601196) (lf 15369412741) (lf 15369412741)) (node (lf 57729259986953) (lf 900819988146356278) (lf 57729259986953) (lf 57729259986953)) (node (lf 17181819056) (lf 1130525565414785092) (lf 17181819056) (lf 17181819056))) (node (node (lf 221195) (lf 954848888546885643) (lf 1071967769371164742) (lf 221195)) (node (lf 16040452267) (lf 13691076684) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 8043699256020504772672) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 747672309632122888) (lf 2105565) (lf 2105565))) (node (node (lf 1812127763) (lf 1144014370239397942) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 8486529180390187106332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 1026940568922259546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 6272568601973985820684) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 981902375839809622) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197695665) (lf 1144008871808679980) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 1130534358420930582) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 81370840432660) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597573) (lf 12080734260) (lf 1071957877793341482) (lf 1597573)) (node (lf 12416589991) (lf 125356405981236) (lf 12416589991) (lf 12416589991)) (node (lf 113813212455107) (lf 9371954895824997842998) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 5682227753418909384712) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 810742500255236140) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460909) (lf 123159932829786) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 9150620994035402981440) (lf 186922681532436) (lf 186922681532436)) (node (lf 9445881521099733975230) (lf 7453277314084833198088) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10182981046450943836164) (lf 136347495383051) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 7084369473998944649260) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1130484879457419272) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 7453250294686092181516) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 1144034161180262490) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8412580087702768582708) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 138001058627616) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 101165136936982) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 14228217940) (lf 104465953325118) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 13422362682) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 1035933474257109050) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147479) (lf 6124994647185017716744) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 98959939239947) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 139653412798566) (lf 12282388643) (lf 12282388643)) (node (lf 14430134423) (lf 9371909869724328706120) (lf 14430134423) (lf 14430134423)) (node (lf 3252619) (lf 8781505937789120135176) (lf 3252619) (lf 3252619))) (node (node (lf 10256777031044682629126) (lf 105562445267008) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956087) (lf 7822284272944942678060) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 137997836943368) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506485) (lf 675621313334919188) (lf 3506485) (lf 3506485))) (node (node (lf 123705863938193) (lf 126453166194790) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 8412697181293080428596) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960523) (lf 1130500274902138922) (lf 7449960523) (lf 7449960523)) (node (lf 3490145) (lf 7453250302382673575962) (lf 3490145) (lf 3490145)))) (node (node (node (lf 319495) (lf 868363) (lf 1071978769453793374) (lf 319495)) (node (lf 3288719403) (lf 126456722931776) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1008926169741606970) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 693629114103578632) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 100059450884107) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1144000075715264540) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159665344712) (lf 1117004865827848268) (lf 123159665344712) (lf 123159665344712)) (node (lf 3260685) (lf 8781650052977196253192) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 954875276826345483) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 9371864818334892130348) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556818464) (lf 1130496974890811412) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408193) (lf 828759098391920660) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 116558702215196) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 1026920777309962294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324271) (lf 138001461477438) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359091) (lf 8191210140623480274976) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548869) (lf 3539327) (lf 8191210143922015158310) (lf 548869)) (node (lf 10847144907794593103878) (lf 126455380754476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 9371864823832450269238) (lf 57729796874249) (lf 57729796874249)) (node (lf 974899) (lf 138003608223814) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 1008892084880637963) (lf 1071978764487606342) (lf 1269899)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 9371900858127027437632) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 747672311913824264) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 109960491499578) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 7084360466799689891884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1117012562409242714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 693631313126834188) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638221) (lf 117654858416139) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545776) (lf 864790088797077556) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258181) (lf 1130500273828397082) (lf 7047258181) (lf 7047258181)) (node (lf 3178833) (lf 7010456384819777716246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 1105978) (lf 8781505956480817807402) (lf 1597575)) (node (lf 1450121) (lf 139650057355316) (lf 1450121) (lf 1450121)) (node (lf 8043708269824413548682) (lf 1035927976967716918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056371) (lf 7010393326728413020168) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 900814492534374444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 139652607492186) (lf 11879686289) (lf 11879686289)) (node (lf 14832803989) (lf 8412634141893413404744) (lf 14832803989) (lf 14832803989)) (node (lf 17249067233) (lf 101164197134344) (lf 17249067233) (lf 17249067233))) (node (node (lf 99516339626117) (lf 139647305891898) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414162721943142426) (lf 8412535047308448284716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 1130494775062216712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 101164465569804) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 123152416636939) (lf 6375596059) (lf 6375596059)) (node (lf 1017928978064244931) (lf 8412616116499787612212) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365720846502) (lf 137999447359520) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 82468741365782) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 14630469643) (lf 107764488126532) (lf 10000343173)) (node (lf 94569476931722) (lf 15301640250) (lf 94569476931722) (lf 94569476931722)) (node (lf 120960038027460) (lf 1144024264971190330) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800631) (lf 7231799291609604079624) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 918833285130780683) (lf 1695883) (lf 1695883)) (node (lf 20669964338) (lf 7895981168451274506268) (lf 20669964338) (lf 20669964338)) (node (lf 1108007568553951382) (lf 8486457149184428113996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3514795) (lf 8191237149027105013768) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 1144019867797536832) (lf 118209782145171) (lf 118209782145171)) (node (lf 96111964126363120197550110) (lf 864785693569187884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245099727) (lf 1130485979237498892) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424567) (lf 7010456383720266088468) (lf 3424567) (lf 3424567))) (node (node (lf 123156108116112) (lf 136347495776267) (lf 123156108116112) (lf 123156108116112)) (node (lf 125907840344261) (lf 8486529193584326639668) (lf 125907840344261) (lf 125907840344261)) (node (lf 58830516477995) (lf 138000118366250) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178857) (lf 8191210137324945391642) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1368199) (lf 17046757502) (lf 882809987549134910) (lf 1368199)) (node (lf 3154468903) (lf 112163608428616) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1117012562409111610) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 693629116385280008) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 8412616103305648078876) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354475966664) (lf 1026937270387376212) (lf 136354475966664) (lf 136354475966664)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535))) (node (node (lf 119857170497674) (lf 1026932871938015243) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926222913568) (lf 8486466138791496826924) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 1130488178931875862) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 909828289731313684) (lf 3547567) (lf 3547567))) (node (node (lf 1482915) (lf 125354795368476) (lf 1482915) (lf 1482915)) (node (lf 56630687899719) (lf 1144014369366425654) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584176538181550126) (lf 138003608961118) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3252619) (lf 87966299504672) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 136348770959367) (lf 999890383050162214) (lf 286739)) (node (lf 12282355879) (lf 100067638165556) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 1130525565817438282) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 42333143932933) (lf 1026906486276390940) (lf 122052770775120) (lf 42333143932933)) (node (lf 1369121227842879504) (lf 136353669906516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 8412697187890150195264) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563509310) (lf 7231889363602151653384) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161207443) (lf 119852807700491) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 7896017206044386557996) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 1026943867457142880) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 6272613637970259607564) (lf 3473693) (lf 3473693))) (node (node (lf 6936696433977169445004) (lf 1144031962425442390) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602263833815416992) (lf 98963160514612) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616135) (lf 137999044624410) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 720658410730946582) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 12885426187) (lf 101166881488944) (lf 1335443)) (node (lf 32438747504683) (lf 116560447045686) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 9372062982216054931510) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056518695862450) (lf 630578721601978376) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980775231620) (lf 1035922481624170540) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 8412670170690432434248) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018049) (lf 101164197412872) (lf 17249018049) (lf 17249018049))) (node (node (lf 810733704834072708) (lf 954868679756480523) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058221) (lf 864785690750566444) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1130507969201946632) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 855760899712466956) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 1144037459983581280) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 8043699249423435006004) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 138001058676774) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211615) (lf 6125039693076896153626) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1155205) (lf 15033524320) (lf 12348686406) (lf 1155205)) (node (lf 3288703019) (lf 17046683706) (lf 3288703019) (lf 3288703019)) (node (lf 120960037978252) (lf 112157300195386) (lf 120960037978252) (lf 120960037978252)) (node (lf 16712130791) (lf 8191029983444245594120) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837190414745734) (lf 1026919677798285323) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12148170901) (lf 8412526031313100505116) (lf 12148170901) (lf 12148170901)) (node (lf 15101255881) (lf 8265123241897275113548) (lf 15101255881) (lf 15101255881)) (node (lf 3211529) (lf 999873890375745544) (lf 3211529) (lf 3211529))) (node (node (lf 117659959222406) (lf 954873077803057163) (lf 117659959222406) (lf 117659959222406)) (node (lf 140200686117039) (lf 900814490588217388) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008928926708973774) (lf 1130500272888872972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440955) (lf 6272613642368306118676) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 1144050654123114616) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 1144013269855191092) (lf 125907571875973) (lf 125907571875973)) (node (lf 876589) (lf 138000118644778) (lf 876589) (lf 876589)) (node (lf 3391851) (lf 747685504442744864) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205138888510980100) (lf 774704907143184412) (lf 999903577189777470) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 13422641224) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 1144039658134208570) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249018041) (lf 720650711867850760) (lf 17249018041) (lf 17249018041))) (node (node (lf 11879456905) (lf 1026920779659116598) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 954848890023739420) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 9371927891819419615318) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 1144026463994478603) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 9150566939844758159404) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 1130500273559961622) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 855765298430066708) (lf 3162439) (lf 3162439))) (node (node (lf 1482925) (lf 139648446742556) (lf 1482925) (lf 1482925)) (node (lf 98531217821735768226848774) (lf 8043645207327418089526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718415) (lf 138001460543550) (lf 17114718415) (lf 17114718415)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 11543830572) (lf 91266445082662) (lf 1106053)) (node (lf 8486322024707295297670) (lf 112162266251316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 9150566945342316298294) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 138004682096720) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 125358687682646) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 9371927879724791709760) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 8191120055436793167880) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220629) (lf 126452897726522) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 8486313016404165951532) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 1144039658134257764) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 7453205258689818394636) (lf 3211553) (lf 3211553))) (node (node (lf 8117414155484147122316) (lf 1035947770123173978) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 7822284277342989189172) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 137999044902938) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473749) (lf 101165136658454) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 13691314252) (lf 96764003139632) (lf 1089541)) (node (lf 58827831894059) (lf 126456051843126) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 963875879145439290) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 666607517010395144) (lf 2007221) (lf 2007221))) (node (node (lf 385055) (lf 1144008871808172043) (lf 385055) (lf 385055)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (node (lf 65426780905495) (lf 8412679177889687191624) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 7453340364479616499720) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957683957892) (lf 1008911876090232843) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 94565114003500) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 1130514566271811592) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326257) (lf 909804097522712588) (lf 3326257) (lf 3326257))) (node (node (lf 10625612834976808796176) (lf 1117018059967332363) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681115943860034904068) (lf 8412670159695316156468) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500738633) (lf 1130514568285077542) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 720660607472500762) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1613957) (lf 15436144742) (lf 111063023288394) (lf 1613957)) (node (lf 11879686285) (lf 117660629778496) (lf 11879686285) (lf 11879686285)) (node (lf 6376005711) (lf 1144030862041055290) (lf 6376005711) (lf 6376005711)) (node (lf 17114783959) (lf 6272586614173472079880) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288473613) (lf 1144013270459334708) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 918820090991296540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950549) (lf 8486529206778466173004) (lf 16711950549) (lf 16711950549)) (node (lf 3326217) (lf 909801898499457032) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707987) (lf 109960223342664) (lf 50031738707987) (lf 50031738707987)) (node (lf 139650863194286) (lf 8412634126500250615852) (lf 139650863194286) (lf 139650863194286)) (node (lf 1144036915530088654) (lf 137998105182220) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3277119) (lf 7453205263087864905748) (lf 3277119) (lf 3277119))) (node (node (lf 1368227) (lf 10469457948) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 954863182198292534) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 138000521019440) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 855785095008075808) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13490069641) (lf 85765799510027) (lf 107757508804676) (lf 13490069641)) (node (lf 12819243183) (lf 117661435084876) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 1144050653250650170) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105595) (lf 6272640657369000624136) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 100064887128118) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 8412697168098940895260) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350219) (lf 8412724223781565628506) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 666609716033650700) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 116557561544788) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171377) (lf 9150611975841031946284) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 1130514567211335702) (lf 6913024035) (lf 6913024035)) (node (lf 3293511) (lf 81369229738004) (lf 3293511) (lf 3293511))) (node (node (lf 1876149) (lf 105564659515436) (lf 1876149) (lf 1876149)) (node (lf 57729259987013) (lf 864791191127326774) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248936113) (lf 138001460822078) (lf 17248936113) (lf 17248936113)) (node (lf 3187075) (lf 855785095410728998) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 999900283486847014) (lf 90117)) (node (lf 1026919682631024772) (lf 119858310889516) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 57729796874309) (lf 9371846809433940754486) (lf 57729796874309) (lf 57729796874309)) (node (lf 2097328) (lf 1130534361507938372) (lf 2097328) (lf 2097328))) (node (node (lf 352267) (lf 954848892238331932) (lf 122052099571782) (lf 352267)) (node (lf 12819226791) (lf 136353133035596) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 8486421113790339317824) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 7453232278088559411208) (lf 2105533) (lf 2105533))) (node (node (lf 5570224147) (lf 105557411708939) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 1026906484061798428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 9150612001129799385178) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 6272586616372495335436) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 1008923970718318603) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695649) (lf 7084369478396991160372) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 1130491477735243802) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 1071938082557263892) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138823) (lf 12214919222) (lf 855777392386883626) (lf 1138823)) (node (lf 11879637129) (lf 126455917625396) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 8486529194683838267446) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 5903588682303826657288) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 819749699241558060) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 125358956118106) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 9371981922920320254016) (lf 14295916741) (lf 14295916741)) (node (lf 9445881521099197104318) (lf 792708308187611144) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626131) (lf 136348770959418) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414164371814629418) (lf 7379517379178834346028) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 1130485978969063432) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 8191120057635816423436) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 1144034160575987723) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 864790091615698996) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 1130507970812559392) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 1071957876451164182) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 14362402902) (lf 999903583229689918) (lf 4630618117)) (node (lf 783720904639398026) (lf 14362001466) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 1116998268757737530) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 6272568599774962565128) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 864790088797028363) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 16643981418) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 1026930673317609544) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 882780298453483528) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 1116998268757737483) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576148527) (lf 7896071249239915102252) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025162959) (lf 1130534357481406472) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522869) (lf 6125012668180596998164) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454621) (lf 1117019160754192486) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 9150566944242804670516) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960491) (lf 138001058709546) (lf 7449960491) (lf 7449960491)) (node (lf 3514795) (lf 855785094605422618) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 1138794) (lf 130854232637544) (lf 581639)) (node (lf 3288719399) (lf 12885770304) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1026940568519524410) (lf 6375989319) (lf 6375989319)) (node (lf 9372063017957162926262) (lf 7453178234893030866952) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3288604689) (lf 100064886734902) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 8043645193033766928412) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354475983060) (lf 1144026463994724428) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293453) (lf 5534689831825006821388) (lf 3293453) (lf 3293453))) (node (node (lf 85772310036618) (lf 963882479503720524) (lf 85772310036618) (lf 85772310036618)) (node (lf 175926223028272) (lf 8412670155297269645356) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556703776) (lf 1130507970007253012) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440961) (lf 792714903646765076) (lf 3440961) (lf 3440961))) (node (node (lf 12013887651) (lf 117658213859356) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1035927976698921014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438291535) (lf 16845832262) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391859) (lf 855771897110446112) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 1105931) (lf 882796791127900198) (lf 155659)) (node (lf 10847144912193109417990) (lf 11543593004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532530700077006856) (lf 8412670160794827784246) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 811091) (lf 16845176902) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 1008892087766876188) (lf 111057654382666) (lf 1400971)) (node (lf 35737416622125) (lf 125358553464916) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 8043744292016778559552) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 8781397851398063046664) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 112155286781963) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 7379508371979579588652) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224362949183415074970) (lf 1144034160576118874) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326235) (lf 7453178237092054122508) (lf 3326235) (lf 3326235))) (node (node (lf 121506840682637) (lf 1117010364661170262) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 900818886352912436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789637) (lf 138001058578458) (lf 15369789637) (lf 15369789637)) (node (lf 3211601) (lf 8191048005539336503318) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 475147) (lf 93465468256298) (lf 1204363)) (node (lf 1515657) (lf 12214288438) (lf 1515657) (lf 1515657)) (node (lf 927853687049044106) (lf 9371981917422762115126) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 630578719320277000) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 918828891312324652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1581233) (lf 125359358771296) (lf 1581233) (lf 1581233)) (node (lf 14295802005) (lf 8486421118188385828936) (lf 14295802005) (lf 14295802005)) (node (lf 17249067201) (lf 909828288926007304) (lf 17249067201) (lf 17249067201))) (node (node (lf 117108525670533) (lf 900825487650652224) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559221) (lf 8486322023603420708908) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701911) (lf 1130496974085505032) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 101164465651724) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 1117015860944044043) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8486403092794760036404) (lf 1613893) (lf 1613893)) (node (lf 130857387704486) (lf 1130525562998865952) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490139) (lf 82470351978518) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122437) (lf 14630871130) (lf 107764488208452) (lf 1122437)) (node (lf 95668988559498) (lf 15435874362) (lf 95668988559498) (lf 95668988559498)) (node (lf 112713499443340) (lf 954875276826345530) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798679) (lf 675614715594063880) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 918833289358835764) (lf 1433735) (lf 1433735)) (node (lf 169328347856916) (lf 8412490002516081475612) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101255893) (lf 954875278302806092) (lf 15101255893) (lf 15101255893)) (node (lf 3547567) (lf 882780300735184904) (lf 3547567) (lf 3547567))) (node (node (lf 100065692762246) (lf 918844284206678088) (lf 100065692762246) (lf 100065692762246)) (node (lf 96114251527134608856825886) (lf 9371810775139363586092) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699612375) (lf 1130488178260787212) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522871) (lf 693635711173345300) (lf 3522871) (lf 3522871))) (node (node (lf 123158188531868) (lf 136348770959466) (lf 123158188531868) (lf 123158188531868)) (node (lf 112713432342661) (lf 1026919678201331764) (lf 112713432342661) (lf 112713432342661)) (node (lf 13355938164155175485482) (lf 1130514568553513002) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3228009) (lf 84667764621338) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 17046683659) (lf 104458973921342) (lf 1122313)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1144034160575987770) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 6125039683181291503624) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805715085) (lf 954863185621057590) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 8486403079600620503068) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 9150611997831264501844) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 6272559594774731063308) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 112159515033676) (lf 1286173) (lf 1286173)) (node (lf 106115691421881) (lf 9150548925446248644652) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101304993) (lf 1130491477466808342) (lf 15101304993) (lf 15101304993)) (node (lf 3195205) (lf 101165002522644) (lf 3195205) (lf 3195205))) (node (node (lf 1876131) (lf 126454307012636) (lf 1876131) (lf 1876131)) (node (lf 56630687948871) (lf 7379562420672666271798) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718439) (lf 16443179112) (lf 17114718439) (lf 17114718439)) (node (lf 3375481) (lf 87967910117408) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 10470088732) (lf 91266445000742) (lf 548883)) (node (lf 15503581351) (lf 12080070708) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 8043744286519220420662) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 1130534361910591562) (lf 2023669) (lf 2023669))) (node (node (lf 42334217805837) (lf 1035913685531148316) (lf 1071978764487688286) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 139652204838996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 8486484164185122619456) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884026638398) (lf 765686708141637640) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12013756563) (lf 119856096297018) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 8043591158634331406380) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853197) (lf 1117015860944126048) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 828750301761896460) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 1008926169741606923) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 1144013269854797876) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1130514567479771162) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 828753600967917590) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 12886040640) (lf 101166881570864) (lf 1597587)) (node (lf 58827026571307) (lf 117659958689846) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 900825483422728250) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 5534689829625983565832) (lf 2040053) (lf 2040053))) (node (node (lf 253969) (lf 94567328989228) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 8486457146985404858440) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105569) (lf 1071957875511640072) (lf 2105569) (lf 2105569))) (node (node (lf 954848892909928580) (lf 963875879145439243) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685058205) (lf 918828887084318764) (lf 12685058205) (lf 12685058205)) (node (lf 69825364418639) (lf 1130511267736879112) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178801) (lf 8191210129628363997196) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293663) (lf 1035953267949748324) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 8412634130898297126964) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 1130507971215212582) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244383) (lf 6272613645666841002010) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 122058139484230) (lf 13221601413)) (node (lf 3020251149) (lf 109964048269376) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 1117004865827602490) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 675614717875765256) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 1035926879402246196) (lf 1187857) (lf 1187857)) (node (lf 12685090997) (lf 7527091322972686172188) (lf 12685090997) (lf 12685090997)) (node (lf 16711950551) (lf 981896876067078220) (lf 16711950551) (lf 16711950551)) (node (lf 3227913) (lf 74773770584072) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 963880280480464968) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 7822338316140471222316) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479638) (lf 1130507969470382092) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3473723) (lf 828750302298767380) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 864791188308705334) (lf 125908377247941) (lf 125908377247941)) (node (lf 827469) (lf 1130534359763107882) (lf 827469) (lf 827469)) (node (lf 3441003) (lf 747685506053357600) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1188989884648439812) (lf 810733698323546123) (lf 104460584615998) (lf 1188989884648439812)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 1117019159478976570) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284664) (lf 720650712538939400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 963856089278496796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224209946) (lf 8486529212276024311894) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195157) (lf 7231790286609372577804) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 963886874261880843) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744825) (lf 1008900881645305900) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913040483) (lf 138001058545686) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591))) (node (node (lf 1417349) (lf 98967589650476) (lf 1417349) (lf 1417349)) (node (lf 98531217821735768159698950) (lf 8265006136212335362102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114718383) (lf 1130514569895690302) (lf 17114718383) (lf 17114718383)) (node (lf 3473785) (lf 765703200816054310) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 11543085067) (lf 855785095679164458) (lf 1138821)) (node (lf 1450151) (lf 116560312827956) (lf 1450151) (lf 1450151)) (node (lf 99740291179273090748661770) (lf 9371927874227233570870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007219) (lf 138003608305758) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017453136398098442) (lf 1116978478823964700) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953460911) (lf 126458199326806) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 765686710423339016) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801187861) (lf 126453166161978) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 810742498040643628) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 9372063008604333998182) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 828753600296828940) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615890572) (lf 119853881704459) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5570617411) (lf 7896071253637961613364) (lf 5570617411) (lf 5570617411)) (node (lf 56631493189671) (lf 1130534358689366042) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490133) (lf 909828289865531414) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 13691347020) (lf 882809992917844030) (lf 872488965)) (node (lf 58827831861283) (lf 12214681654) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436448837) (lf 981890277923356730) (lf 5436448837) (lf 5436448837)) (node (lf 2023543) (lf 8191020976244990836744) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 1144008872681259052) (lf 647199) (lf 647199)) (node (lf 12282405043) (lf 139653278580836) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 8486466154184659615816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 855758701360300040) (lf 3187075) (lf 3187075))) (node (node (lf 954862087519248516) (lf 1026926274868150283) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356244535) (lf 1144008871808286764) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 137997836746760) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375413) (lf 8781559983183671934988) (lf 3375413) (lf 3375413))) (node (node (lf 10625756950164884652048) (lf 1117018061242564708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112713432342723) (lf 954862084163272756) (lf 112713432342723) (lf 112713432342723)) (node (lf 1621353597059760200) (lf 137999850012710) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375457) (lf 7453205266386399789082) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 15435874315) (lf 122058139484240) (lf 1105927)) (node (lf 12684992653) (lf 119859653066816) (lf 12684992653) (lf 12684992653)) (node (lf 7449747535) (lf 981902372551442490) (lf 7449747535) (lf 7449747535)) (node (lf 17114783927) (lf 828747002958528520) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957261) (lf 1144013269854748683) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 981870486714007580) (lf 1499191) (lf 1499191)) (node (lf 16711852233) (lf 1026932872340865100) (lf 16711852233) (lf 16711852233)) (node (lf 3178765) (lf 999873890375827464) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 1117002667811340360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287656622) (lf 8486421102795223040044) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 1130525561656688652) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 720657311219318804) (lf 3309887) (lf 3309887))) (node (node (lf 1400995) (lf 105563585773596) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 963870381587251254) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438324327) (lf 1130514568956166192) (lf 69826438324327) (lf 69826438324327)) (node (lf 3285391) (lf 101165807747104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900799099506311300) (lf 864776894657298443) (lf 107759119417412) (lf 900799099506311300)) (node (lf 16040468655) (lf 123158993305676) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 7822320312737077985344) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056413) (lf 828753600028393480) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 1116992772475125814) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 981870487788011548) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510733373595) (lf 1008926170412744794) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 8191020978444014092300) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 1117009265149542484) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171361) (lf 9371972904725949218860) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 137998776270870) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 81370840350740) (lf 3342663) (lf 3342663))) (node (node (lf 1876101) (lf 109962706092076) (lf 1876101) (lf 1876101)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 2097390) (lf 1130534361105285182) (lf 2097390) (lf 2097390)) (node (lf 3219847) (lf 882806693175001126) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 101166210678822) (lf 155653)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 8412634131997808754742) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 138002265882694) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 963856087935844363) (lf 6979977286) (lf 614411)) (node (lf 16040452263) (lf 139651667968076) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 918839884214009920) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 747672310303211528) (lf 1810621) (lf 1810621))) (node (node (lf 10134659219) (lf 105562444922938) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9372062967922403770396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675210) (lf 1035947768177016922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 828747003226963980) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 1008923973604081750) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 819754095341912116) (lf 141300197630113) (lf 141300197630113)) (node (lf 1035953273856082082) (lf 1130494776270176282) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260747) (lf 6125012669280108625942) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204359) (lf 12214951990) (lf 7453340383171314171946) (lf 1204359)) (node (lf 12416508041) (lf 12080463924) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 1026920777712959542) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 6124949611188743929864) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835717) (lf 94567328596012) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450157) (lf 14630600794) (lf 1450157) (lf 1450157)) (node (lf 117112149942421) (lf 1144019866924957760) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067257) (lf 855785093397463048) (lf 17249067257) (lf 17249067257))) (node (node (lf 117108525670547) (lf 139647037456442) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629402) (lf 7527091331768779194412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 1130488177992351752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 8781415867995595816972) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 1144034161448697946) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 9371810779537410097204) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 137999447277600) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 8191210135125922136086) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 14362435670) (lf 104465953521726) (lf 4630683653)) (node (lf 783720904639398026) (lf 14630469690) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849485) (lf 963880277192015930) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 828744803935240200) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 864790093830291508) (lf 1695889) (lf 1695889)) (node (lf 819754100241744018) (lf 17046683754) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14967038103) (lf 1117002666804592712) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 7453367386077380771848) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044239291965446) (lf 1116998270033264704) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823216705591) (lf 8043645201829859950636) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 1103463281961631756) (lf 140202833862871) (lf 140202833862871)) (node (lf 3359031) (lf 6272586620770541846548) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454609) (lf 1144040758518464614) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 9371927873127721943092) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181262891) (lf 1130507971483648042) (lf 7181262891) (lf 7181262891)) (node (lf 3539297) (lf 101165405372442) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122439) (lf 16644104312) (lf 882809985267433534) (lf 1122439)) (node (lf 4228259887) (lf 136352327729216) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1035947767908483130) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 693629114774667272) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 864791188308672523) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 9150449837458353291292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136353804878024) (lf 9372062994310682837068) (lf 136353804878024) (lf 136353804878024)) (node (lf 3326221) (lf 5682263784414951669772) (lf 3326221) (lf 3326221))) (node (node (lf 119857237680266) (lf 981896874993221643) (lf 119857237680266) (lf 119857237680266)) (node (lf 175926223028256) (lf 954857686116761644) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321437) (lf 137998641971220) (lf 15101321437) (lf 15101321437)) (node (lf 3506497) (lf 855785094202769428) (lf 3506497) (lf 3506497))) (node (node (lf 15235113123) (lf 119857237147676) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 100062672142390) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438291503) (lf 138002266783818) (lf 69826438291503) (lf 69826438291503)) (node (lf 3424627) (lf 882793492593016864) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 100064618266635) (lf 909818389160575014) (lf 286731)) (node (lf 88859811120685952352403462) (lf 136350985551916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 954863183674900534) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 138004682096710) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 1026906486007955484) (lf 999910174930747466) (lf 1663115)) (node (lf 35737416605713) (lf 126458065109076) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 8486466149786613104704) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640414) (lf 828755799051681800) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 117656804573242) (lf 10403111059) (lf 10403111059)) (node (lf 12416639157) (lf 7527082324569524437036) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 9372063002007264231514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375389) (lf 8191048000041778364428) (lf 3375389) (lf 3375389))) (node (node (lf 103914386137229) (lf 1144031962157006934) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595480224) (lf 981883680853540916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134155788370116) (lf 1130507970409906202) (lf 134155788370116) (lf 134155788370116)) (node (lf 3244369) (lf 6125039690877872898070) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 1138746) (lf 1071950177185087530) (lf 1335435)) (node (lf 12416589961) (lf 105565330604086) (lf 12416589961) (lf 12416589961)) (node (lf 981897982156300426) (lf 1116992771199942710) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859763) (lf 7453115184498247565320) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 981879282806915079) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450129) (lf 126458870415456) (lf 1450129) (lf 1450129)) (node (lf 9003002017000365523092) (lf 918844282260521032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105593) (lf 101164197216264) (lf 2105593) (lf 2105593))) (node (node (lf 117110136348821) (lf 900825483422728203) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559213) (lf 819749697295401004) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001951) (lf 1130500272620437512) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162411) (lf 101164465848332) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 1117015862219309152) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 900818888634728500) (lf 46734412161093) (lf 46734412161093)) (node (lf 135255434215590) (lf 1130496976098770982) (lf 135255434215590) (lf 135255434215590)) (node (lf 3539291) (lf 909809595080851478) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 107764488405060) (lf 13221568645)) (node (lf 1417261) (lf 868410) (lf 1417261) (lf 1417261)) (node (lf 120960038027404) (lf 981896874993221690) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986798647) (lf 7453160220494521352200) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 981883680853491723) (lf 1695879) (lf 1695879)) (node (lf 20669964308) (lf 774704904928591900) (lf 20669964308) (lf 20669964308)) (node (lf 14430150857) (lf 9150539935839179931724) (lf 14430150857) (lf 14430150857)) (node (lf 3383707) (lf 909801896486158344) (lf 3383707) (lf 3383707))) (node (node (lf 117657878806662) (lf 918844284475113544) (lf 117657878806662) (lf 117657878806662)) (node (lf 96114251527134608588390430) (lf 7896107278036934131756) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612367) (lf 1130494775330652172) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359035) (lf 7453178241490100633620) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453062800) (lf 139646433312779) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377215173) (lf 9371972909123995729972) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 138000118448170) (lf 876645) (lf 876645)) (node (lf 3309929) (lf 84669375234074) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188959098322862084) (lf 17046790270) (lf 999903577189695550) (lf 1188959098322862084)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1144037459110920250) (lf 16040845519) (lf 16040845519)) (node (lf 25233924200) (lf 828750301493461000) (lf 25233924200) (lf 25233924200))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 8412670146501176623132) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 8265123247394833252438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 6493920523659648335884) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 1117004866834595916) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421857) (lf 8412697176895033917484) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248821409) (lf 1130494776001740822) (lf 17248821409) (lf 17248821409)) (node (lf 3227973) (lf 999900282278887444) (lf 3227973) (lf 3227973))) (node (node (lf 15369347235) (lf 10469851164) (lf 15369347235) (lf 15369347235)) (node (lf 98530627489893313900199942) (lf 7527136373262611120182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911055) (lf 16845832296) (lf 16040911055) (lf 16040911055)) (node (lf 3408249) (lf 909815092638990368) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 10469212171) (lf 909818391173873702) (lf 548899)) (node (lf 15503646887) (lf 105565196386356) (lf 15503646887) (lf 15503646887)) (node (lf 58829979639883) (lf 8486466144289054965814) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 138003608223824) (lf 2056437) (lf 2056437))) (node (node (lf 80999653353768227677749252) (lf 85769020735499) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369129474381430800) (lf 119861129461846) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134419) (lf 981890278997311552) (lf 14430134419) (lf 14430134419)) (node (lf 140204310388959) (lf 7453250292487068925960) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 123154631229498) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 8264952087519248678956) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 1035953265735155812) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 7010483400919983849484) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939732) (lf 1008926172627337306) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 7379562419573154644020) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 137999044706330) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 8191102048734865047574) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 13422878792) (lf 1071957878195994672) (lf 1597603)) (node (lf 58826892337187) (lf 123157516910646) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 918839882200645690) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 828743704423596040) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 1116987274648551468) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 954873079279550536) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105537) (lf 7231979435594699227144) (lf 2105537) (lf 2105537))) (node (node (lf 954862087519248530) (lf 981890277923356683) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992669) (lf 981879282807029804) (lf 12684992669) (lf 12684992669)) (node (lf 69825364418591) (lf 134699301781512) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244337) (lf 909804095509413900) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293661) (lf 125351439925259) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 918833287144243252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 1130511269750145062) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277151) (lf 828750302701420570) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1220741) (lf 15301640203) (lf 12348883014) (lf 1220741)) (node (lf 97318390292621) (lf 112163071557696) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1144026463994478650) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 5903651732698609958920) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 98965375500340) (lf 1140957193) (lf 1140957193)) (node (lf 12416622741) (lf 819740901202378780) (lf 12416622741) (lf 12416622741)) (node (lf 16711868617) (lf 8412724216084984234060) (lf 16711868617) (lf 16711868617)) (node (lf 3260681) (lf 1071931485487415304) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 1026930675263766600) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935550638) (lf 8043699245025388494892) (lf 105565935550638) (lf 105565935550638)) (node (lf 1144037465621479630) (lf 137998105100300) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3506491) (lf 7010483405318030360596) (lf 3506491) (lf 3506491))) (node (node (lf 3422871587) (lf 98966515908636) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289221) (lf 900819985864540214) (lf 117111747289221) (lf 117111747289221)) (node (lf 827437) (lf 138001058758704) (lf 827437) (lf 827437)) (node (lf 3457387) (lf 7010528447911373914144) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1188989885118226438) (lf 810733704162213916) (lf 999903577860980798) (lf 1188989885118226438)) (node (lf 11879702699) (lf 139651399532616) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 1144040757645852730) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089211) (lf 8191075019440519381000) (lf 2089211) (lf 2089211))) (node (node (lf 792721505079361672) (lf 1035927979182309430) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015642841239) (lf 9150548916650155622428) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 1035945569153761366) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 666609715362562060) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635340) (lf 1026937269984591883) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 8486529189186280128556) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 1130507970141470742) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 882786896194338836) (lf 3227975) (lf 3227975))) (node (node (lf 1876141) (lf 100067101294636) (lf 1876141) (lf 1876141)) (node (lf 1646665) (lf 8412580088802280210486) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 138001460625470) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506553) (lf 8781415882289246978086) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 101166478835754) (lf 1204357)) (node (lf 1515687) (lf 117659824472116) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385855918090) (lf 8412724203990356328502) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017453136196747268) (lf 1144000075715018763) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450159) (lf 14362165334) (lf 1450159) (lf 1450159)) (node (lf 186922681647172) (lf 1026926275271098432) (lf 186922681647172) (lf 186922681647172)) (node (lf 9445881521099734106334) (lf 7010555456314998652936) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 46732801122309) (lf 7114014731) (lf 46732801122309) (lf 46732801122309)) (node (lf 1116998273120780468) (lf 9371756731943835041836) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832804045) (lf 1144050653250650218) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 7010528436916257636364) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 119856096428122) (lf 2214846491) (lf 2214846491)) (node (lf 6644359235) (lf 8043645206227906461748) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 1130494776672829472) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 101165136740374) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 104465953243198) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 139650191573046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1008911876090232890) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 666607518621007880) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 819754097288069172) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 15435907174) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672278) (lf 963880278534307912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 8191210127429340741640) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1035933476740448320) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 7379562415175108132908) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195735) (lf 1130525561388253192) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391797) (lf 5682272796012252938260) (lf 3391797) (lf 3391797))) (node (node (lf 87046201075363972919820304) (lf 1144039658738401380) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853827) (lf 9371900851529957670964) (lf 117111478853827) (lf 117111478853827)) (node (lf 1621361843598311496) (lf 1130525563401519142) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3408225) (lf 828753601236353050) (lf 3408225) (lf 3408225)))) (node (node (node (lf 73735) (lf 15436177510) (lf 12348883024) (lf 73735)) (node (lf 846773498580123788) (lf 123158187999296) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5302214727) (lf 1008923970718318650) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 7010456377123196321800) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 1144013270727770164) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 85769020981276) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950537) (lf 9150611993433217990732) (lf 16711950537) (lf 16711950537)) (node (lf 3195149) (lf 74773770665992) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 1117002668079775816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139650796011694) (lf 918828889097732140) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332689952801) (lf 1130534357749841932) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 109961632350236) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 981884780365168694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076833871) (lf 138000521101360) (lf 61030076833871) (lf 61030076833871)) (node (lf 3309935) (lf 101165807829024) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 864776899690758172) (lf 107759119499332) (lf 1138699)) (node (lf 11745452199) (lf 125358016593996) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 7896107289032050409536) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056381) (lf 7010510420318724866056) (lf 2056381) (lf 2056381))) (node (node (lf 3422724115) (lf 1144014369970962486) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 9150566931048665137180) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 9150593986731289870426) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 666609717644263436) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638235) (lf 1144030862041055243) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557105825) (lf 1035922479409578028) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 1130525562327777302) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 909808493958610964) (lf 3457353) (lf 3457353))) (node (node (lf 15369412781) (lf 112161729380396) (lf 15369412781) (lf 15369412781)) (node (lf 57729796874311) (lf 7822320307239519846454) (lf 57729796874311) (lf 57729796874311)) (node (lf 17181819056) (lf 138001863196740) (lf 17181819056) (lf 17181819056)) (node (lf 3416479) (lf 101166210400294) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 1071957877524906022) (lf 286725)) (node (lf 10846928735012479320070) (lf 125355869110316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 918834386655871030) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 16844980294) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 981870486713761803) (lf 122052770775110) (lf 1155211)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 9371864829330008408128) (lf 5839151123) (lf 5839151123)) (node (lf 1153058959936684220) (lf 8191102041038283653128) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10403094675) (lf 109960223064122) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 6715425585324827770924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 9371981937213971415130) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 7010456379322219577356) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638229) (lf 1026938372113596502) (lf 103914654638229) (lf 103914654638229)) (node (lf 7121298999747529801888) (lf 9371765743541136310324) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876069) (lf 1130496975293464602) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 828747003898052630) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 475143) (lf 8191210146121038413866) (lf 1335431)) (node (lf 1515697) (lf 136351522422836) (lf 1515697) (lf 1515697)) (node (lf 120410416439491) (lf 9371972910223507357750) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056403) (lf 6272523563778688778248) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 864785695783780396) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460909) (lf 136354072559706) (lf 12953460909) (lf 12953460909)) (node (lf 14832804037) (lf 9372062987713613070400) (lf 14832804037) (lf 14832804037)) (node (lf 2105599) (lf 882806691161735176) (lf 2105599) (lf 2105599))) (node (node (lf 117110136283283) (lf 139646432919563) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814563866) (lf 7822239236948668891180) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 1130491476527284232) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 855785093665898508) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 1026943867054456843) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 7896107282434980642868) (lf 15235375299) (lf 15235375299)) (node (lf 135255904018658) (lf 1130514567882424352) (lf 135255904018658) (lf 135255904018658)) (node (lf 3391835) (lf 882787995034877974) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 14630838362) (lf 1071961177267748926) (lf 9463472261)) (node (lf 95669055742090) (lf 15033172026) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793800333) (lf 981894675969933370) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 7010438362724686807048) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433739) (lf 900818890580885556) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 6715389547731715719196) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 8412670172889455689804) (lf 16577650839) (lf 16577650839)) (node (lf 3449251) (lf 882780299124572168) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279781031942) (lf 1144019866924613643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705583) (lf 8412580083304722071596) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862863) (lf 1130484879725854732) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408183) (lf 828747003763834900) (lf 3408183) (lf 3408183))) (node (node (lf 105563922071696) (lf 136348502524010) (lf 105563922071696) (lf 105563922071696)) (node (lf 117111747322053) (lf 8412724202890844700724) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076604459) (lf 1130511270018580522) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 855768596293861402) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 16644137080) (lf 8191237178713918963774) (lf 1237127)) (node (lf 7449485359) (lf 139650862661696) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 119853881704506) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 8191047997842755108872) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436219409) (lf 864791193341919286) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 9371810766343270563868) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354475983048) (lf 8486529211176512684116) (lf 136354475983048) (lf 136354475983048)) (node (lf 3162383) (lf 5903624713299868942348) (lf 3162383) (lf 3162383))) (node (node (lf 981870491076804746) (lf 981896878281670732) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1441187619047604256) (lf 8412679162496524402732) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821471) (lf 137998642053140) (lf 17248821471) (lf 17248821471)) (node (lf 3522881) (lf 101165002440724) (lf 3522881) (lf 3522881))) (node (node (lf 1417379) (lf 123155772080156) (lf 1417379) (lf 1417379)) (node (lf 56629748359235) (lf 1116992771199549494) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503516619794991923246) (lf 16845832272) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506547) (lf 882793494874718240) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 117656804573195) (lf 91264834388006) (lf 548875)) (node (lf 15503515811) (lf 139649520484396) (lf 15503515811) (lf 15503515811)) (node (lf 13490487432) (lf 9150539923744552026166) (lf 13490487432) (lf 13490487432)) (node (lf 679987) (lf 138002265931850) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 1026906483658555403) (lf 1071967769371410506) (lf 1155085)) (node (lf 11215908654132681342992) (lf 14227947604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 9371909865326282195008) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 7010528434717234380808) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013723795) (lf 117653516009483) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 7822230229749414133804) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305051) (lf 8486529217773582450784) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 8781343810401557757964) (lf 3391773) (lf 3391773))) (node (node (lf 121506572181645) (lf 1144031961552699403) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933327044768) (lf 1026919677798334516) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 1130511268944838682) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 828750302432985110) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597579) (lf 12886007872) (lf 909820590197129258) (lf 1597579)) (node (lf 101166882275464) (lf 112162400469046) (lf 101166882275464) (lf 101166882275464)) (node (lf 981896882577490058) (lf 1144014369366818870) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1728691) (lf 8190984947447971807240) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 981879286095626284) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460881) (lf 15033253984) (lf 12953460881) (lf 12953460881)) (node (lf 1761367) (lf 9150503904843137646664) (lf 1761367) (lf 1761367)) (node (lf 17249018081) (lf 999900281473581064) (lf 17249018081) (lf 17249018081))) (node (node (lf 117110136283269) (lf 918839882200645639) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559197) (lf 9371765739143089799212) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701903) (lf 138001058430984) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 1071957875780075532) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 1144037459110920203) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 9371846808334429126708) (lf 55530505183301) (lf 55530505183301)) (node (lf 135255904018598) (lf 134702523793446) (lf 135255904018598) (lf 135255904018598)) (node (lf 3162463) (lf 82470352060438) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000375941) (lf 15033171979) (lf 111063023042630) (lf 10000375941)) (node (lf 26941055131661) (lf 16643981370) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 1035940071326974010) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114800375) (lf 675614716265152520) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695919) (lf 981883684142137396) (lf 1695919) (lf 1695919)) (node (lf 12685058227) (lf 8043591149838238384156) (lf 12685058227) (lf 12685058227)) (node (lf 16711868629) (lf 8412679180088710447180) (lf 16711868629) (lf 16711868629)) (node (lf 3178761) (lf 74772159971336) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 954873077803057159) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140200686117047) (lf 8412616112101741101100) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699579599) (lf 1130496974353940492) (lf 140202699579599) (lf 140202699579599)) (node (lf 3391803) (lf 6125039689778361270292) (lf 3391803) (lf 3391803))) (node (node (lf 123158188531856) (lf 139647305891946) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111478853765) (lf 9371981916323250487348) (lf 117111478853765) (lf 117111478853765)) (node (lf 876621) (lf 1130525563669954602) (lf 876621) (lf 876621)) (node (lf 3342697) (lf 828753601639006240) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9740205138888510980100) (lf 774704906874748956) (lf 104460584534078) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (node (lf 130856783569098) (lf 125351439925306) (lf 130856783569098) (lf 130856783569098)) (node (lf 16712130745) (lf 7231844327605877866504) (lf 16712130745) (lf 16712130745))) (node (node (lf 10805715081) (lf 981884783385329718) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 8486457122796149047324) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 981902373625217110) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 828743704692031500) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 1117004867103031372) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 981879283881033772) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564941984) (lf 1130496975025029142) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342661) (lf 101165002719252) (lf 3342661) (lf 3342661))) (node (node (lf 15369412771) (lf 136349911810076) (lf 15369412771) (lf 15369412771)) (node (lf 98531217785703672605851654) (lf 7896071254737473241142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 1130511271360757822) (lf 16040911023) (lf 16040911023)) (node (lf 3424633) (lf 87967910199328) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121500) (lf 8781559997477323096102) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 109963242962996) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 9371909859828724056118) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 16845176912) (lf 2007267) (lf 2007267))) (node (node (lf 81000833945388945089052676) (lf 85771235967004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369129474381414416) (lf 123159664394326) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14698569923) (lf 9150566950839874437184) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388927) (lf 765686708812726280) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 125351036928011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 8412526040109193527340) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 1117018059967381604) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 720652910891106316) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615939724) (lf 1026940568519524363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730115) (lf 7527136372163099492404) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 1130525562596212762) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 855785094336987158) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 13422911560) (lf 96762392526896) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 125356540198966) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 954868679756480570) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 666607516339306504) (lf 2007253) (lf 2007253))) (node (node (lf 253963) (lf 1116987274916986924) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 15301689444) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 9371900862525073948744) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248821441) (lf 855758700689211400) (lf 17248821441) (lf 17248821441))) (node (node (lf 954862087049461892) (lf 981890281211904064) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864795044384964764) (lf 1026915279751823404) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 105784551419033653416149022) (lf 137997836664840) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 8191264172823892541452) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293649) (lf 1117018060974129252) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 137999849930790) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 7010483408616565243930) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 15301959780) (lf 130854232637510) (lf 13221666949)) (node (lf 11611234445) (lf 116561118134336) (lf 11611234445) (lf 11611234445)) (node (lf 5436465223) (lf 981901273039798330) (lf 5436465223) (lf 5436465223)) (node (lf 17114783975) (lf 6125012661583527231496) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 1116991671687872523) (lf 2214731789) (lf 2214731789)) (node (lf 12685058197) (lf 9371765730346996776988) (lf 12685058197) (lf 12685058197)) (node (lf 15101239497) (lf 1008918473831350348) (lf 15101239497) (lf 15101239497)) (node (lf 3293449) (lf 8191264170624869285896) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 1035937874518523976) (lf 50031738724379) (lf 50031738724379)) (node (lf 139650863194294) (lf 8265060173910305767468) (lf 139650863194294) (lf 139650863194294)) (node (lf 1144037465621446862) (lf 1130514566540247052) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3522875) (lf 720657308937617428) (lf 3522875) (lf 3522875))) (node (node (lf 6644097059) (lf 100066027552796) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311429) (lf 918834384642457654) (lf 125907840311429) (lf 125907840311429)) (node (lf 630829) (lf 1130507971886301232) (lf 630829) (lf 630829)) (node (lf 3162479) (lf 792721502327144480) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13490004101) (lf 819740903148535836) (lf 8781650082664010203198) (lf 13490004101)) (node (lf 11879702695) (lf 116561923440716) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 136347495776314) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056411) (lf 720650714149552136) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 100064618692662) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8265123215508996046876) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 9371981935014948159574) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 7453151215494289850380) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 116555346771979) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197744801) (lf 1026915280154820652) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181492323) (lf 137998776188950) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 882786897804951572) (lf 3260743) (lf 3260743))) (node (node (lf 1482885) (lf 11543199788) (lf 1482885) (lf 1482885)) (node (lf 44535120453701) (lf 8486367065097252634678) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712428351662) (lf 1130525565012131902) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539321) (lf 828759099599880230) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 12080701492) (lf 101166479114282) (lf 1335429)) (node (lf 1368201) (lf 123157382692916) (lf 1368201) (lf 1368201)) (node (lf 99740291233317385788735498) (lf 9150593966940080570422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 5534653800828964536328) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 1144000076588236828) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460911) (lf 139652339056726) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647124) (lf 9371972915721065496640) (lf 186922681647124) (lf 186922681647124)) (node (lf 9445881521099734106302) (lf 792708305905909768) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10182836931262867980292) (lf 9329000506) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576115755) (lf 819749694074175532) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832803997) (lf 1130480481410842632) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 765688907164893196) (lf 3326241) (lf 3326241))) (node (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 8265006135112823734324) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 1130496975696117792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359063) (lf 999900282413105174) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 14227767307) (lf 909831590682116158) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 12885426234) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436448781) (lf 1026926274868150330) (lf 5436448781) (lf 5436448781)) (node (lf 8121147495) (lf 5682272789415183171592) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 98965106671668) (lf 1187979) (lf 1187979)) (node (lf 12148170899) (lf 136354877866086) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 9150548940839411433544) (lf 14967038163) (lf 14967038163)) (node (lf 3219847) (lf 855758702970912776) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856606773254) (lf 105560230330379) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 7527136367765052981292) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 134699302060040) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 5903633724897170210836) (lf 3424565) (lf 3424565))) (node (node (lf 106113677893777) (lf 1144039658134208523) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 9371909858729212428340) (lf 125907571876035) (lf 125907571876035)) (node (lf 1621361843598295112) (lf 1130534359494672422) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3440993) (lf 7010510430214329516058) (lf 3440993) (lf 3440993)))) (node (node (node (lf 188423) (lf 1106026) (lf 122058139566174) (lf 188423)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1144031961552699450) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 7231817306008113594376) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 100064618299446) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 1116978477548388380) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867253227720) (lf 1035940071595622476) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3244301) (lf 999873891047030792) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 1144024265575612488) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 193520556818512) (lf 1130491477332590612) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375425) (lf 747678907372978196) (lf 3375425) (lf 3375425))) (node (node (lf 1859747) (lf 112160655638556) (lf 1859747) (lf 1859747)) (node (lf 8412634141899923931268) (lf 1008906378532044854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324303) (lf 1130525564072607792) (lf 69826438324303) (lf 69826438324303)) (node (lf 3482023) (lf 101165808025632) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 918820095219302428) (lf 111057654333510) (lf 106507)) (node (lf 12819226795) (lf 126457528238156) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 9371846814931498893376) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 7231871349203642138632) (lf 2105589) (lf 2105589))) (node (node (lf 5570207763) (lf 1144014369366392843) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1008892085552283676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 9371954915616207143002) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 8781316788803793485836) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 981902375571374166) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 1116987273641803820) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 137998776467478) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 999880487445594132) (lf 3162443) (lf 3162443))) (node (node (lf 15369347205) (lf 116559775957036) (lf 15369347205) (lf 15369347205)) (node (lf 44535120453641) (lf 7896107283534492270646) (lf 44535120453641) (lf 44535120453641)) (node (lf 1949872) (lf 138001863278660) (lf 1949872) (lf 1949872)) (node (lf 3359103) (lf 909828290939273254) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p32403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d461787278606087418442b9864a0c9c15c82b7056a08c4379c6f30e4e3544692822b1b151c9e1268d8d1a6247a46a991591aea03a48e3817b1b46067c02f813f0df61f6c393915b043e36ca8f4c24f0452375a379d1e91b1a48746d1918f1aa60354379521d81ba1bce90d805d00da1b3c36887f90ff61c84379915b1b6605946a9824f0436375a0b2c0890cee48646b1811f02d6059290cc0890cee486290dc0890cee00ec01e8d531ac64866083817f02cd47a633a92171aa20d646c58dd586220c5c5c24d51a42e19f433d86770cea02249018165241247a41ac8d51011e066c8be8dd4a42f0a1c13c91989aa30aac33e867923323544143918f23d20e428a1d14306b1485615b834506491ffe40087ff2259484e37987fb0da148466c385c71b2542c68588d24a41f19e4301520d8b5a17da905c46d0aa9482614491992286451a903c67505de0d72902c0e9238d480e083914aa403019c90051e98cea47a2900c2ef029547b615a91eca3c347846b4819d1ad547fe05e917f0e5d4656045827f048e092c12681d1232947f605e91a522b547ee3f48724a3f3037c06c8d1ea3ef1c6c8fac7e90da547ce03091dca3e3017c05e91a7028d1aee35d8733052947be07380bca3db0b248838324a3d720043a651e986b2479e188835ca3cb038c06f8d26a3c744ac33451e1833e06946c151df809243628eec03d00d9476e07191aea3b319d4314861d22e20c141ae51d79b72167470251d58ff61b728e9c2db22b5474602880a8a39f1fec39751a5a34a1c928e6c0612369472e0ce816f017a025c37387f90db5472602980aca38f021c02380a8a38b019c03d867d0cf6470e02380490331467e23084651c091b163bd80bd0d8a1bc2361c7210e521aec36186cf0ef2467a8e0c6eb01791b0605e86e70dd61aec36086cf0eea467e8cf8070a37f02f41f786eb237b1fa43ba51bb84ae091a8dcc06100c636da8dbc1d1049546d60e98208a3670e6425b83f2a36300c41255159811245628d7c0bd0dce1aec3998290a35b01b4002813ea357469c05e51a3a34602f28d4c7e90df1469e37c91a58fd21baa8d1c6ed21aa04fa39bc6c30e6d46860d281a91af9467e00483eea33b02040418d868deb1fe437a46bf80be1afa8cdc06d017a455e8ab86ce8e0f1f6c38351998cf217f28a8c67d0cf219d40759150a32f19d41b782ed06ad465613180610cea02f414786eb06be1b041ab872505b6081a8b4d1690e41464e0d2813ea3230a0c182518f82f645da8c6c7f90e41462e3fd8702a3130974045827f230f076c12551858ff21dc28c1c45700c606a405e86e70dd61aec36087890eea11dc29283eca3031c0c8bfc7fb0dd145f633a827906ea0d628bdc717037545e633a835901a20d7c22981b9017a455c38b51778cee45d60448164a2ab18a430e806700d20c148aa51738d761b3c03651718cea0dc41ac46bf820202f437386e90dd61aec35f86c10e2e1c0c37c81bb02ba14940a0516f8df61f6c393516d827e01b48b5c6f522d31fe436751678ff61bca8b2c2ab0721457e045915ea1a3023486851638d861ca23e8c7fd0fa1458639480bd0d861bba8acc67722b1457e13f8246a2bb02248ac515b83a6081a8acc10d02d10a3e14780bd0e66455e3fc86e6a2ab19d4065835ca2a7030c1ae515187220d628a7d0a30ccd453633c85faa29719dc8a4c08902d1429e31e90a6a28f19d48a2c28706b1450e33c91418556180a3a5c6a70bd61a7a365c6cb0e95441e883874ca27f193c319831b21cd44f63cd866b0d931b243fa513b8d9a444289cc63d225a1b3636687fea26f0aac89ac6b50c0544ce192860f09e144c60508450a25f18fc2db8666a25b18f434850fda1fa1d32895c7ed0e7b1ff439e51298fda19aa891c63922451b1e3f786c70ec60d8a366c6cd0fd619aa893c6bb0f1211e2892c481093d448e15d82d8a2430d640678556a23f0464165511d8c661ab4339511b8c1e0b2a88cc63d0cd5445e0ef8036a22b06d42b0475f8d9a1d7a889c797093d444632486908e8b20043a2510f8abe44363ca87fd0f79442e0da83648e7f1cfc1b286c70ec544263ff910790021cea882c2b30595440e28986868fcb1f9430847978fe21e5a880c6750c9e1a7a87fc7ab0f861d523d2c8010f4943f640087eaa1f718443d487f10fc943e625d87930f3f20043cf50f78fe21cfa14fc2af053e034287ac03100661612879c1e505020912878c32f0d0d090e13f8242a1df09f412250ed8a3a0f4c22450eb8abe1efe3f787f10f7d43a631a858ca1cf1a9433950e58c920d0417250e389021272870c01d00660f7286fc2d1021204c286ec1050261436e1968686a1b30194077807aa1af1ddc86ac7db0df5434e06480cd006d077e0ee81df0c6143462348430a19f193c3298552a19b0b5409850cb81de071a864c5fb0c0609ec863c46d01a1431628c844ca187115423d50c181de072285fc0ef00ca103403d47af8ff21eba85ec105026542ee28c8450a17303040e650b788ee42d63b890b38ff21e22858cd3909da34f2857c20103de00da856c521066a1a1a855c5210d0d42a628c8686a14f19a4852c68f21471fac850c8010ffd427e320866aa13b190c335509b891a123c01b50998cd618241645077856e0cec1915009a0ee41b42ce9008a12f149484ac48509dd) (ReplayFast.packedGroup 6 0x19dc956808d08d610b4218843307264aec12f82871bea460c6f852bba55a023433b846b085a19ec959c431073e114401492b2a57303b490752ada51a13b48a8815902ae19d49328df3050e0d741ac82db06be48c46d391711bc94a36276867706424ab401380230052032c066824b251945468a892b51bee0a1c903d2071bd147f613491fca56b0c849528dcea2a3019c95692b51be20a1c33a8359240e13b433d867725620234235842d086203441cf82af22a2114295bc2f90b594ad62768067255a19dc958808d08d610b4218843307264ad412f8287255237d295ac4ed2562023433b846b085a19ec218839f08a2019c959c67901a203b430152b19be60a1c9038de4a55b13b419092ad1b923814957c08b0502092c01a867708d610c2956c3211b814aae1408dcc9b8313b433d8677254e0234235842d086210cc01a8393073e11446e092a91b9a0a0412552a98102460e07083ff2305370612f826501a2092c0768dc0a54f372c952c08b0502461a951d24d1b851bc637880bca50f171c9429286a4cb35f42768d78a4ab49541358df0a4ab49346e44dfba4ca37141368dfaa43b467433b867524aa31ac0af81012439495692a83211ade373c34584b70a754a8625584e8a53f367c0b68d60a53b10cc23b529b80ba050294cc05d007201c294bc6270a46187426486770cea31ac62f84ed096e35e2908c1652422366a94ac5c7083d49961359264a52702f437387f90d9e0174948c03f07f601c2947c6770f1a1e443f4875d0eea1bc41f780bd07260e64135928d8862372a945c55d21654a268fa878ca50f08fc2eb841aa50b09ac1908013002a057c20b8240a5071004360c05d0d814a0625b91f0a33f467c706845d1c2549fe37380bca4fb001c038527b87fe11f293cd27904e209cc6d952799b7e09bc6fd5161a2c2082293bc5db17c91f8e3fe87e30c2149d60e98321049a08f2930c6770cea498419d834118d549ce33b867517e232641a28c3aa19b0154866527181ba01d602e8074a4df12bc2ad8552a4db0374131916ca4d749246e949838cf6187433c86270106367c6e484b7099215bc6e6855d130549a602e919aa4cf157425b8c5ca2e701748b9526584e6374a931c361052946b62ae847ca2db01748d687b70e52081c008800722d946b602e86d70dfa46b28d2d1a50415498633b867518360cf45ee47598fb61d628b9d1730dcd497e13c835ca4bb46a4382517f802e02f48bf86bc8e631edc398525b8116461a92cc27b0bed495692a8d9aa493076c924525780ce13140a652558642374a384c1a701021c223b6c7e90ed9494e3ae877aa4a3021c12a82468e130d240ad875b0f6e1c22927c6e90179460619080bd2302056a859c0bd08fa42cc373521384f617ea08fc03d00ba03740b6806f2426047a926c08b2451492e9158368a493022c91a5247a3ea1b7a922c101027d490e190823ca483121429284f0a47f19d491ec27906b148ee041823ca473452c083819aa46f0cf41b1523584ea092a919c8030e9f1ff43a7523180ba03740cf81b9027e46a438d522f8f2248b63ae86e4a3a3021c076825923a148ae3f78762a453078413e824aa44f2894912ca8f023627b290ecd7d0d1636028abc0bd22ae01ba90bc01d008e066c0b346c98d921e6a3dfc7bf0ac146de31e8668a287200c3d3c7fd0f4d1fbe3f887eea2571bbc05e4d759b1a45646ba4dd79ae637568ac8d8a8f2b1ff43ca4d63856a0b2a0b2c165241d2fe633a8b3917020cf45a446f380c2456c10391b71b0d059615581650de61d7e90b867506b11bce152875f1b1a1bcc33a8b81067a0aac5a4475f844e2fe23a6c75f0e992fe68ac86f30c52187433a830317f20a845c08dd516592fe6314861d06061bcc33a8d6317f232946eac3451bc1358e314861d06061bcc33a8de1067a0cec61746f3854a2ce215cd12b05910596526867502ca485c8a1429b8cea0aac1ac42318c8e14ac3484165853605946eb8227053637820b2c165053636348ac8d75049a2e146e2823105721d34400873b049e354c90c8d6301f21bcc6a8c2b50591059614d82b90e9a200439d82db056e37546a881651b6608746f0416585b635440b24b8581122e120b2cde101120934164822b044e34c46eb81651aa6093c6e281db0491059606f921b22b235d490c8d6301f247cc90981649aa319d46a84dd585b60a6c33a8d8d1aa3485c1ae429b8cea0a6c15b83450676329419c921c970b092418fc03122950a6e18f833905721d34400873b049a19f4314861d0cf22e146a8833d1baa4894044915906062fe41c4829b048e370a6a8c31f067235448ac92249bab3754188830d05922e8a6eacbf9059237525c2c31f067218a430e8b84857318a430e82b906720c7c19482b7170b0ad491291591aa20cf45c2821d1baa0c245fc4b85a2b2022433e86150cee18a430e8303170a0b640838168a44b093433c8d870116091c13a82810c010c7e18f92248d77456c35d8720a44b362c911c679243f089c301431f863e0d1490f522185560e3290fc6751589487633e867923d219d418d83171a3a2f441648c2d8e861da43fb909c863f456418f83390c5218746a8833d243a08741848bf91baa0c6c61682c90c7a471a90ed1590cfa18a430e867906062fe48f4c2ab0711471e3a187690fee19aa6a8c6290c3a)) (q (ReplayFast.packedGroup 6 0x74c2368dbe9ba3017433b86751b8e156425783f30b1e17dc70c4dc788da38626dac05d0cee19d41ff83ed24de11da62ec1a70172020462e8db51b8e4abc6e88e0d08b6381a6e8c46508ae38626e3cdc908ae37326dac6770cea11a42ac84af011a10c41cf8393005200d419c805d1b8e48a4957824b24f209d405e86e70dd61fe43f486cf0eea380c6da8dd91b6d36d602e83ed07e60fec2ce8db49b8f19dc33a84690aaa156c0468431073e0e4c21684331b92371c95483fb0ee21fe43c484771b99317605c8dd1233e374c13981a70172020402e80bd0dce1bac3fc87e90f121dd462e924d1b963724926805d0cee19d41cc8dcd07fe11f493783eca553017433b86750ab212bc1f683ff1b9931766e980b92376492462e81a7010236dc139805d017a4aa40658dd981161bac3f487250dce1fe4399827300ba3764955824d049200c40e8820705b60b840a58d76a55709cc14852a98116091c12686e70ff21ccc13982911bb1317604582730102069c02e80bd0dd61fa43928775255236e48eb82090416074400a82db05c2092c1f98d7901963172954c08100ba02f437587e90eea19dc33a83992552496c0678559095e0fb41ff8dbaa5530e64045805d017a1bac3f487750cee19d42ce83f3095e1564067824b03a245828ddc2730102069c02e80bd0dd61fa43ba8dcb1b5a37242ce8d5b1b99374e05c8dd11c26374c22a8e189ba7374c0459229067249e40d3808100ba02f437386eb0ff21fa436787751c1a0e648dd83ff1c3146ee045805d0cee19d41f68071095e00ec2ac8d5d019e46ea6e8c6770cea11b42aa855b255649346e492b5255237443b884010ff21e2423e8dcca5730b848b652b5a5623814959c4551c0d4ac622e84571c1d4aae94e920ea55319dc33a846d0ab212bc02e92a707320fcc1f6858f07fe4aac2fb529d8cea11b4312861d241b09ec906529782020b848f8525184ea4942949cdf52523465c6f3528d8b22385a903d29d085d472606e80df01c237d46ee917d1b5146861b78de2a32b0b6c1ae50b5a51a10c205cc0b92299380e02e8e0d2522380a700c5cf08f1376e01d80989b8316743604c5d895e054248ac37f1bc91aee6e0823c817319dc48a80b9011a11ac21684311c1210cc1c9839f1c0200fc1fd8e150102017407084570d76097c1438df7034e455a35dc45701c219d42fb858f08f242d48a8415981be117494140b9922a3844040805d1c2a038422a80b904be09ec14382811bbe37dc6e781a704a246ba05cc9151c2a038402e867502b231746e78ddb0172069c8d0819d1bee36ac1ae835922fa0b6c17c835f1bbe1aec6de4ddb8cea17dc2c789151c22460c6fb835d1bb638246adc45500ba0e646ad51838cea17dc2c7845501c2020402e826b017a1ba437587fb0fd21c0c3978775250a38248a8c05d1ab70ffc1f74c5d8cf2022c123824b004e0344154860282b324547088e15019203147048d5b1bee461c6e78159240e46820acc67506b20ffc48a8e1101c20564040805d18ba09846ef836f1bd1317622a8c5c9bb70b6c708845501c2020402e87750eee1fa43ed86eb0df602f41348dbd05f249149324d5b922a38241ff80c5019211540708159010201740d391871b9e09ac62ec0bd0dce1ba43fc87fb0f121cbc23c8433082610d421b823f1c02356c12691c8922b2454143825f019e031c276867718ba37c46f98df5085a10c421983932551317648a828504f6097c06780c709da06a40ac808100ba19dc62e8ddb085a10c42198393073e45446ee8e071bfe037c2319292a2a306a4040805d01c2116495480bd1bfa1b9c20291269bb701747078ddb1b72038422c81d3017a1b9c37487f90ff61ccc39782911b8317441204c5d922a0a040658dc0922b19ec33b8c5d122a02348c149158cea31740ac915109da19ec33c8df31c1e0d64907917d22aa15bc6d3855d1229455614f836f22a931760ac9151232a13b40d480810cf6187433a86790c4e114c2358e051be64ac4707835d0992499494b80e105b6040425b852923e23174130856f22fa376a8cac4ed0352020433b86750cf24acc8ca808d255e10c46e2802906b20a7c30151958cea37cc7078dcb06b2038422c808b23294ace04086750192114c2358df31c1e372c1ac80e1232b48a41238db9232a0a846ed51518cf619dc8a8808d08d6460e959842ca2a3454413592b509da06a40ac808100ba19d49328e0f0202038422c80bd0dce1ba437587f90ff61fa436787890e061cbc3ba815b257a383c07080c9018a38141ff927d230608f28a8c4ed0cee4a9c8a8808d08d600a421852b580ce056433d867722a209ac95a808d08d610b421880d1073e4ae422852b589da06a4040805d0cea383c0708459017a1b9c37587f90fd21e243ba92b5257b17dc2c78e0525771164070805d07fe11f429283f0a56b02042768e0f01c206a402e8459017a1bac3f487750dd21fec39787030dce1fe43c486cf00ce03240628e0507fe49f411e918302b603dc00983ed255b12bc0a6527d80ba49f28c1c16b0cf609348c180a9015e014c22451839c1e116433d8675089a355c0498c550a5211da8a8c4ed254e4abc6e0cdc11b9105660ab815922a2460c9568287256a37da956cd7d0cea4ad46fb835d06b20b6c1af92311b5645c46f4528d805203428c1d28d0102) (ReplayFast.packedGroup 6 0x10760d3846f016a020402e846d08d249e405e86e70dd21bac3fc87fb0fd21e243c08775083a36dc6dc8dbf073235346da441d8102069c02e80bd0dd21fec3c0872f0dce1fe436d8469019e032405a8dc107fe37647028dfd083a10642e380091aa9370604081a700ba02f437487fb0f021cbc37387f90d9e187423686250b6211a406680b51b8238146fe8dd10831370604081a700ba02f437587e90eea1ba43fd8703016a19dc6e0832102be319407b8013020216741f692ad1b01370604081a71b8249aa237c46f1c2637c28c3c4591c11384e709846f016a48344d04e1b81e603424d0c6770cea3824706868b18d626841908dc9055309d4045824705520342709c46f1be211bc02e80b5229a069c22980cf019202042358e051b6e09bc05e86e70dd21fe43fd86db0e061cbc3c08dfd083200249428d559b9249441238d55049a02626fec26f018a03240408433086a10dc6fe8d5524a2014c6e49275015911be23792869a9b4a5421b8dad24a235326fcc43308f11dee1f683f107260e6495891d71c2511be2378df71b6606a48a68457016a020402e846b1be60e643bd8d5b1abb16546fc477b8ee61dd43fd87e90f021bac20c80bd086e09a46a992511b8911be1ff8457010201740d3877b24f211bc05e86e70dd21fe43fd87890e0635742579187234203340648677029a386c019855b240d468606680b52341461e04081a700ba02f437687db0f6a1ba43fd8703019e032405a8153230e48726aec6eb0fd21dd437387f90d9e0ffc22b8cd180ba35723bdc1a7019e03340648457010201743bd84af19a202f4135826f1b7a36b425b824b1ada00c40a64cd18ef612bc668846b07fe115c37386e90dd61fe43fd87e90f121c0c3ba80b922a211f46bf855b1c37031406686290c3a05440e7837f06011dee23581a7019e03241ff8457010201746ce80bd04d609bc9538dad0732494412383ed1a9a09343bd8437245a376a6cec05d0dd21bac3fd87e90e061dd405c83ec99a311ac0d38457016a020402e867b0cee19e42b78e1b017a09ac13792a71b7a36b46ce92510aba11346a6843719a1386e23583ff08ae02d402e86e90dd61fec3f487030eea02e41f69151095e47246bfcd7f0b2a36f425b8d6c9aff386c25b8d7ea39303348d0c14d034e033c0648081006203dc082824b02be0574190929e8173069c05a808100260e640af8321254d02d605a91c9016a4a3405c8dffa29a19d433c82851be20d648d08602817302e46ff92c1257e466433b86750ab218a430e827906b20d741b784c50609469e05e91a702814b066ff920d241d4afe94680b51be14a36946920ea5670e4c1cc92b11c1d4a5e05e86e70dd61fe43f486cf0eea35766ae83eca5270a1494b528d816a4a349599292a3c3054c33a819d23c2368c95ec2f906b94ad69268dcca5674a3413b8677017219d46ff85550ab61564257805d07fe453494bc4570cea17dc2c79296a55345f46fa4dd388ca19dc33a8559095e0174954839307324ac48eb8dd307e14ac633b92ab811a10c2954c4650cee19d42ac84af00ba0fcc2ce8dbaa52f1dc41f8528d9bfe4a1e906914c8ee31dc43fc878908f937fe05c8c5d88da453211fc03b073210dc04b86df0dba1fa43fd87750f1636d205ac23f01c2381c05c823f01ba038433b8675016a15542b48da8923f01a413b80d0816b02e423480b48d7735649288dcc816b08fc07080d501be02d405c805d1b8e383c6ee8d59073249446e686bb0ff61dcc48f928d07dd247e070872d8802385a35dc7030e5e1e0448f423f817219dc33a8c5d04d60c8411f84690aaa37fc35d927b241d1aee0468677017211a4218839f1bfa02046db8e0703a600fc02e840500e21b3c3fc872d0d7549be2e8823c9bff49bc33b80b90cea08fc234855518ba19e422b8dff24f6180a6ffc08d0cee11a4218839f072600cc014826b010201746dd8dff03a600fc1fd80710d9e1fe435c8721002e456c08082db029635ea937c677017219d411f84690aaa156c2ac84af011a10c41cf8393085a10cc62e826b034e020402e80bd0dce1bac3fc87e90f121dd49378dfd1c0e49f62028476a4f7023433b8431073e00a4216827701a203b485d4d779c0213146bb526f80ba36d41f683fb1bfd08fe11f92b11c0a08fc95892b2a41b189430e8675241908fe62e826b034e020402e80bd0dd21fec381872f0f0208fc937891f1c0949be11f8c5d04d602040d3805d017a1b9c3fc8789017237648cfc6770cea15542ad8e039c0e11f42048e0a9c03069c04092969bb311b47064dd387fe383a11fcc5d04d602040d3805d017a1ba43fd87030e5e1e0411f891f0dce1fe43c486cf0642383c1ff927d1c0209026e8c05d1abb0024038491f864209ac0d38081250d08fe33c860318ba09ac04081a700ba02f437387f90f1202e433b86751ba609dc11f8e1308da1554707855b24f508fe62e826b0102069c02e80bd0dd61fa43ba86e90ff61cbc38186e70ff21e243678321017219dc33a92851ba20ffc6da83ed0866104c21b84af2532247c11f8559049a031423680ad1ab9374e05c86250c3a19d46e98e1308da48326e9cc5d04d602040d3805d017a1bac3f487750dd21fec39787030dce1fe43c4832101724a146e98dd104f638626e9c05d0cee19d41ff8db507da104c25782410ab2))) (q (q (ReplayFast.packedGroup 6 0x10b66d280d082ab35646b080b50cfa19ec33b8155085a3644044917702d2247c0838da4885b35646b0920c82ab19d413d8d591ac217dc2c7815504d6020c05a805d0cee115c1ff920d188e33bc05e8d050dce1bac3fc87e90f121dd495d84791b2e384421980890859356605a80dd01aa03846d48d59231e36526b0c0b508da33bc235845301920554135808300ba19dc05e86e70dd61fe43f486cf0df235946db8d95047e45640b48d611af5359605a805d0cee36440b4810723ba35926dbc0b500ba19dc6828d931c2245640b48d791ac303dc68346bba2b205a46bc80f708df0b84940415584f602d433e867b0cee1aec237924d1b9a361c0aa808922ee05a40838d61123e369607680f30335358605a8d8722b235bc33b808902d2041c6b0803d02ca0174235846d1a92373c6ce8417882e36861ff84b700de0fb46aad1850d9d342e0448d0a88df483435d827b016a0324235846d1aaa36746a48cef04de11ba35dc0d501c21aea237c08508a602d402e80bd0dd61fa43ba8d051b2a08fc2379159236635ea6cec0b50cee36446858dc89aab02d433b8d851a1636b26a4c0b50cee364c6e58d0ba36205a2682c0b502ca104c3bd4cef835606bc6be91591b2d1dee04283ff00ba1b1605e91270dcd02e602e80850d8a356a05ac0b901be03846ee80b5017203743bd4ced853a0342632d18b0ee502d605c80e101aa037c05a8ddd1bea1aec1908c650442379a632ce070cee189430e8dbb08de16b46324c938cee29124ccd26124e51dc61b0927285530c841708bdc8173483c15480b902aa381c0aa845308ba118c33b86751c2a383c93d855482ab114c33b867508ae11548c3855524f6381205cc2a904ee02e40aa81a7255247820aac1550172381a0aac0b905524a4405c82a904ee49340408155229a017433a85f71b9a163c6fa92b31c2e09ac20091be847f11b470a415581720aa492680b502aa37ec6fa808100ba02f437487fb0e5e1c0c05a8677047e0c84633815f002249ba11fc0b9256a0aa20aac67708d6383c6fa87711b9902e6154827700d202d40408677192602e40d391e122fa03cc67f80d1010e02344898df11aa637cc0aa823e81730aa405c83391bfe02e41548c93133245348cb8c471bd1266605c8cef055219d413b835d05f20d648be8c93016a19ec33b861d0cf2189c291856f099231848aa82a7133a08dc45740b999260aa4040805d0172495405e86e70ff21e244cc919f1c112666040805d055202e492a80bd0dce1fe43c48c93055209dc9268069016a19dc7018df11b9215741908da51226386a05ccc93017245341ff82a904ee493462389991bed311e1ff805d0cee19d42ac8555095e156c9494999816a01ac33b8dcf23060c846238e10817345341ff8c93055209dc9268069016a020402e867b0cee02e44cc8da301e60344043808d1aa611346f989a1886e259a4ccc52313324a2a05cc2a904ee324c33a85f70b1e493403480b50102017433b89a101e603440468913134a02e41a380bc9343148c1ff80b501020174035867b0cee19e42b78ced1342367c05e83210172311e4898c47085a10c41dd840e99db19dc2ae91ad132a4a3a649c2a91926465c6f18ced229933be1549197254533b664982a9232e11b46f4862719260aa433a827706ba0be430e846d099245f433c867b0ade0ce48f0924d016a020402e867719da341405e8c610472342c67d852b19dd318633b867518d631842958c5a9a0b11ac64982a90cea09dc1ae82f9067245f48f0805d0dd61fa437c8d051af20404683c4b70281341637587e90eea1ba43fd87810dce1fe436783ff19260aa433a827706ba0be41ac80c5019202d4040805d07320fb420c84b7086610dc94c8d49054e02b2676c6270c3a132433c867b0ade19dc6cf8d6f0aba12dc6764c93a29a0aa492680b50cee11b42358cff192637c46e487711c0933fe0d381a91bed324e040805d19fe02f46498d0504d63782682c2a9249a324c6e149998cf619e40d8855d0ade266267fcc9307fe11b4154924d0dce1fe43c4847d1bd211ac1ff8dc31bc202d433b86751b3a0c842958c6a9927088415449a19b4609ac6cf49998cee19d46308cff19f608e41a38dc481731bac3f487750dd21fec3818d5b22a202e46f942a985520a6e13c829a8ef719d413c835906de45f46d0472da34a02f220ec26922b50aa620e8df5083a0aa4229920d1c0e119470c42a98552107439681a7010201749069279017a1bac3f487751c32374c703472d816a19dc312861d0cea0324067846d08d2371c7038dbb1c1e16c42ce8d0518ca341c2e3833d2376324c1538246855310746dd81a701020174396920d24f202f493c80b50cee189430e86750b6226843bd859d1332319468383210d160aa46e7477b8dd21fec39780b5010219dc935832103a649bc633472d883a02d433b86750e5a385470c868b18d60c849248dcc8ee30c842e28c668e5b069c20e808100ba11ac7078dbb1c0e0e6413780bd0dd61fa43ba846f0e5a0fba237c5951c2d10766aa841d08de19dc33a8c5d0ab2155490684af0ab637c41ff87710ef536d63b98d778ff61e0220ec41d1aab114c22b845b241a383220ec46f083a483493c86770cea1564257920d0102069c02e80bd0dd61fa43ba877b1aee36da6a6c08d08591dee02e83ff0ef5) (ReplayFast.packedGroup 6 0x363494e8cee847b4a7467f40b5816a4532119c2a91a6102d605a86fb1b2502d605a82330c52187418480b9233a4a7411e823f055308b46f0423f8c4e187494e84c9241a0c8411f8c9324ca0aa46dc8e051c220b8425b8bda855319ec93284ed1b7a0b845f2841317ae113435d8448847f189c30e84c908a646e433d86790ade0aa4932823f020236e47028e110dce11ba154c67717ba31846de82e11af908fe22984ed24ca36f46d5823f02020b8407291a2847b18a430e830900e219dc6948d231a6242c415442338c5218741848dc51b9636b46b782e11ade19dc30e8627253a37242648dcf096e13b460940b5a29a483405a80f300e208cc6928431055608f2119c46d016a03cc0388417046634f4218823d06fe37a220bc0f300e234e42188915047b073c86584d1238908ce8dc8453016a03cc11e80b9233a13b411987fb0dd21dcc39187b1017a105c21884af0a6e156c15581ce8863019c314861d02a208b4180441789da46e4229806700e219dc33a8d291a6234ec69b8321073231ac20b8537095e474c0a844178a5610c2119c4ed08a61e0420b82331bea37c41cc8419086e10d46a98def0d77011c85f423388da1cbc38184ed0cee0c8411985d118cd105e39780711a5234c40e983210b8a090205ac0b9082e36546c180e5016a483220bd20d047a02e423680b5082e1b9c35d8dab01ca08fa373ce0f01ca369a35dc3210cee13b4522443188ea0fb220bcdf501ca368a1a3c0711a4e039469d423d80e234ac1168dc2817302e413582691b6502e66bf8dc4816b46e42368453233a01c405e80b5055602e411e8d25045a362a11ec453237202f437587e90e4a11b411e8db31be235748da423d85b601c44cc90b1045a37942768de88173114c8dc80bd0dd61fa439280c904f602e43798d848173114c8dc80bd0dd61fa4392846d0c52187405c830122b636cc6dc8dbd09da2662119c233047902e622991b9017a1bac3f487250dd21fec381846d00e202e41908233045a081c69442338022074c0af8db909da36f205cc071045a34c205ac6ed0fb61ed437487fb0e06114c6e28dcb1b0e37346e78d9f09da157429b84af239101c605c92090e4202e405a9199123e0224141806922ee19d41ac86790cfa0d741768391037e034423682f900e235c40d68dde816b247c05c87210cea0a0c1ae82db06b20d7c8be86e718ba19dc044816901ee45dc0b5915900e202d491881ad1b5502d66b581a31af901c690780b9046601c41418347016a1b9a1a3c0b90ef601c6119808d0cee01c40b48033086202d6235914c80e308cc20b80b51b0a36241318071233108ce6ac80b90e4219d4141835d05f249344d0920f0cee1aec044816901ee45dc0b580b90cea0d7416d835906be02d40b2917d068e08e411982a713ed1aee05c867506b202d40b286bb1b0e098411c82331b1245f46239155054e2292623cd951b0635a433d861d0cf2189c2368d97099215bc9338d90934302e4390867505060d74176835900d2017433e86770cf2247c044917702d203dc4d08391037e03442298c47017a020c0428d48988f02e433a828306ba0b6c02e86eb0fd21be409f80b90cea0a0c1ae82ed016a375a4d0c677011205a407b917702d602e4901867505060d7417c82db06b20d7c926806900ba45f43738347018a114c0419179017a357c01e9172923f02e4390877b8cea0a0c1ae82ed016a362a390d20f082f02e405a86290c3a19d413c835906ba0dbc6ea830480e302d402e846b255e4ac4019839f2296363c6c48d911b0a361c01f83fb01be01c436787f90e42105c8da477586c206e20aac1551b011bee6c385c502c902e605c920e8dcf19f433d8677188d1aee05a9210885b020c8f843479ade48c46cf40b9817245320aac5c71add02e605a867d0cf619dc13d8d59017236346fa808922ee05a40128107085a02d46ba8d8d24360174229846b08da37cc6fb8df10732368205cc27b016a19f433d86770172341405c8155016a1aec1a3920c8d7719ec33b8089010e02346a5844d1342364a1a3c2ad123d02e60aa8d59016a19dc30e86750c4e0324229846b08da33bc37380b91b2a08fc707915902d202146bd84c901ee12dc6788c5b068e1aea373c0b508da33bc22980c91ab209ec02e8d9d010609ac05e86e70ff21b3c6b240b9816a11b4677846b08a603240aa8d5904f619dc30e86750c4e02e46a48d931c22020c135915902d235e426480f7096e33c462d86bb868a47c205cc6bb249a02d42368cef08a603340648d5904f6017433b877522b205a401880f70ef6163c6ad80b90eee09ac3ed8dcf1ade1bec683477b8c52187410c822106051dd635d924d016a11b46778453018a03246ac8d8704d61dec2198435086e363c6a58053054a02b235dc0b508da33bc23584530192356413d86770eea36e46a48d931c2209bc04186ba8eeb02d42368cef08a6032413d86771ac245640b4803104961dd41358d7f84de36b23bac399010a0ffc6ac805d017202f437587e90eea35fc1f64d61816a11b467784531ab2361413780b9082f16546cc41559ab209ec05a867d0cf619dc0aa8d8d1bea02248bb8169004a041c21680b51aea363490d816500ba114c235846d1be637dc20b8df082ab356413d80b50cfa19ec33b8d6102aa34166ca8c47811245dc0b48025020e)) (q (ReplayFast.packedGroup 6 0x10748b7878698270a1c0684bf9850e0d523d1c7a30c212fb68fa807497af45ac0364b9187460e843184a4583521f0a4d0c6a90cb2151434e49998e8a1cea4c1c7c10abd0c1e183814c923f120c1d6849c860f198418042ff85fe188c18346bf83521afa400c06122c11cb6030872c8ffb035c8e54159810a0562361c0630d851fee04192428ff3038493e47f188b246b23f4c52313051f9e13292628fcb09bc70047e188be46ca08fc0fb023d088e0cf82228fbf067c94d47dd833e49b23edc45722a11f5e03f8dda80e301c4858407380ba01ca037c05d00dd056e040815a840f0184103409980fe026204ec07f01390576040815c82bf02040af43ef80c60fba04ac07f0129106e042841a87db018c1f643f380c60fca1f8c06307e10836030820c84170184105414780be051a0a0c05f0281050e02f8142828b017c0a2413f80be04fa20cc0850831025e03f8096813701fc04d42418106090220fc085083d1f563f887e48f431fc43d047498fe21d22387c7fd0e1d1f2e3f487ca8f871fe493f46b98ff21ae23bfc7f90fad1da63fc877e8ecf1da43b347578ed21d5a3a1c7690e851c563b487148f831f0c3e047ab8f861eaa3d1c7c30f451e6e3e1879a8e271f0c38947cf8fbe1f523e3c7df0f8d1df63ef877c8d7b200435e475d8eba1f3a3dcc75d0f711e463ae87908edf1d743b747b78f6e1f723e6c7b70f991ed63ed87b48e3b1f6c38e40178ff6005a3b5c7fb0ed518463f386108d7b1f8430840178d7a005a35cc6b9002d245619081a704d60d22452c27f04951076030841c8f0f040402f91928c2b067430a474b8cea1d2a3c0c08b21e51dee04590ee8487022c12147718c66439a3adc05521bd10a604684288163021c05840ad810e02b2215c08d085510be046842e843301a410c424b8116092a122c08b0489091e04582468493022c12446a38cea1a8a34fc6750d3d1a7633a869c8d4319d435045078cee141a284c6770a11142e33b850a8a0b19dc282415180ce054203dc06500f502ae04380aa8153021c05440af810e02ba0a7c067029d0536033814c895b18dc25642d98c720b62339c6330ce5058e044816282cf02240b3450d8cee1432397c41101791ca602690be8e4b01c469e472180e234ea381c0711a711c060388d368df701c469946f980e234b2379c0711a511bb60388d268dd701c469146e980e2349236ec0711a611b4e0388d408c2b020407d816d02b51636082814a88f71b4c3f487350529105e06f91f2882b1acc3014193a44a2e420c8c1930d0a06421c7c3830d0d0e361c6816f02da3bda1c6cf1902e23d620a5c06702950e2e0d3806105c249121c3c78908f501b602e806c868f15a40e4429384ca0a4a14dc569039508fe2aa85570922142a11ec7b70eb508ce1c78683070d05a67ff82e11f3505963ae8786817b0a6c05a40b98ff21c0205ac0bd1bca02d405e8de0816b05a405a80b90466087c05a81530c5218748ac80bd0606059433c80b90cfa0e240b4918f0cf61bcc22686fa82d302f46f080bd0dde087c05a86290c3a456405e83030cf202e433e83890dde45640a9816507161bac03280890cfa19ec30a86770c5218948bb81690062041c0cd82d901d2029c101858d079201ea05ec0b9016a01c405e822b1a7102f6115808502a605948ac808900e219f4314861d0cf234c46968d230466099402f81ab071a479469380bd06c22e14914824d06120a3c20a8770846702148bb817902d6463c8ac80711a5a348c8fc8d1f1a42099402f81ab008208cc04a86dd0ff61ba420b8d3a846701c4126824f170a34aa05ed15900e234b48f28d231a4e06ac1b082331a4203e403891591a46017c04286770cea45dc0b581b90e361c743f487db0df21bb40a080bd095e114c22f85591a7908ce0388d2b1a5a19f490c8d1f04ba093c2e28bf8844703e409f40b980e202e411082231a5d055601983e2817302d48ac808900e219dc314861d06120d1c0b48031246a02e411980890cee05a4018923501e6463c0a9816522b208fc37982ab047a19ec2268154847f0dfc116823e847b19dc044816901ee00940a9816522b219ec13d80d1089a114c2368cef0df6372c6bc8e0f1aae3844702808304791bee37d89988de71bcc6b946ef80e234ba11fc99900e219ec6948d391a460b84209844d047d0d1e0388233016a0d1c1528b8487171c0c4cc4347816a0d1c116838a8dd70124375415582aa3792375c0890cfa19ec33b921682ab26640aa8413047e0b846d685c71b7d0e2e33e8679071602d48ac86290c3a0c2405c8de513324564375815302ca19ec04284150826370c6b981ab0de608fc22692191b62456c39487b70dde1bf405e813f01f2357c0728d668e07104c6b986f3047d1bee209823e8de70b846d8423f847e2fb2375c05f00c235b21a3c15302ca456404480711a5234e46938d2304de068417083471a86171c6958275063e092a1a3c08500c201c413d8d3b068e115405e86eb0fd21c94379820d03a2074c1258d2a8de701c46a085951a6d02d690780b5044601c41108d2e8dcf0ff48df46bba3fe0902237c2810bed08fe33a823f067a3022104c06104110aa603282a888631bb405e40b5816a483a20bc45523dd0aa6268807a847f19dc5f28bdd08262f5a05ad249016908f625b80db23e102d605a914d047a) (q (ReplayFast.packedGroup 6 0x18c292ec2690419495602b84ab07c534860d2810102da34826e6cdcd0cd9368619a81971b42041c8a45251838248d2923ca2113d2046c5455245902620f408d881ea48717ac32b869ca3c3122486dc6610c61182635b90da8c0f181c30491e0a46b146c2b7523189221322916c31b241948a62bd90e89c2743a402c8e12a43b14a427743d1866a029c12e43bf877e0f4401b4155803a055290dc34106c9486602980b0a42f39ec7fd83fb1ff948467f88fff0b8e401a907c5d1116d47168e288b68e97195c3a551c58ba2272a4c8c5d51375261608c849e90e347144384981930226142948990936309a43e149a58ca219ca4cac9b1132a14ac4d249b18a4a14c44d8520d8d6219ca904c0c9011a0224310864f0aae14323cdc5191ea11846308879b0939481e290844c92d7175c4b54f479ea63d1c0b78eee9e8b143c7a248b38fda1cf46b148ab916622aa616cc2d1f6620728f9c11b0597471c16548b38b9e22ca616cc2d105946ee1978087011247ca616c31b10ce46ec18b85d111aa30b46a85203846e218a8ffc7ed23f31cf46a84f51811a021c2264f45811a02242a085089e23022c7a28f1102de05c47a84f119e8a021c0458eeb02da3c428f9c51b0386065a4b5c5d112d547be241849ea3630234044851123613cfe40b88210236210279ecf3d1dc605bc79f51e1893e477616591d78e861e726b4c0870056006c0448d690321474e043808b04b946c6245850a9f670cb48d84f45810e022c0448f031f6605cc7a251cb8ba2229a473d1cb12020cf447351cb86760d144a451c98076369622e8da4a38b174444b51b1810e022c8d851bf811a0224248854b0a19228645085d111a946c6150825c9eab021c0448f499eaa3d227dbc643237d3d568d88f5502e23c527a4cf491f6d46fe173866b0d961fda6fbc6391bed46ee2e888f8a373023404484910a1546d601d806f248e1f5a8d9c02b02951f563ea88049eb30cb47ac4f499e9205cc78351b182da05bc77851ada2d604fa8d5c0530159469e302860b097507960f181e50c6146962b48556a3430404889519f88564aac289813aa333021422f87c2a32f09bc0d791c0a32703b412a80aca30f09e41ba8354a1330d943b087630e7a1fbc84c5183809601ea3ffc7ff0fd5460621b84351de545ee6e6909ca2f335541f65143a28613c28b9c0eb1df1459622b83ff1aaa0fc28b0c03b086e025a8adc055026d45563578686a2a30694080815aa29b01bc89dd28908f1449e0899148a227017c8d350f381f205c40d2815b24ba0502877c059006d439e354869ca1bf1604865c65f0c61431e232859107dd42fe086814e828b067c8d58144a1630aec19982d89f9309fc1aa4fa5899613441ee4f9b81da02b27c5c34522751e5e24087969f131f0440347978462127c3cb88049eb30a841c84f198d621a1a70cc5170d0d04ee2488506826b04ec00e81349c2f0f2487443e58c66385a1edc3db00420f9270bc6ad0d0d385602984431c270e7c1ee4e118a521582707c7ed223113de29884f69c1b1204704c7950939381e24584ac9c0b0cf41934e0387a612b2700c66109910c0e33083029bff14ac2b04dfd85660d041734dfb8c5643a402c83a107b937de19586869beb1acc3434df38d0617ea6f8c6b50bf537be29484f29bd302040428dbf0f53120c88987a89bcf183c1944de58d6a45926f1c27f06b1377e35a86869bbb04ac2564ddb8afe15f401b4dd9891614126ebc6350d0d37562f985f1038215ba6e9c5f301a13746320866b1b9b48ac1b241c1838203426e4c11b02ed371e8f5870c9b8b0ad41944dc385420e220bac08100fe06d40ba4dc18fde19aa6dfc48309e936f613f835c9b7701843bc91bd22c6470400682089b73021c07580d09b6f1a142244db38a26142a6d6c053015536ae6a692ab073e42ea6d4cdab034a36a26d5cdab1f1206b47e44dab8356069c0d78f8a9b5306a40d38fa49b4f47543b94da5873210046ce4da380be12dc3f090d7028d0d261328361225608f41a44da18a36066a6cfc03f07f636761f78d559aaa01ba6ccc50f0a32059c00e80aa9b2f011c0554d95821a052a2a4c5491b1f12442824d8d821a058a6c5c11302c5130626085049b1318c40ef80370afa080a6c1c1ab05c204fa6c0c4910a1e14f42824d7f81b6010c21e80989afb058c8ba81150a0935ee0c486869af316143184cf1831606246784d758a3e1a1a6b9d25307d935c6041826b23011aee041826b06421aea6b6c51908910e2e170838b22de081a0b4c169207d35ae5c883dc86fb0e141be86869ad304dc28f81968a8f151c3548d678be21a726b2c6cf1ac311643e1437986f21a1a6afc6590d5215143504d5d8076101421e806f1ab3491c04b4d538bf21a1a6a5c06701a109b613691c09a9314743434d438642069c0ad4d41872a0fb269ec1bb012e475438c4d3b97220f8269cc2fb05ea18c269bc287218d34ce8fb81ba9a630ad41914d2f887a025a696c2c90e7a1d841b14d2b8d360d721b9c3730d0d34a601a83de9a4f1a0c3014d25896e051a691c7c322f534860a0925d02b9324e64983549a3f13140a84d0785b647c2682c2db06a933fe8fa806e99e315b43434cef8d360d62649c2870d390e1e3e1838698c30e541f74c5da3f61e3212dc05101d6096c0c480a898b71a6c143835a988f) (ReplayFast.packedGroup 6 0x71c199833502fa0c741228e6105b6311c74952c180ca3b3c849855b095e3aa40eb8e7101ca360c97c85170d664b0297cc0651a6a1c041fa84e525ae1abc85452c183ae019475490930ab639c476780e51b0634d438086869b0701940338e4b033e03e40348e810196016c97c81bb0e3646a41118d8305b64b0297cc065004a05ac97bc16d25c54b5e41e83f500ca00a400c883907ba0eb4761509380ca424c75452c19d6e0dac1aa52a1a1d218ac2565093895e01941fa80c109ce1ac476792a1212639c2950c55d10994a7603492d685bf147424484ac83af075c16f907b80ca41ec7618ecf08063b4a83dc3811d960fdc76e4ec788063b3a4bfc0690c4f19742d6438187fa3b1a038c523019a019c0328029004a189c30e86770dd64ac48a584c9096e01c44bf42df8702101c20282df210934ce699806ca0f337d4964500b8d6615ba7d3d079081241ea1c0c1d705be412483d80692016019c7d380cb07022194337922d062a4a7441143818b6e16e442c922910a50b7e0eb82d587f60ffc200907c828b016c06e880b10ca051416f886883af4b0c012801905aa4a840eb92c125ed0de61c08378a5ef019471c52a183ae01941ff83fd1c79075e03292a103ae3de296ac4a70d0d4a86032870125860fd4014801909560f7496a86b325414bd611b9076a5e7019c315861f09914a86950867125a94bbe3ce874305994b0e03292f325864bbc75652c3a5e60ffc96152f380ca3aa4978d05108124152977c40120b94bb6364849ca5d7118c02d81ad096e203c974c0df04c61f0c88986cf000a01b216fc2df214d45c606680cb00524ac48b880b4a5cf074c40051cd84d2473295cc1ab25711ffe3ff91b6a5cb14641ee52e382c63982970c43908311cbe1aa8eb68df3019439786f8a5bf00a400c86370c6a0f8296ac4ab25a9471e01280190c7218dc09b472f819a019401492b1073b1cbc381439ba38e358a171cfdd07fe3f6a16ac4ab05aa04da0ebce3708123dea0eac1d703aa1af216fc59d04e247048de83f300260e741cd91f105c60b7c96ec66725b71af43f552d98eee46f486a91c1001605026fbc02500321ad43438df7065e04c296bc5ab10b13b1e1fc8ec6a52b2194335912f0cda18ec42c85b925294b560128019026e04cc969c63925251ff604087fca5a309bc95c52cba10a0fec83e52c9a0624af46ef52c188023e022d7c73d059916ae2d7861f0b5540c606081ce9f63067c7d8501d87f6412a7dcc4af09bd3c5e80e824f20613c267848fb902e23c5a784c17302da3c2294fc6c921c539a635386869c071a9c6eb438f871e0fd435884e6871f0e3c23983f50d6220e494f885309d2122428e8e029a7f18f4346438f9a7e1014204838f0d62219433687ed0f2a0464250883d095641ea69fc3f50d620e3c03284e908e63b4c2018ec310ca20e42dc83d310a511d60538450871f0ffc1fe847108e611d41fa86b100ca3ac427486b125824b4425780cd1a7e1a9c1c785549a7f1ac496092d100ca0ff41ff83f71d96129c1fa8e53254238f407c84af00d23a2469f92cb019a17ec34392bd2552067c964838f04de155434d8ebe871f0ff41ff80650d620fd41fb8ecb254238f47298d3f25824b2c0608e692552072495e84e9039e147c1c74e69833e13ac07c8d21028239a437b85011aee4b3476c52d187ea139a94dc657253536d66da8418a59f0cf489652cd873210628d0c1a5234120360129148828b016c170826f101a0512965c0cd00ca19d433b85550e4922ce459866c9c474b2c71181711ca94b2e0b9816d1c4122362ea888ca593202c88952c7a58a3aa2961c0651d520ff475852bb8ee24aea6cec015000e3672729c06700ca394c1fe8e4aa553019473b83fd1ce11ac635886710c06217c15285d110311ac635886ad25511ac69618771257620d435880cb06b6033426a882f0aae21a4411834120854b0e032883509aa136c2078843107a0eac240849d0f3a1d0c18c8315103e208c95fc2b305911ac618d86b10ce6194495f885920a601a49619002a58b0ffc20290489b4f369c04b52c38b2a417a906c65506264832960c0651dbe421c2048ed0a5534aa40328673257e414c76fc3ff07fa3b7a696c2b31a59367e1ca8d9ea57f0334329864f0aad45be106916f028d4af606081cf065e0722849c31b039d422684990870b264222849c5950b3a424a956c6512239260e4c18690a5534ab4066884d10d24aa495d8823257e4834329855725820ce495e52c1a0860d1441452bf904621349568869105e0d0495ed1111307260c40352bb819601a403382ff0caa48341ac52b586c64ace3b38808a54f0acc1a086490d224a9c40152ad8ee24aa618c8315109a208c40f82b30abe1ef4953c73d05914a8e19d8828a53f173442f4fe385c23f8a94ec2e106aa419294dc0690bd616ba7d7c4011f5d4a6694283e0a52b4a144295293866642aa948c81f1aa220a2947c5150d0d4a3642c883507d2210a943c06900ce0aec182528580d24a062bd85ac8ee3193c3b84cd18daa1ddc1ff8cd08d871b0c104527f84e2082267fc47719fe1e3293ec04701d201ea6b3c6a71acd49ee14192bca4f3110c93ac39f085149ce2b481cca4df03ec0b8815ca4db196c34f44ff89fe4522935c4ed02bd499e0d28101028d4996075817b0151498e2499261874e))))) (q (q (q (ReplayFast.packedGroup 6 0x148c23192f3099225fc330865910b216dc205814520310b56139855b03ae06c41fa92df07564b0c1a680670cde19c4358852300e212dc42184cf099220f423f8491093a20343ce87430fca1a1c40782d51a651f9696182d3252109ce961834d07ea00a400c884d04e619bc26984d925324a32139c1d7109a0fd40cf83ab01f20d34014801910ca0e0c1f084e5107a12bc0a086ff0f720e3c139866b08c6359429b46cd890638221c7c63b0c7e4a1442c427387ea075c432838309ca12bc41e880b033e0de41d580f9069a01a433587ed0fe61fac3ca877d21420e1c43486910d1a176423282730b56444c42c80dd0b22102a1c3c0670cb21514264847f09390e0e1c1834d07ea01a42658d0507a64a3425b84b910a616ac2dc85d90cce1fac850868d253621a21c1c34d07ea01a4014801907ba0f7c7d284d91a0a4a3443284b7097216ac94285d90cae21a41bdc6cd0d190de61fa92df25860d34032802900320ff41bd838f109a4b041c183dd07be3e9426c928d0d66180c369928506f21a1c32f82d306390e0e1bd838f10160d341fe83ff00d201942198e890706098c1c34383869a01941ff83fd2586089c751437b869a0ffc1fa92c306f64aa496f80c1005200648b881c9257a0e0c3f292d507b91f968b892df21550dee1bd834d07fa0ffc1fa92df2586019474d91711c621f940e18c4686f70d341ff81d7258626c41bd8e9f09964aa42b48ecf07fa0ffc0328ed91dbe10dc25b89629d9f023c8624e9f894e0fd496f8e9b22e24b2274dc3ff25510dee1fa837b0052033495881d7069a4b0c4d884a707fe4b7c74d868725520e0e1c190309d370ffc95e92a886f7075c1a692c31362036c02083ff07ea4b7c07c80cd00ca00a426c92a90ad23b7c25b837b085526c602089b086f700a406692b108660304032856d0ad242a41bd81c702d605f49498097063a1b7c16d91a924ce051c0d68e6693630fd496f83ff005203340478e9f256200641ee84411d9e10cc06d807f07fa115c06580c100d2019402d802725523a242b6856921523b7c1bd81ad038e05ac19a8097048a1b6c4d88e9a9d9f0fd4274867125524af43434e9f87ea00a400c83dd01823a7c862852103924aa274fc029003211341ee438781ca067c22b805b070d1b1e363866c9c47025c0b581629b3314040b34d83833e038c8894bd785b63f2216ac34d03ae03e41fa82d5094e2f5c20b87df0d623ee25ebc0dd007a2f5a16ac2d50699359624192ec9a6b1f042b14d33823201947118191102534162658842901f00a400c8447101d1bf625b8842882f06b425b8140869b0d3497881d7069a105c37e47e5818200640e381c9015215ac3044417844e032c03487e5101634cc1b890310ad2105c204900f206e420c13180df035a34148b6441780d2016c80990852072421c13180e1082e06b46b24d338fca01a46999013210a40e4837826301c24ae2699c0690812403c81b906b04c6037c95c47e580ce1f92678cfa7080a101c8424c47818240c467881c68dfb0d3437e8fe908123faa3f2cfa908123eaa37ecc47071e0d3420487e503ae037401e86fd1a650e3e2ad838e9a67019c7d54c478fca0d340eb80671f52067c07c80dd007a0fd40368d330d9e1b442ad86f522ce1f7c09084af093613823f2c1d7004a05ac0b687e502c63f2a3f2c02502d6075c1a6840902c61f92407c4a707b91f960b68fcc8dfb067c69944f981960d52238c19f01ba34ca1a6c06503ae3aa4623834d1ce211c4767855b00ca019c725819f01f205048d4871b0dfe1ee469a87010182009407281bb1b0605ac0b9816d1c5639840b38d9909d61a1c2b38ed108b214da238c06500ce392c0eb8ea9188e0d34738819f01f205048d4871b1d9e03941c781bb02d605cc2388e2a871f15741c7447180ca019c725819f01f2050437e873708e213e4749447181ca01940338e4b033e03e40a091a90e3601a47408025010609a4889847125ee06ea27cc0c1003202a4126806900ca3a0412a8e9f04c6038c148437f82e6035c04b434d80ca019c72580f9101e3b3c818835f00ca019c72583711d6e06ac0348e8106fe3a7c13182e1028e1bf411e834d0d124b5c07384f923e21f9403f8e6102f638aa27cd2bd00ca34d438080cd08b211547688ecd0aaa13e483c480f80ca019c72580f925ae156c0e185691d9e3b44849880f23fa089c74f51fd80ca019c72581ad08b201a474080cb00b6098c07391f10de20b6c17087b91d6e14e4344835aa12701940338e4b0ad23b440d690931d9e11642b692d70386146c1fa84cb20f6019469a8701005200641ee92930d0e0c7416d91fca5af01a40328e8100ce392c0608025068e071c768837f06e23a7c75b8ecf01ce11643f292e2a58300a400c851725c947f603480651d02032c060805b004e0dec0e38189066a38ac122807f01b647f4749509380ca3b3c2b48ed108b215b42b580691d0234d438083f50196030402d80290032009c26c907b07ba1a1c219837b038e05ac0c483351c56091403f804101b6025c74989b10db5311e0328ecf2126156c25780691d02019c7258ea90196030402d802710164b042b5856d0ad23b440d68459188e136496b92f908660dec0e38189066a38ac12280db1d2609a41c34c4780d2019474080671c963aa469a870101960304013868706f6) (ReplayFast.packedGroup 6 0x4ca608c82caa64f0f34914511fa23e12b2992d205081d4c8e1cf842e97771a945dd53218296132298fcab719af17545054b7399ae175c5b9531d8baa2d2298dc57f21d14c661a082308f7f1efc33553178cba18c298ac1c720154c4e23585fe999f173c6675311836a486a987c51109164c3602c805509594c2e8a7842e9a5b0d0469651318a4244c2971d2e30d194c261528414a13306c484c53078bb61914346512985661f8c8944b718ba22dc2842c1b521094c162ea8b80a60717445bd530181d602a297fd21325094bf62ec85fe8f9b1f343bc52fb8a561a32976c5cd25d94be6159864d0d794bde156860299d34bdc97c85d519d14be62e892f796c617345b25213a426180a92cd2590c054bce32f8304a1571204855910497a32c742e88bd097472c242e88ba2a5e315ec566c65f25812b2e56585cd15992b2e5658b02a5df49fc84e4acd8baa2b32976c5d1168d2f2e2e68acb8ba22b2a58dc6ad25c92c5e58b8b1b0baa2f2a676c2ad19d9287e0da8a1ea5cb195418a8672962f17342e88b169777193c34e4b0f961e17445dd52e38bb217ea96fc5d90c014b7602880b0a5b70a242ff5261874a498296bc6810bf52d7e2e785d116bd4b5635685faa59316ac66dc21b0bfd2c362e885cf16192dde0d8900a96bb0a243014b5996b22ddc2ea85d316b92dde5bb85d719b533865bf85d719c12d662e785cd0ba22d625dacb1b0bae2ed2961c05101554b0610a85aca10b0d048424cd58b9e173466a52bd8b9e173466e52b9874e1612957c11b2553181c2d75295a52a10aa94cd14f08554a562358600a5270a94301528da51a2f2c2e98bb4a51b173c2e68bb2a50b11ac2fb527f85660ae2935c2870c01371e6e48dc71d1137a608d8de8a4bb19d432c8630a49b06d455545b18cba16c22d7c5af0cd5492e0928036a48706d44f64ddd8a3a0f546ee4dc18c7a3702919c31105fd48b619d917aa43b1a9471a5209828a257a4adc14512b524ae0a2892aa3fb0d048bd4959828a25628f2c51d078e04c425650ffa1fe0ca28f0c0310066092c06792aaa3b300cc0108136a2ab18cc8aa519f892600da8ced24b0cd5465e32483410d1d45c62bb863f25b9459687f8dbea23711ac140911aa29f0e9c1cf90e8a237092c01a92aaa20f44243475101879248a2859c10d02cd368e3f6873d0f2a368a855d1d7093d424e15c866ca10b1cfc882507ba4c64aaa81cc57b20f51ea63d49038a0fb17345e6507b8ca2169a83cc11b13e116be2d787eca073120c90e5037892a18c2818c495029238024edc11b13b5344e68985291a11406685086eaa027039c3624f198c663c626e2cdc5220e3542807c6a70d453f362bb85db0b953f2e1968dde9f730f242074faf8236279a3bdc5950ef53eae52c83e914c13ea619e91ec918f05144634fa782363d827c5c5cd15853d8697784a09db31904335848105664b6a767c5cd197938d632786a09bef48cc3474da3a236127a6d0c9590b9a25526cdc0291bed33fe0708cfe9b27146c6d04d918c923e2a6b8c1a71ae11aee0d386ba9b0f11ac8cf4cd181c233426c2c061232d357607091649a5f06b46d1438b84de0e2a406c08710190e0620083809a0f06a493547fb8c6e47823f4c0db1a5d13de24284f68fcf036c6ae47e184d61fea3ebc0e50fe11c9609e87e88e07038c3f346f980c61f821cbc455072d0dfe020837e88eb148423a46f38ca64822375c3412221088e02f82228dd303543eb4071810202146c98d910106361c9268d85255e366c312861d1c6900a601380cb049600948a5919d00ce019437586e902021c040148677019a4aac381845d0df201a437982630cea01c43928559095e069405a91d923ca341c1ae4ea38d4e490a74fc6a522013a6e2ce86c29d1302040418dc49ca711b414080d09c6b16742d8885a9c6304641664d9d838648d26cbc651245934d694b8003001e45e2699c62d0b59346e31783048d8736743614d0588da1a6c2aa4cb183a64972623c54b02752ba635486a09363192c32086471a35258e1ff8cf0901f2ea4658811b15d113fe08a84fe901b01940748d368fff03a46cb47e58916141a3bec583006d1dee31e914f0d190e5e1cb843508311bf60f0877a8a07045428191488c1311a428085548adb0434900440b8a360cd46fa43e783b208621c7cf61045238d21c3c26501ce42ca1c1c05301510d360e48609038d075e2ce927e828b019c0a2806503ae394c72741d7869a051403383ff1f5d05161a681d707f60ffc200814520f90de628e84ac85ab05ec05541d7828a41ea0eac483093905161a681d5028a136426786fd0d61051696181d50cde05141bc83f507560d34033802900320f8441e9285251a134c42686b10a46132423f849d0f2a1ef42b141d5901605141bc83f50756075c07c834d0052006443282d507c21394274883d071e19ac3f687f30fd61e543be838710d20e0c942885907ce16dc205803d03aa06b40d587fe83ab12bc02d81410dee005c034806720323fbc0ea856908fe13221c1c865005200641fa82d507c20e3c96f84e9258219ac3f6873d09ca05141bc861d0cba21643f285b70d0e15b47f742d590ca05141bc8383109a4a5469a87f484e74854414414584e60b5494a87f50f821fcc3be88650ab60fd427484a309ce12bc0cf837907560d3403480670abe)) (q (ReplayFast.packedGroup 6 0xab415584e921c237ec31a858b03d608a470982c5073a18c48d5828918b231ae32e84e498b343841d586631b02329c5c181b116c22d7c88c87ed0fee1e543b3836927352e0e0c8815318d62e0c5288ac5141e31645144b83a2321fb43fb8b830ece0d8c9c28a2b867a28aa9e5c6cd16c14f2628d80d10a7e402a366cb5f22321fb43668b64a78f073c8ad53c58a9203425cacb6116be44645ca8b130fda2c5439e8d5116194f0e463895b028a4bbc47453c18916123c8a453bf8c5a187c9ce52e98bde092a2fcc5f9259146e606181cea2b7066c0cb810722b533de9c892e8994f015c09b4c79a372343401b4c3b98f2329a5cfd24904960a042ff43a989260ea25cacb9522321fb439e8d51187a30ec2948b9e936326c467b4cc584023312883c3330336065c09193be98a30cf48838d50969308dc7024b418a7a04ea59fcb490b9e2cfa59ecb41167a0eb459f4b39878a12342564b158bae17446284b13a2321fac85087ed0e7a2ccc19e8d51225a2c542948b1296672ce42e78b32990b175c2e88c8496131fb439e8b08a77f022401b53bda122073a9ddc68303354cd69d185fea42b02fc99a4bc5811a2f125e9c341067a2c7a5c1c74f0e7a2e2490a8d5117052e265c492ef17a52c265988d5116114ee631085aca71705849c550db8922436a91cc05921d11fa602187e898d7293c5618a27141a316611b8dc498ab48e40cb4bc5873e00da5d7c0f90281247e39e8795123e35445e28bbd175e0eb45db491f98b231ac624891f18a94ede95880b4a76b0e9421453b3829a0c1239fc73f05914ec6315850a8e1309ac3844cc5866633129a4d3490a151c261908708a75f0a1c2fb4dfd8c9237f28d0c4b7234131e663c833b18614eb619e8364860f0aec1834c998576436a183c30705fd321e6438c9885c70b8c7364d0d8a2a12640b08bf119cb43ac2854bf18a2a30dc283842b02c2434a4ccd2bf133237f25cbc66b0fd642846728bdd172e2fc2672c24d16c1331685782bf275932be66285cf195d2fee32f939f0c612f9e5f38bfa82d330c468e8ce51a1a104c0b453ad82460b625eac33d17a94eae01e806e978b2ef40ea8bc4a7530c140888630a123030c1ac5087a10e3b7c84853a787fa102475450378cc240da9d2c123006d0afe15e82bf006d4e7e160939ea71b01a4065938ca747030c06285f6a743124461b539f858600da974c5f70bfd451e3598df5214b17f4650d147016931ce31e90a48d27155c23685fe8d1b1a34349864518e60cf4650437b8c7a0dea621c06125d12fee621834517f54e761ac8300a47f48fc05a512f8cc212541618630972f1a3c3468345172d2f763478bdd0d1937d628d8df497bb465c19e8bdf0a522f72643cc7f190e0eb46444d65814e481a5edc33d06822f6a64ccca7194631fc6448c991aca44ba9cdca5703aa296a9ccc33d06454da619d8a5095434da45508531152d4e5e55493958a4a2a7a69ac0631a692f9e1a0833d17cd450e32a932a97e32fbc8a18bf0a2ab146c8aa53938212042c3185391818a073a9c7c6510b594cae1618300a21f14842274c378a2a141261ac2b505662f7a5cfcc33187630d48878c369733073c0c84b97a65630f25cacb9f172a2e745cb8b990a52443a9c6c06706b20bfa6c9c1c101a2027c6c9538b8932141a5cdcb9d0a622e6a67bc63f19ed4e2604f825c884343146d5842121a142d623590b4a70f460c1174de5862e37929c2c34106c5322e24184811915450e3238531090a450c3465383818a15625bbc52316ed1df6354851b1baa1a72384c0fb0e110e4635a829f0721160632e86310b021df29c0c3c70891083e2c1820ea6ff0f04256537d81ca1b129bdc6b50fd61fd485087c1225a158419c9221836248828f4c6b523d137061188dc110094de62e68aa4a6ef07a40fb8036a6eb16042d653058b9a4c129b9c5d119392de65bc85d11a2d4dc69178476a6df1a9c9b74b7f8baa17345bf51298c8644a29b7c5eb0bf54db615685fea6cf1a9471a93670aa142d604690b4a6074c0c68c536b82a606529b4c5290a562a52995c52926554d9e3528e9f08da38d29b2c3190ee14d8e30193618452103a9afc195032e013c09b4d5d896e35729aec0c50aad4296852866aa5c7200c9714bad88d23532585cb0b0ba22eb29adc6730ca61382887c3ad08e6443c0ea52e38c8e14ac9715359867248729abc51507c94d561df90e8a6a708742d653518c8a32ea9a7c52107c94d368a790eb88d210aa865c5f10bf5083e10785ac99a7148c3504ccb8cbe16b2592cb250bae173c5964b25980e17445924bb5a1d619aa5b2cbb50bae173c5b24bb5999617445a94b0d961a2ed25aac195033203ac05646cd8d9a2d525b9c6350af6432a5aaccd30b9e17445aa4b5796ae2dca5b8cb711a114d2e159864305c94d26234855692b325640a285d111514d1e0a28834a68b18f4321863f18554d0e0a682fea683353499fc46908d62eea99ec46d0aa14cee05f81cf1ad14ce60628550a66f02240438198a66b073c0cb5333953a104c53c5331832a066407581cea65f09d4122532d819e1542671c3d317030e7c2154b619702173c2e88b6097032e042eb8ce299c308743394b5f96be338288fc65f042a15ec2d44cd396de175c669447f88fe183c88f532b8a56322a95ad2b50d1d2d5e2e885cf16ad) (ReplayFast.packedGroup 6 0x19ac3fa87c12442158200cc81f109a2364454801923ed479608d91048033196c31d86210cd61fb439e930b2636208c00c80250262051441a9105248a14448f284ad10a720e41e685d310a54c2e355832f26164c6e4218525108d4c2e3098029251d4b6615a8324a3ef2134454894aa253252c4264fcb8b3644a278cc65b056a237a3bdc59d0ef5255603382e11f3d236645488d912aa138a6efc0dd037247dc037495591522134358864f1295254e28a8f18929721a4295884291b322a4426814510ca1ac432784db12a614ac4af48bd917a141a469c3cd21d122f601480250d0e0cbc0b148a9917a22a432984cd12b522a633088bd11a6051431d84cd11d20acc46c88a926520b7a454c8bd028a133445448d9828a133430988d91153252c2eb88a9054f1ad4153860291b3051401483d30a3a25542ea8fcb1151234e26688c6917b194c45e8864917f046c25048bd8cb21974330863b1bbe234c33587eb0e8a236445e80cb06ba22fc15b834518e60b942c9859d20dd377e33088230c76213433587ed0e7a196496c832f1bbe211c434852926f5377e1978613005214546ef52d9a48a4412942c65900ce1244942526d8cc249b2942c54b099149b61869286a4d701a47fe84b72005496603480670c5a187c182523f80d20194155822ea42b0ad435e520981be03741b351c98a221a1a8d1c6a724d945e615b833b05c9451e03480670cbe332c3168308a21f15ec034938ea1a70a0485ac1e50495334622b8cd09c6b029c8874de586563792709c51d2701380e33a8e029b3b1adc6ce4dfb8d5a180a62cc6a518b1375628a938a9ba704140a64d898d4e37526c0c05f23450d260d083488d7f020435f4cf780be4b62643c19f175d3216202803f00dd1f7e66883ff21aa1f7c009800522f131e6025911692571aa4287892a98b3193c34e82871c692fc6024807a97370ad45f243bfa1d207ac1df4b9986621a1a5cbc05707b92e560e28b1297131aa433a8686970717c46e94b4184f249aa599c5f30d452c5613d8e1a96270d44068492b8a8215ba483d2590bf5150e2949110817b07e405e41698112021c90a40bd82d2148458986b3226e180c2fd82890bb2150c48383d30179241e495895b028a257c483863d067a4ad22a1c6b3242617ec9149285089102f60b48b130c6a44dc27286b30c060ab490985fb0f3603442a1846b246a43140c480bc962705a40fd852103d644dc27483d30bf243a4315862d0c3e12b4092844f006e019c06583590e4e4f0a227c087011a113a584c089011a142a4bfc149060925660448087017e2e624a4c29d0bde17fa366c3d321d105a60fa81688d2703a405645f98afa0f1487440bda28e02f46fa439d8a2a4f120b4c169082a0e72251c0d523910e761ce85f924520f142bd81fb02d207ac25186cd236234345f8803712fe1a4a366c5f90d9a17b494c85ef0bb248a41ce84ab094605a489a81fb1a4e15ec28f863516aa054c1ac80b52292044c3188b730c7619745af8b9716c219ac5898b088d9b05a42ff45f982d217e435991350bfa17645af8b6118e62c5459f45f982d207ac6938635073a147c0b4913526762564301867903f6426c2fc90e9095a18b430f81251b1117e60b4839d0a3e44d40fd84ab1682066c67b80c30d9905a62fc8b33044e086c0f582ad245246ac1ce83d9078a15ec14e82ab0512128c2558b95099616b4311863b0cbe0d5c5c181b102fa15a40a881171be62fc486985d9216a2e240b4919d241225240e04b8983622e244ad886703812e268ce837b18b22e2415a8b9a972b139c599821b0af6189a2fccb330452089c377839d0a3e18d42fc8686966707ac155829d166631e45ca839d07b20f1428f8d81190e00ac01286b3055a0aac864900b03620a245b08b5f22321fdc3b38369167f321459f4d818c6a37d433b930b247d31e6874821b044e4efa5cacb33053a0aac1ce83c507b236045ca933b18f204944ac81eb006d360614e82ab06b207ac06683c507b203249cf90d309ce19840a4830304420c2263cc3d9055a0aac28f86cc96670a741ce851f0c6a07ec0f58229044e1bbc5998df518f243a4315857d095a0494643d0d3172931e62c5839d078a08a411386ef0c6a2ccc6fa82ad03f607ac1558289095602b437784cb1706198c0d884a30ad218c46f98bf1056217645b08b5f18b344641bd87ed0fee1cf43b382c906d22e6a599c1eb03f60a74155839d0a3e4f0c59990e90c5615f4256812521a6316401b4b33855607ec156828916660e7262cd33b172b17dc6f94b33895602b40e78b828d9b02b40e7819a873b1b3420a839c962b0cf458a8b32873b0e740fd92290d9a2d0489a86030d021a0c9e3915b018633da5a0d33501591b361ce90e90c3e18b4155829d0436089c9ce839d21d2189431a8dfb263607ec914857d05120aac5ca8df50a360ab4056829d0d9a061c2728df32016150c2fb46cd8a362e0c0be86cc967b462c36846cd836213945a086cd16c22d7c88c87f70ece0da46428b3c972b4f0c5ca8d0d17e23164869855698b3145463c439d89d21acc1ce8602923f1694318439d89d20aac15691ab18b20e7414e851b21c237ec6538227271a247c643817d0a164d342834c87832202249e4491f87564f2a366c6cd123e1d841b48c8698b31acc28d86350d0e1894709923e873b))) (q (q (ReplayFast.packedGroup 6 0x4f3c9e288570b6a0c6c18a82191d02164c76a808b1d26074c134802b0296392c0448e61010e38ac0468ecd017e20dc1c5883326163adc0e7885118b639c476881b702de117c35f53cf939617344dd53cd805e006c4b783e3082646c44cf530b805e006c3cd930b081d4f264e889bb0e020324046802f003602244d693c9047e155428991b112de0f8c4bd93cb87663b0a9e4c0891cc2023476891f90a56267c4c584910a194f1e28491f9133d4f163b8911d0192031c01686550bee08649e1ced50b263a029dfc9c3018e00ac0168b1b043223d47408ea90636052c72582e10e5d4ed60458e93011a3b3476a85c7139640e44e053a18d064a4a9ced1d10c054e6e019849702c636ca960c0ed01552846077918293af2844518811b13ad185e30b8613258119fe33f8602a71f05ac9c753978a0215420a1c0f90285478e32191e3257d42de22b90b709f14e3e06d84f9086e369a9c6c1ab175d32160708c84a71710dc67f454f8a9e359a43fc5cf10fd4e062f985fc943b28744f1811b150d4dee550939715654d6699f9298a3d340147d082e1208935d618b91e889fb18dc19a8d74874b0e9427e92aa9a53007c694535782ae47b29a6caab265317345574b1588da2c5298dc49127694c2e1f184d707bd422606f9088837b15740de51c98c6e19dc8e4529f8a5234fa87cc68504b91a4e0238692a0ff4edc1cf80b49f6b438c24090f886470d1415b83229e2741fc7da8f12a11f041c0858506a103147c256507f82e63c4a651d03d0b2a3fe2620c65d041e4dd401b4bf7994631041a28bf69d37119474d501781aa01ba80ac1a101ca1bc2806c28104953d5e7a7901520fe16748474f4f9e9e40342c890169e9f16542c990809e973d2c77a4f439e863ba27a5cf5702de3d2a7a1cf4302de3d3a789cf1302da3c127dac1711f694a7601783dea4ff04040a052418202057291dc32f032d48ce0f28244a44311a42809274a3f33b442768ecca3ef13ac2349274a3e716543615157803a455a192c2b706493c0e04180811e05455e01983dea25303c430150ab806a00cc1628b90a113098414a476f8ede1b92823c10d0299404602481369f9703bc0e74801801e00544004f958a563c6652c81b513c535ee5338ab3036a27c2698c5d10bcd34961cf90ea99a7143c2a08506967b04140a7498d850a0f9a4aac45508f1254e02c820292971acc2fd49258caa0c3c88e4919825a42c23eac7d50d21243633b935691ef11a4214430b8616448a479c059178923be2a593a091db148c9ac836491d74a7c88c48df8c92266245ec59d0b26415243bc18b1af5214e1cc845d00c602140d286f1249e05948e791d5083248ec0ab809a906b039c23c47e580ba455a3bdc0e7052211e43c887388d63057459e806e89f311741cc83ec86db0ddc1b68686859706b469240cd8a221f9200cc843059603343bd86a500321ac429186a1109a149416d8145005220d442384db09f2214c197895290a720f440f924521551dee165881f10ca49fc84f46978e7a4afa2e4c33919a5158606f806e8abf148c2b0439b8d4e1a82165c84d104620a41658525108e207c58d84e30a22051441a886509c619041cd83c710a50e6e332839b09c6046470342cb8d62219440f909f0fda47e441440cd8abe210c00c82cb0d2e213433280cd0aae21a429585c906f60c742ec8df08d2f2134434852b06f6176494e45c9a13e1fac850864100d2019c295823106f60ce42ec830905624224034806720223e542cb84b50d790b2e426909f0fd6428406685570b920b2c43445c9909a03342ab8869213e1fac850806900ce14ac118837b20a6400c19c85d90ef60bfc2d588f2859701a429582cb0461157e426886506d3252c35842cb92aa400a139c4af09c5006600c82730d622192139c01910ca194c32791288033006441782cb109a09cc42385250a521a5a139c84d04e61a0428a863b0cd61fdc3b38813036a2d741b442738c76207c33587ed0e9e0b2c29186210a0e054c2af85c91086196413988688b930064165881f0c42148c28381530abe0b6c33280cb063a0d54414833b1179157e426863b0cd61fb43a785c90a56157c41145c9904619842e492d91219172633088770b91236619d8924917b019c7cb84b7207922a619e88de890f03e424384bc90ef0cf448642cb859600644179139067a20a2165c2cb0d2f21a432c88428b93198432d898c85970b2c2afc65b10d10b2e434863b0cca006433587eb0e8a0c7432b881f105e216441182cb0d2a1a64414833b22f2411c2ce903c859701a40338f9f20a6400c25a88591f96208a00cc2cb10d223642af801906f6176403488d90cca0b2c45485ab0cc5157e00c88d900d2019c919833922710b9e33284e285970b2c34a8df085972364426881f11521aac00c86130c420b9c165851511790b2e1738621004a058c28385110c76196c1658f1910ee47cc47542cb8566491416542e78c76196c33587ed0f4e0b9c19792ef11da23bc46f887702ae4902173c63b0cae196c33587f50f821fac3f6835f23ee0ce434b855f0ac2039442382e70f4e1d3c31d88ed11be121484b82b51a621f8c2e488f685cf05143a2873d05660b9417392211aa22462910d221033e1e9c39e80750d9e1b5437a871d037244140b69241175d48860328ed10b3a3b828fbc6ab0c76) (ReplayFast.packedGroup 6 0x3a1473580db02de35c20adc08b1cf2022472b8e7d064209ac0d28101011a3a0c22e80871c4a1a2403180bf00fa14341fa84f90ee61ddc8de918b0eb247040ad834b01ae05ac1af81c71cd514360458e790112395c73e8321005e006c48485b507f226ec4c38e7f099e0f82189c0891cae06940468e8307321174017801b096e13b429d87b30f6246f46bb83ed08320fd41fc843307be39fa11fd1b3018e00b410c80c9011617dc11f83130972165447a89c5068a246a25cce790b8e3a2a189ce8f0b8e3b0211fc0c7005a08640468eb91c9a3a0c7a782e111e904f606383130d7e04f432f835c827b08fc4c086f9027a1afc19c83130716031c286862b09920d7458d858f011a021c03e808b011227444cf89cb131612e425b8ed71c5e399c74c845d0732171c20981a51dc225bc2d1879b1d0e26b413486e7130514362d686bf0626031c632423f8d7e0c4c063808d011208fc658850c847f0c4c35f8ccb0f0a46c433b80c9011a022411f8513018e022c1ae8359241a3ecc4dd897b12de272c49188b7076608dc7484ccb818e0234044850f0a1632c6310862b0b5a319610a835c8f0b46c4064808d005e006c04483e107c636cc28984910a124c2c2ab46f98626163c1c580c9011a021c017801b0df21e1470f8e4d130213ac8d88c650aae32c4724930b07c132c61cc845d07f210e46da83ee98cb46c4275808d1c9a0e6422e80871c3e00bc00d8089095e12441f98db30ee60f8c6bb92e11c912606189838b019200bc00d85550ab2260426584d107c20e044ae47858d7e0c4c2628784932b05bc0dd4785819202340158089029e155c2ac82f90a1e4ec466546f98d7e0c4c046808b01121be472c8e951c863a642768c648df31be435f802b0f0a052c04682ef1d551e1618986bf18ca0e2c0158785082626540a7865f05de44744e54995932a3196063835d011a022432f82ef05f2332c315850d223a267a3c2c38b0732117435f83130b1e00ac3c28c6508321e0c8de91fb07e60fbc25783f9029e0b6c17c8cb11cfd31961cc845d0b1e00ac0448995029e3194395925307de0fe472f84ed1d9126561cc845d0b1e031c04484af07e61de48b18c6506b91e161c5839908ba1afc2c7802b01121e144ca83f51a0e0fba4cac4eb0d7e0c4c2c7838b005e00ac00d808907be2654683c77922c631940a54995873211742c7802b07e612bc0a782ef0f3626547574c6585b60be46588e5709da3a1a3c2c39908ba00ac20c8783237a0fcc257814c8df3163c1c5808d010e00bc00d80891c7e387c7288e4d09da118c0d483990df210643c18785237a1c1c1f7926f07ea0fe47198e49129b12ac1f046f9811a39340438e1f086e393a35fc3130b1e0e2c046808700fa022c04488670d7e46cc715894d1b521be470f8e431ca2393413584630732393c373c06301b61b9a4a6c6bf236638ac064802f276e0234043801b011602244c091b118ca341c7138e95129a08fc2ab851309aa0f8c6e18e96929b022c0468e95010e389c017801b09ba0f844a68e909a0f26048d8858f011a021c017801b011209ac1908e211cc6341c26e83e11cbe253622583811299341e044808d1cc60e6422e898100c6032405f807d047e155c28a84af03920fcc7328e5524a64052632c9812362032401793b7011a006c0448d07047e155c28984d507c63192683d1b1005e006c26e83e118cb0e0448449818192155426985588df31afc95691b31c56163c043802b0116022437c8e2f1cce3a64190826b13021dcc8c5915102d605c48668e3a9303023476b839908ba022473380871c5e018c05f802f00360fbc1fa83f91d920f7c1f0843309b212ac71d91370082073c3fe8e748df306ac2c7808d005e006c0458463096e1be474a826b18ca0fcc1f8839507ea3b141f091b109b2133c4c04c65811a021c716846300c601f48de91c101b2089c75046f98b1e021c04486f90ee6462c6328e4b1c420c840808d0698cb1be43bb87b521aa12dc23181ab0116022472c810109da499c63283450a75392e2c786f9237a118c0d5806300fa022413581412382036c7324e2b8b1e02340448eb91cba38ac72381411d7938ae0468eb9010e38a4017801b1c56137426c83e107023ad4225894d88722532715c08d1d72021c71480c9005e4edc00d8089047e15542ab8513236213541f18ebb1b870e0421b894c8283069408084b70df21ddc86a81408d7f194418a86be9b2f0d04752431386261d2a616c32d1b851afe10a85ad0c5a0c02189c3130ee2272c046808b1d1a3aac2f585c71d650c4e9e786bf062630b2632c08b011239647218e990df2319468346bf8d7e1cbe2f585aa8d7f031c17683548717023404580891d9a3a4c730838b0d7e26ec7548e2b1c96272c2e3872f1daa1a6c8fc899f2362144c6cb897a9c573a042f58e2a9d033a049df8b09133e0224730808b1d264f2449191bb278b0c8475b53bf818e18843158e2b0b5a392c34d82ed06b946ee063892306b2055c8dd889a9d030224730808d278d392e0448e6101163a4c75b8321124538ae0458e93011a3b3476a85c71395365e4b793cd27951cbe0468ecd13764f243cd930b12de4f344ae83af1d851afe328911d1b2e0c6418a821d0b1e0224730808b1d26031c00d802d1d02074c8e68723239e080c12687e10e5d0e2e063802d277e)) (q (ReplayFast.packedGroup 6 0x1ef411c875d012244dc1c688370f621be4416881d061a448a40ec3312406207237cc75d2362199406383551eaa1be4422883b125121163ae80c706aa3d548d8866511ce20ee7a291bf09c520de3de82390eba3c443d84833a13a43f483b47b183e221c21c6d13710fa3c4448281f1071a08dc4a0438d9bca229a11cc239071a07c43d9438d8472113c3de802b003604c4467887511962354209838c84730234043879b089a1474419884b011a021c22583c907ea006c015844d0a3a04cc34085fb07561e6c21987bd0122199404487b11e220e342718239095e117442947b18bb2024444588830f6207542f58793113e428494f483381221994274444f858e1ef4048808d0056006c41991b1089e05ac098838d1076204470988570b7220da41dc84b1076104c431438d811a021c044838d108a3eec0b98f0a889f20cc3de80870112113c408885d032221fc44b485d9066113c40882c70f7a00ac00d8131047e1eca227c833058e1ef4043808910ba064428f823f0956113c3d9485d9122173444b485389f20e643b98d770b8a106a419c091058e1ef40438089003600ac09b81911e7e20cc04482c7010e006c015813703223cfc42992a912f1214e163801b005604dc043808903223cfc42285c51e212116046808701120e347a64833a552220a408c51d07a6113a3dec0bf0f7a073c0e48fb3011a021c90387b28caf006c01686568f7b1e6c20a82a50f6725ac45547b18122224c2d988908f3b44dc0e34785a26e073a3aed1b10046021c017802b003600b409981370a2a441a32bc2a504050d2e04680870792112a0a0c2a50bf904f61558414812304f40488b1b0eb902463c2813d018e00b410c913706aa0244491890512360c643b889290df2328a048c13d226e1e140488945028224f2048c785027a0d7c04888670283031c1aa802d04320324046808b01120c643b888e703e2195c35686730ca60c4c2ac85f71eae050480484ed069622ba048c0c7027a0d7c1aa8785012223d419d879d03e222c411b89c08f0b04f43c2831925591e76043808b1e3a00ec06a808d011640946d290228f0b04f43aec1f103f21d7209ec091027a219a3aec991116d1d6601d85bf202e1d7436c46f9867a0d0447146579f8e16547df413da26e031c043802b0036022432b86f91ad206443418119026e4b941aa91b1027a133c419886d105a20844258825108a358c29890190e7504f609e921c8df344dc017801b017e073c26c84dd0f360f7441b86e7880233c232bd137017e071c00d802b02621b9c79f80870112136c40b8657106d1b9e00d802b0262021c044881704721004410883709aa136c26e814d108a21044288f3d096e44943ce87950e861ef4373920d222a20ca373d1051049195e2008238827b03248d884d9099e1542048c091163604f21a5c913046e26720a0c6570b2616447f9413d827a0d2c0fa81410192031c4e589c3116e1b9c49182370df217dc3a8c6a70c051be64918945018e022c2fe86a713a20d642ed833d20511b9e1a591348caf40b42ca8ff48697024458d82a5238908fe19a8d6882830244978813c812304f4048823f04520aac1a5821b02810d2e3a582270de623ec4a28d9713a108fe048823f044e195a11fc6bf027a024411480c9018e17dc1a5823f2769195e0488229018e00b410c8771138639ec2ca8ea884773c5c79442399e123d2a048c6bf0121050606392810cae0d72048c13d011a021c03e808b011244dc0a086f9102223ec4e589452366248c373833b1cba3a3c7148eb91d3a391c11c82370476036422e8399034a0404429843122fe104c383809102b91be637c86a50c051be609e80c9018e1bcc2fb86ad0bf90d2e06380c90bee00b410c834b27851bce356838a847f08fc1a589c08dcf022c0448e93278a39821a5c59506950e2e2bd865119c216b20a0c38b028208ac3b841418dce1bcc37c833d0ea209343ac81f911423ea4324833d011a08ac10f92a7133240f481f8ca302811d6604588f9046e08ac80d475183ea207237cc9010df207d445d46f9939e08dc83b875121ee4afc0fc88dc8de71ab437388e3018e00b411587710ce624a432883410432328c48d46e7a26e25040fa91ca8717272c0fa920e827b04f41c593ce8d7f031c89b83548a1b188c699438b8d5a0324063838b06324d9433986510bee08a42ff438b8d5a03241c58771097319cc32889068717006c05f807b005608b418d838b0972136c80844b9810e02240c884151f950e2e18d8225003602fc03d83f5038e0e2c26d8f3e8717006c0158131102e021c0448f111e863d2c2ca91cd0b7a1d743954313811a022431086f302b7143c285413d827a056c9e786a525c904f60ad813d06262c6c4e1431382b604f41c5859106262c6c25c8fb30baa22da25cc9d1124603240638359128a0cf42fb8ec086272c6c4dd415b827a0e2c0ad83130697031c01682190116022473c8e5706ba39f489b8321120a238c1a0892882b7031c0168219011a022c0ad834b1d0612e4745859113810d2e2ca885c82b7056c189c595136616542e689c082b72174063802d0432056c8d98e4082b7031c0168219011a3a0c22e80871c4a022472b808b1cf21a2403180c900fa04040d283131d0e1a6c73e826b0642056c257834b0aa213ac0af87070862036c742434b8ad2) (q (ReplayFast.packedGroup 6 0x3ba40af82811dd6074c16589990411057e17c80151dfe0a147748061021a3b941438ef105023bac190827b1dda2d2c20f80cf01020b2c07b80330e4647ec8c58731238100560af872305f2005477682771dd209d477581d311f5057e0868ee505f2005477682791de209d4775832104ee3ba40e9841f019e0b2c07b8033239e462c120815f0b8e1b0200acef5002a3ba42308e1d00ba043477282f905063bc413e8eeb1696107c0618081059603dc232912b1ae21cdc0b5829506be0d840e38ee6852b2d2c14a4461802a087c77440159696118477d8467083e01840868ee501020b2c8e091bd2256458c77a859d03ae1cb400a82db07e612bc0a844618fb22d2c20f810d1dca02041658ef50b3a1f8220fc2f90186043477282cb004a00ac05981a9034e3bec7788d370e6a0a0c77f8e1d1dd23bd44ef8e9a85f33bd42308ef70a763bfc0158025083e034406982f91dd204347728111059600cc2ce84650e663b9c0ce89010be9118629d8eff0056009420f80d101a60be4774810d1dca0b2c01884611dea16743998ee7033a25ac17e473381a61cd48b986bb93023a6c70e453b8a7600ac012841f01a2034c35d8ef105f23ba41658033275e163c77a8efd0e663bdc215843306ba3be416d845707fa11e462e820a8e6700ac012841f01a2034c35d8ef105f23ba40868ee5059611743998efb12020674773873522e626043618e1c920302043f0c72d05b6347a399c08103524654396453b8056009420f80d101a61aec77882f91dd201840868ee501020444165803300621a6c77d81a90bea3bdc22f919922561ccc8b1824b1dd6107416d835506be0a7c480441f9dea3be417c8ee90ada14ec775845300c20434772808105961f8477f846d08d63bec77b81a909da0e6437881650b8a107a3f0c1d308a6043477282cb003a075c2ce872b12d6494c0d487e11df60e642348ef68fc3114c06283ef0fb60fd403d8e1c8e63057c22e86c189d64aac77b46bb8ada043477280810596069c17c8ee900c216f489587310062092c77581d30fc2174435d45f5a55610ac28985068b7b3be422b8ef485f325ec77a8111021e00c410c810d1dca0b2c17c856d97aa3be217ec24b1dd50be62de8e1d1a8a351c3da8eff08ca163c0408efd0802244c36042cb8ada0b2c77f82671675051e17e8146859715b412f80f70062247c236846b1df23bd477d8ef70bea086416d899d05f23b8c25b82cb05fb435c27c42f9806215b412f85f50432351c6a2811105fa0be477890d317e917d648f85f50b1e11ac77b846d1df63bd42b6825f01ee00c41258eeb04d63bc41ae927b05b634bc771491f84be0094015803101a2092c7758261055a3bb23dac5a3123d15b677482691dd6097c29dc03104950bbe12f84590a4615b41778ee502a212bc77a83ff17ee3bdc27684f90eee1ed429d868906b92fde900803305de05442b68bf71dda361c77f827104423ba25fbc2671b0e3bfa4e8c1a313a12fd61358eea97e733dc1f64be788123bf25f1c7910fad2f7e3c8847697ab038439c4bd387ee35025a5c0df0e710a56133829496773bb4598c2211ddd1f3607087e48b7b0894777420d8f9a16f2008c1ab00be0b8459891c123e247ec008820c9663002c006916e928b0a0c4a28ee896433b8c17c8ef0945745a40374a2986de316a4bcc2831a8e3514018811312f218c481b865d043125e601882830b4625e410c49df88023bf24e8c4592515273e0d082650f852716041826b238127065c890ee93773bbc1788ee293671314823499d87fa3bf24ccc5951df9264600e90d8930f0384037498381ce11f24c0c3ff07ee38743948ef292f70bc477743a588d20e924bcc2ed1ddd25ae04192e692ab3f2477549458e722506073827107fe3a6a49ec4571df11f6622d8ef88e73387439ac22b1ddd16ee34d91a487270e4c77881a703563b94771850122b90e4e6a38d450d360db41ac429184ce039c1c982910b22115c2dd87d91a6116ee13380e707260a442c883fd0f9617542dd43938b220ff413380e708ae1cd43998739237a1dfc3c890c707e217a441a847d07260e6429584331dee43ac77d49299dda099c07383ff1d36246e774821d1ddd244e0a5810d02a23b940d48909898a3bea480c2951dd923ee0eb8ef491f3448c02a813291eb174c4fe48e79e263d1a46ac8cb11aa175446e48e397ee31d419d8c2a91bb309c64f833b18e123562ea88cf919e2fd41a28c3e919f0d0419e8be08f632fdc1a087b09197232c5908b31068a2d2a465cbd3165e0cec59d48bb90c64da4533486390c628f2458cbe7187522be5f98345187922ae06e81b8914f217454948a1a73e0c0a44fc9ff13a6046c4f948978a421122449d1811ee910e64498f7d08723be2449c43d086a3bda448c05907c5222e06a91b49107013c09c487f886a255243ad22f08f121c68898cf710cf004c1f64863945628b242ed0791451215e7c88fe31fa5214e19e834117bd21164f485d313bd20ee1a08bd4906f317c60b833b191d20863239350903b44348f747bd809a01ea3d8c33d17c51be61ff83f71d95113e00f803507c10e3676d8401210508fe2449316812304b40484239842a08ba048c3330a3e4cda011c23903e2024400d87bd010e00b4011802f0472441c29087b284731ef4048844f047e2282048c44f1042) (ReplayFast.packedGroup 6 0xb6c1b7800d01062552006c13f1dc604540798ee7033e3be406987351c3a01743e186cf17ce01d2005c13f1dc6045406987351c3a3bc40d580151676045406987351c3a04fc7718ef103560054005813f1dc63bc40d587351c3a017408a80d3001a1f0c36781471de6057c01c81d9022a030c06087351c3a004410c858f178a3bdc77a81591df9057e09f8ee31de206ac39a8e1d00ba0454069800d2335051e39a8e1d007e051a006cef1027e3b8c001800d028e1b3c8c6815f1235051e08a80d30e6a01b470e400b9de204540608011028e3ba40e98083010a3bac77b81e1001623cc77942078ad20d22005c1d30016000c16d813f1dc606ac08a80d30e6a387477c8405235a01ba0e9c13f1dc606ac08a80d30e6a387402e87c30d9e3be40e98c851de5074e08a80c1017e00446a38d451dde0ba417981d91381051e09f8ee31de206ac08a80d30e6a4b4470e413f827e090408a813f01e63b9c77c8147095e1cd470e84c51dea3bec22b81a303a609bc77782ef1de104fe77a82070d9e3bb41128ee904c6051c2578999098a04fc77d42078022052c77682251dd2051c25782db1212098c39a8e1d022a118c0e981a31dce45cc4c08243040e00246b9872a83a7045406981d2844b00444bd814a827f118c8c2811501a61cd470e805d07e20fcc1ff800f22e604fc3e14115822a3bd20a3c0110299045677c8225022a3ba413187351c3a2d2c1ff845713321b0a08ac22505121cd470e82951df201a411287351c3a3bf4011840901a209dc77a82911dfe0764236846b04323bec77b82db022a26ec25b814709f2001492986d9048509de77e8ef50b1e114c39a8e1d081208945a582911dfe11b42358efb1dee356c3bc91bd0e6e1e344c187d70ab63b9c0e7835f21120a5c775824d0df908961128eec84870ffc4c3423d84ce47020ebc45707ee318209fc1a31dcd04560d681af164100569688ee8802300cc77a813f1dca0044229846308ba107477d40119df215b412181151dd23bd400a8ee305960044773819f03a726640e940118ada3bd439a89811c3a004492986d900e9004677a898104ee3bfc0eb8efb0e6a387400a8ee30596017c12180110ada08f494b846d027e3b9401984f907da3bdc1ca850108523bcc220839284ef3be477a81151dd216742b68243002a3b8c16581d3033e3b9c39a86ba8023090c08a8ee91dea005477182cb0ada09dc77f859d00223bc413c8eed128a3be213bc243022a3ba400a8ee3059603dc14382811de23bac0d582e10859090e2b68ef5002a3b8c25781151dd2075c77d813f1dca00940158243033e06ac7738ef10e6a15a41b88e1d1dfe09dc77c89411dda386c1ba939084ef15a406180cf234a15441a881610399090e20f81151dd209dc16d84611de23bd44cc81151dd20054771805f059600c44b58eeb04863f24924824d06be0a3c77642779dea045413b8ee888c33bd400a8ee3022a3ba4170827784ee08f44cc82cb022a1cb4774441f83ae3bec09f8ee50066021477b82fd88d20bf213bc1d71df604fc7728033019e09dc042841d9dee0bf628092aa84ef045477480151dc6017c16591c123f609dc77f8281083a3baa13bcef50596167410541158e6a387408a8277052b0a1477f8ef512523be208ac1d71df604fc77281150226005477182cb01ee009401580311a8e35142b68295083e3bfc3da823d08da086406882db23e2067c0d58ee71de21a6c4bc8557038a0d6214ac7391dea005477184af1df2075c77d856d059603dc01882fd052a067c0d58ee71de20dc477f841f9dea3be477e829116750dc623685ba869311a49cb42fd9dea0ffc0eb8efb027e3b94019808500063bdc03784690a0210a436c855108661e4417cc55b08ed0a5602f8d810de249a416d9253001208642c787da83af246c2b681d6847b00c404182fc83af005477181ad1dea12dc165803103a6167477f81d70106403477541d7802a3b8c16581ad1dea12dc07b911283a736ec40083f2827f074c0eb8eff027e3ba400a8ee3034a020477a82cb01ee15b477c84571dde46846c08efb05b60b845148ef083a73bb45a580151dc60694165808100be0a5437887b9027e3ba411e8eef05c23bc416d81d303ae3bfc6958efb06ba3bd400a8ee3096e0694344853906aa0dc4773855d1df10a5600a8ee3027e3ba411e82e11de20b6c77681d303ae3bfc77a84631a563bea11ecef5127a3bb411e8ef11696075c77f80151dc606940408ef5059603dc8f884af096e3bec236869b0aae159c301423d83a62d2c01885bd047a0bf20e9cb4b03ae3bfc09f8ee9002a3b8c0d28ef5059603dc01980cf050e0a047788eeb05c20c840e987310479075e2b68ef508ca04fc77480151dc60694040805f059644ac8b1873503ae3874003919a844b089c777413f8ada16f400a8ee3034a020477a82cb027e3bfc77782251dfa38742c89282827f020400a8ee3034a0b2c02f82950b7a10c486a80f700620a1410c82db027d0a6e34d9382852b0a5477e423d9dea00547718081034a03dc16591f1096e3bec02f912b047a493c8c58d43064224540b5834906be0a6c77342959dea24f42b6858f002a3b8c0d280811dea0b2c77782252506387213ec6d500e9081e2b08007040d09065988ee883a71c148fd81d302bf0b8410340159dea0be400a8eff050a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202c2ad806900ce019402d8339035634ac17f8e7b24d6208c2b4833f1f9e400406e84571a453486034806722721bac19c8d209a5701a4033833905c2348617f88229a370da4954886491fb133426b801891b3236447e4b898c722e22686c06900ce24047004d0780521a1a0b2c6b302c91b2633586c9224933ee09683332102257e31782d892af135426e801886d34aec3b8895709ba13541b4884c92af032c3b8835b105e1dc4034814511d2257c1a086ad19f619cc3288ca312ad33ee034806723d11e863d091a68df31be49658edc969f330c2e88b4e92c709fc30d46f992c61be47694cf987a6147495044a58c6e4e4c252891a8dd310dc3744cf79ada1ffa5f9c08901a122fe049800290e322fc08d91dc801f21c40078bf28bd301fc0428f0a88b7116c13385e89677190459d4cf1810601fc0428f2099df426c2564ce18cee18c424bc499092e00da66cc45b08f9332e665819d034a3e32665cfb11f0933260378999007a000a658c46b085532ae0458e52948b02045224ca5995633241d88cd8993318dc6a44c93a13a428c8cb4c8fa1ae244a63fc08304c2470263cc08300fe3c7a63ac6b30a323196301844d01da3172630c30d2161123e246848f26ed317e234914b00664ac262ec44d070611225bfcb7f16f131568eb91ee989320ec62446a18d421f0461ec523222930ee00d929c97eb0cf45fa4bf794fe173c55e452794d2173c538432586760adc84e917b1f6e1fb43fb81a301f2321c3a78767235241dc19283630e36020c130816d1a42038c6c1852703752d065a0835897eb0d9491591b69143031c9cf88a09523079c0f98036914319848c888a0944f2a444f7811b144d2fbe19d832497af1a0c2a5865917ae0efa5f3c1b527592f1e5378ba18b9a29c2547ca8b0b9a2a3a568cbc715a206d45d04bd789221a142a58c471b1a380229ec53d0add09be64f85cd194909ae137826b1fe12f564008aae91bb05b49d6413ba46213146c6813a919f233c46e4bd3867a4b6230dc6230c3618a431790b4973f043c0a74b9982c6142a5a8c11302cd2d2e1a291109677190c31e8c16966333e42e68cfa922b067448a45a18c8a1682590c64725f51be61fe86f8847f18dc11f4a8d884a4e6a455c19f115520d622d883492ab00c44aa4a2981224cea4efc62b277126ee22e92cc9363115c5e9499d8a3a4dfa4ccc03b202d265632e9374927b199449e49838a2237622a7c6590a9d260603f8f0292f7019463c41db83b62e7a346cd3f0d1925e628d8d8892d70b0c9d44955803a34324a6c67d18a9251631c8c98928319dc86d493d8c7a26c2494c6a72195247e0758dac85ab03ac16a491b80aa445a48ac0d71329244e0d2927e9213014c1cf844307bd24063108d1a91f717b496448bba58e4142431c5190e970f24224439387261d2a400d24314c51f862778411112d15fe1e985f921d218ac2bf90811bba492a3efc52b26323e2488a454d8a9a359a3edc651043a4a023ecc6751cd11ee619a83e48f6b191c19e923725661a42278c48323de13c408c936a852318dc14847798d6614642b7476f87a648a239cc5730b6a167a39ad0211e5e093c81a47338b9a4c722d0c5770bb61682398cd7d0a11160e2c1824a8e5b12ac29c472b80ae2532391c0f3039d1c2e33b928e8e0b015c25590e1026d1bf62e68b508de30adc3f146c388ae11e22ddc043076a1dbc04b459da3fe4462118c33d04610e469e08190865f11b4143869b0b3a16ec360832f0d8602248f383908d871674360832f033616748e38d9a8d830a1c67746bb8d3611b49d745c788ae1f7a2dec19f037516ee91d83588b3b145428d8d048adb18b416182c126a9158610c858521ea007c09841418d5a050229dc8030e9e1e9c899423d88d208f229cc05723b20f8223dc0db0076369c6ad4461803e00c409944418186071a216d12900f5107e4f58a8d0236288a20ec0531a750f5622885132556112a1dfcc930d410e4e141835486f30cec1a28c7e86e30fec1b7cd5509f1073605f81cc8217042c8cf4351820e059a185c04f01550bce187912285df1a048a042e98932125c85742cb97b62fba14ec46b24f10a5e1d3842e852b1acc85442918d663862147c6a7053a4e02140c3bf03f6376a13cd2bf2212465a13bc3d506f109a619a8194848708542d54241a08a407c1908fc4847b0e7c9554225846e407a10cc033004204c2104c08d08d203420f0c26912d5074e33b851302cb18e45cc415f846e0c8a0acd11906821fdc63987670bb2051e96d8362827f440405e4115878e139a05bc62d0c3e0c02036c459035e1f0a01cc0e30479005643188bb06820d1451f400988b2036c21b84ed02ba1c2c38381650dc21064004809680231a049dd400d81ca3582005c32b0615001e0298bc48007246c777800304c6089c77640038b7a246c08a80d3001a3bb4005835f08f6045406987351c3a01b400a8003000d002e0068eed001604fc771811501861cd470e8011000e06b40cf8efb1dce45cc77a894119de3bfa00ac115027e3b8c0cf8ee722e6034c39a8e1d00ea260477a4007801a3bb409f8ee3022a034c39a8e1d00ba1f0c8e0919b18861b3c8fd800700ea08241f48ef4802304fc771811501a61cd470e8083016e3bac5eb916c801b002c09f8ee3022a034c39a8e1d01e63b9c0cf916d1dde) (ReplayFast.packedGroup 6 0x3654998433f867e27720eac1d5175112961329012803300642524839803233ba417c019195520a600c8bf29047006467044978032125a40fc0191235123e00c848e903300645484813803222822bfc0190afd203e00c8cec8adb00642b642e980320ba2104c0190411042e00c810a90170064928458180321602003c019000d1f8600c89c08fbb006447947bf8032304a3cfc01917f51df600c8dda8e1f006462046fd80322c4a375c01917291b2600c8b828d3f006458a428180320a021cec0190739196600c8bc48b370064662453580321df215fc019057d14ce00c939e8a5f00646c944f18032386a25ec0191b71070600c81c0893f00644bc43b5803234da14fc019053d0da600c90c881a300640684037803200da1b3c01921350cfe08d8a16864b0ecc53442f385ea052a09dc659027509fe125900d04fe1a7a169cb4f04a3175437e41d5901e4aa20dbc98505e506ce33a92d2828b051465485cd195906be92d825c828b174c2e78cc280d31504873405b80324dda013c01902524e9200cc019004e0c6c02d4065872a0ed2013c0190556009c00c806900ca0c5c1174027903e009c00c81af0622208a013d2ef028a009c4db4145828a019420783c903ea25b42eb88b4804f05140d9858700320194013840f054e254a0d9c019062e48fa0a2c1af12b600640a2831111d20c5c97788c6835f01a4032822e8197435466840c18902184202dd23f003100a60969080804b144470340199052009440f81af1086006441e848100b600a442c863f0cd61fb415a87e30aee217a012c1af1086006441e84810366009402d882f0052216431f866b0fee1d9c3f587450fda1d3c0a280cb00ca0b1c186882310520d548bc833b0de22fbc1b2859b023e3ada00cc1b30232009402d882f0052216431f866b0fda1d3c00c93470182135c47e851f039e0ccc1868195036e208a0d9c02500b620bc01488590c7e19ac3f6874f00324d1c0d98333061a208c0ea883d09ae147c09681b7266107560d7884300b600a442c863f0d9106ce02d934711fa207c954883c835f06bc012882f00b600a442c863f105219ac3fb87670fda1d3c332831d10460cec83b836304a207c440c41af80b600a442c863f0cd61fb439e926d2521019e0808066823b115c1f6406789d6057202dc865268e04740124019a68e006426a8865268e0064268884d102620bc0da8029028a016c42c863f233a19ac3f687f50fee1c3c3e0876702ea44542b1836508b2039c13281af235e175c36240199026019c9a38025105e006442684dd10ca210c41e909f0fda1fdc3a787950ece4494922830d104607540b681b283ab20bc9518364803300942ad80190632138a033c02910b24d1c26d8865268e019403384a7081d019e9a388fd004a0b4c03386371a0d019e9a384d7109a23f4012830d105e03040e381f903e207540da806711e2175445141d5911a21ba033c63f0cd61fdc3b3882f00d2019c90d917b0672215c2d986a7137900a60a281d50052256c8878da0805300940ea8029023a271a014c0250052047618c89568053075401285cd00d2143401489b7023a2dcc138c1f90639088e291837a83ab4a6c03485ab0bb220bc0ea8339228e088c64988a88447236441741d580d216ac2ec8c7310d10476315862100d216b2012d347004a20f426b8025107a4d1c26680c1039e2134012883d06d2219441788430032427c16387ed03aa1d3c411811d0a3e04b41998195036f054c0d9cbef105104761b48865109a210c84f87f50f8219044178813036a06dc88a402586d2219408e9347105e01a403381b3103e0c94111884d00d2019c032802509a2210c84f8dd10fda1fdc3a787950ece09c4409882902c60d8c892816d1cb62fbc7de87dd1f0d09c642684d11086427c3fb87670fd642843f687a70f2a3744405806900ce016c0b5851b06660d9c5c48869225a31cc19f85350a66482469182711a550d9e28d8523227221a42a084f1108d0c960d9884d268e20bc0d883251ba21344421432580d2019c111c33905fe4a8c41141d580ce01a417f833924b22404014881f128a4a1c421865b1b8221a20d9c1b324b2019c03489010ab6047424d83690052207c4a284e2836f20bc034806700ca42e47c78fdb1f9e39b4975919c836706cc111855b105e0304034806700ca202c0e788231f1e3f6c7e78e6d0c86427417087bf0fee118c0d6876718860d9a0d9c223105e06d40db81b31086204c4118643213a1fb43f5879521421d1424f8829064a075224fc823268e0fd441780cb00ca127c8f7860f108e4a14434835b0dd6465c297834121ca3a941388d352079088e257855b09360da4271411da68e0da44178d1b023a0b1c426849b00d2019c4328019248a088c29181d50c7a190c31f88691046216417f92590d3616c20eacbb50cd61fb43f587950f4e42846908869250a211c24181d5075610ec3f08838844734349778822823b047408d83f500d2019c2ad84d110ca210c320909f09021fdc3b382230a460cfc3cf84bd1a5749ac7c944bd80de1b5438e880b00ce12f405d846303763e6469583648f3f037406f919c897b01bc36a91f50e3a36141b284bb834606ea19fc06700ca391425b8ea88447427c3fb87670fd61e7c320855b097612f419f836506c6067c07181bb0e3646a49778222867f)) (q (ReplayFast.packedGroup 6 0x32740f08c6e84a316e4128498595e609444c28ba895e716e458b898580164bbc008cb290ba23092005c00b00222bcc5758984860b087c115830495d70f343539362930b2bac0088665130a139a579c011130a2bac17349858d52196c011898495d700440118ac98d4e153c2f98a67a5ee0342511c80f1a4d17ce1a985f3234524f62a58d8e892f146c35b90f086e7125c282436b83d607ec01b422186d60dca008c0112612002c0fc800b0022088420a894b00460a043599213144613449b083c9075604f414484d705df24f401986b3120e11b4177923512aa06c48ce8a6714a6322c5b24a23855a23ec06849fd866637d2110c2210cca002c05e80110d66180c2fd813d055a27f428b846d262927f635992f1120d23c61be856e8a1b00741ec850c90270dec5384795866e0a42393c37b0b53337c2eb8b7c8a1b17e431a802321d218ac312861f0a19088600886b3252623c400580110d66484c2fd8665017a4bc422481fb03f2008c2fb846d20621df411090e889430bac6b5437b8b9e17444fe42ef85de2d82110c3ab04422d82177ca5309422c345b2848102362b242e88af28443446439387ec8023002c011822103d60a0400e8011079a0d9c1778303824a4202177c22100160044469861f079a07e40118281003a07ac1b3856d06f6288c256868106060bbc3018b41044e0c021bdc22100160044469861f079a008c2b683030f2a0c12181c21f081d004600581f50cca138c332800b04420dec01182810b5244dc1818033003a25543ca83ab2062128408c8555241603149c885fb015a0042250c4a10fda44645b047958456103a181c0230ada0a040a483030066007440945a9801607d433285a909c51c9e4e384a08b53002c110913700460a04019801d0ada05242d4830d0e4d16a6110800b00460a0424a81490cca0dec89b856d026a045c0a98b6122322c345b287ed25524abc3a7889f244e276c5a489d889431e542508b64893b44f424e42178cbe17bc10b85a894a744643f68e0916c929065208bb692f7322457392af17490dee1e4910103f607d470b857d08962234011857f226e15b4271837b1f7208ac393444b88960f54228846b25ad223605491d126690dee2718e170afa187c312862b0c6a05244bd8fb8844322341108a750b6e2b02110c665001607ac01184e90bf207ec1b38533006e199427386610292294c19c830306120884818852325fa0dea562c9eb036a2ab2548caeb19664abc5d54a53a272148c7004a418b9e2892511c10500aa04c250bd2c304b9271e44f85d1244d270601b877d137b0f0c87447278cc21c9c409c81306b126de2959114911b4bc4005c02300161acc446865b130b151c48d496ba1ea4e4a4a9cb630bae331a2e4c9e914fa024c50344df8b9a2af2224c6b312964bfc63a400b889222343538675001625ac27e8b590d4e0f1c9b1400b88922234353867500162f1c2dc85b71a2a137c27e85d116e9137e446866512a6137a224c88d0892002c2e48d0f0b6e2f1c688896b0d4e335428e83c7252625b699284508b93112444686a70b9225b24bcc5d92345256e2e78a7c8b932234224895b12f2172431f81b50d4e2d748ce45c98cb61a9c00585c892f32234224895b12f22f1c266896a92f3196c353800b0b6e254c2e4ccf3213e1fd43fb87c10ece17224add13708922234353895a92db2c0c9498bca92d7199427189531119256e64e929325d9255e5ba85d11a29254e35380230a9e246e4078602889322342d986a700164a4c22449018ba6173466f48c7a1ea44ba2e4d1150b92442a446c88d1576231c51081f111e7281c2e88ab6918f167452448a9a26e297a446c5b300162b042d9800b111a288c0f88448911b16cc2ce8a4a80f31acc03c48658a1e1a1a2d3c2ab1a4d11262ea8a08883b122426442438bda169a11cc6370cee122c318420f9c1a200a097c12f1119080e224841d089901e630180ed0841002e32f8023042a22a44ca807906220aac00582a70472012c107820280f34dbc03c82430c2f297c2dc8a528487090c03c85d911e622d2286c81f095901e6454865f042a185c566824311b2083c28686250bb217ac2f788651202148c1bd88c714ce008c068880f00f2103c26684c50fc2254c184815501460ce484c80f49203085401190310e1e01dc02c840e91fb2e2c2dc8b8e91e731cc19e8a490b722902478c66509c923a62e68af091531cbc45484150046085440788d98bda16aa397c2150e5d21961868864918f41f451248b5957616e453a48a9914622a454c85cd153922a688c87eb21424d3459085d90485228e55d88698b9a2b12399c73310d122862ea8a008ebf1d7c9db488d824e00da437c125107121a69b98b4690cb085432f82bb06020d64143824280170aec005805b020a0c122a1c96b276514ee6738bc9255e2c020abc3450a8614a40ab853a86570cac6ba483b8122123a31ec5cd180107861a282b70c7a324c84e922d0fda1fac3fb8d9103461d3c3a2876708ce0c8c172923701c607821bcc83b17d620ec1bc8c329077312419d883b1805217e15a823710bd15462a883be90bf104c242815721fe13d22c0c4890b01216699683548277152c09d48579f2e3a9482190411eca40f401e8d5c909b03140e346fd84c23fc235fc34f0d7e1bf2423c5d113f5210e078807a907b) (ReplayFast.packedGroup 6 0x40fc8218fc300123c9a0d7c15906060cd415281f50502030c04f81ae8503056415282a70c0617fc35385d90a1a0bbc1408bcf0b662f32286c159054a17fc01189490bda0342140c00b0502124624887430fee19ac321863f184512466a892bf17c10f562e68a3686070564152875102b207c489b81350016199418e8159054a17fc2ec930903960c0c005801518e50c0e3078d7b10ba3d4a177c61718e50b4e152825d03ce4ba2140c5b3120109be3d888e282b3056449486a700460a3c53342238792385c30191d10afa0f5200cc63f0031056600881590cba09bc111800b03f22f449778a3c84df008c28f88d3079a143431583030ef9088e32e863502b20b4c008800b0046088c359894b082a241c144846d08d6134492f8d9d10c602d46fa828126c20ccc1d582ee844719740fc91370cba0564111800b05a64d140088023050200cc4aa866b0fd62cfc29d90a10e8a2c345ee826f0b3a49da111c65d02b200440058e170afa187c290874b079219942719361262617fc95585d90446124232ec2d30cba16cc479465d9412174455e46178016233c2d987b082b3185c0fc801105a6056435986170c06252c224828909ae008c14082ab26c20eac26882ee8c2f0b4c0ac844916b117860058c270b6630aa2d8d3a326d9112e28e83c712d909be1a091970bb6164c9a58a2482b305645b08159226e002c16993450cd61fac59f8b570e8a14ec1378c93068245ec2ed8593036a45e456e426f8cd61fdc3b3800b04de0dec5f38be484df2b4c2e78ad482b344dc16980110016112c0ac85a90b6609bc61545a98c2e309a0acc01105a6112c89b800b02b1112e0118281079200cc22585a780a22232169c00b0b4e0b4c1c943cf879e0ef415f45a7801600442d49327226e169a013c1f703d2009a248c4911baa4c822d4d36f0b52178491483ab03f216c45b045e18b522d62013c333004e0afc16c45a9a26e4dbc00891010016169e2c0815904df169c13741598e6605642c045a7a13a1fac85085a7051217fc2ec9197260a185a2d3d09d0fee1d9c9c283630c2e175446545818b022ca42e68b2c8b0317442ea8c2486570b4c195894906b90b4e2f58df083ab2c9c2ea8c0a802300440ea81f1108e29c20eac01103f200440f881d4803319043218c148023006400882d3175616cc5d481f50b010b4e2d381f5178e006600880190b7216dc5e481f50b6e0b4a29dc53b0b52173c5ad8c830bc2313a00cc019002207d42db85b91569094635983d30c06474485d401983aa00442db82510c861c9c00c8cf9023216ba128c5b70cb907562db85b90022255a00cc0190b02075433288b5178d07562c08019049a002c0ea8bfd196a253c4a892930d4e1ad465b825118f507562c0801900222a442d981f503a900662c085b70b72004400c883303ea2f22419c665106622d605e885f8d4e4a4a419c5b70b72004400592ef184500662c0801103ea0062409c3ad19491b9e70180bc8cbb002c29d45818b022c2c2d3c58125de002c60085d1164516062db801105a6002c00885b725de14ee61485d116550b4e51285d1163100662db85b90a75004600881f5003108fe075825c803300645e341ef83de0d9a008c23f003200443b78812847f0b4c00cc019261200640fa801903e208fa1c0c6370b010c5e37383811d8e3b0a172d3a71d5a1004828423f8cca139c2dc801926de08fc1528665001600449d084890cba0d5c4678637063a28dc6f08b010c8642d4335825d0fd649f43a2822f040a4d2c17282b711f90ae61ab88cf0cca072c18e8a371fb24bbc56842438cca139a11fc2a70033004418b8019047e07e42fc800b26de199405e86b30bf617b412142918d66008c48d424386ae0cdc9db8290847f006418b81f900224dbc33280bd0af61b34265823f106615ec366936f0016090c60b8b8718362fa46048ad7165e217c61742438af61b3400582b906f62e6c586423f8d66169c8e44019862e07e489b8665062e4dbc05e801109ce002c011936f06ae199418e81cb245215ec36692190bf219741218ce3276e08e411f801905622d4415c88e71af622d4570922d15cd08e624485110a16362c11c48b59812175c5974317862e002c45a83938bd60e4c2d548b58b72163c0058a370c86185c33587ed0e9e22d40f0c1e1149122d65a38c9d02be30fa31ec95b156d0c5e579800b05560cac18b8df1160217ac1ae449d9baa0daa008c01103ea00440fc849c8c1f2ef49778c10893b4dbc24e800b161e4bbc5ec859d1821127600881f9093916c615c860f14a50ae688c82b916191276008936f226e199405e92290756002c45a85d90b622cec31e92ef144a127447585d1162116c62bd8cdb0b6122d631e92ef144a22d44bd8b930bc22c7224ec49d25de12045df48b599264bbc5d14833a5de2c3231ec83317ca289431e8ad49067174458f8b07158e18f615a887084a30d0464982512271185e64f8d1916f631c42f0c237106500469b7801084a3178430b401184a207c40084617a13a1fdc3b38c9308ce47f49c281a323b5094645a82510c2e4bbc5104617801628da128c01104a2199415282a70c2e324c2ec85fd0d6613a2128c5b9001618f2008c01104a24c0a008c98504a2163c0058011062e0cac155835d1603030c10993868023002c0088b01168e078459b4b018ba2))) (q (q (ReplayFast.packedGroup 6 0x921cdc65b07350d9e5e988dd1ac50bbe04580870cae097215bc3d3004901e603c836882b3056416c423d8916339406641658cee143c0b2416193b6295a092c12b024a1df2014c62115d1006600c8a3b0052006411e4029803207d41ea4019805207e400c8161263d08964b5813282c307c4014c0110c86006433387ed0e7a124200cc01903f200a200cc161044a0adc332831d003200441778665063a190c33387ed0e7a132c0e58fdf257e177215bc0110c86199c3f6873d056d0bbe09a83671edd0ade95f8a14844b07d40144161805207e4112909d0fd642843328019005207d40f5824900220c7480f85d10b8617148cb906320b202348a7846b255614540fd803702c2311c5074225805207d442e41b38d4e06ca014c029044a42743f6874f03e2185a112c1f10e6500a600886431065006601481f9003100a60148a3b00521cba00cc029263e199400c822484a3110425e4225a612138a014c0190cca138c984823d005217342e88a9903ea2802014c01900520784008822503f2120484e87ed0c86094415b86f122e215d455a42518b9a2922112c1f9151d00a63328029213a1fb43a780190022138c98491e308dd02c62e889f28053006433284e5145a006401480b10cca138c00881e1063a37b46f5816b0b1e102c359905d0e664bdc914910103f623ec056840d25323cb482a8eb108f64162014c225261200a40fc825084e318e44fe4251844a4c24399402980220064332831d14c215dc39981eb0052295c76c8a14844b00641734029968630e412482248033006451d802903ea006411ec5d113e900a600c8a3b07aa0066138801903f207d49778393161900661388251047a006400886670c1e12d4014874505de15dc28f866a80530bbc01444b58c1e211c138851f04a208f400c8665066a14ec0f8831d0cba004433385cd0fd62ad42bb85a525f23e8425a90548cbb19741e385cd199d197600886670a3e19742bb866b8cd61692307c27104a208f400c80110cce1fb439e860f05de1244014c83b00510bbe1e38b5884e3094400882ef03ea09c442b885d8ba227e242bc66509ae072c0fc831d1fbe4bbc2eeca1f13a909c6008825105de199426b81cb17aa09c47ef42ef90ae17741774857956e177466b484789ae09422eec5dd0cca004412881f1063a135c0e582bd1fbd17762e6884687d715dc2ee83eb0b3d211e0f880110cca0c7498481cb17aa3f7a419c6670fda1cf42e692bf14411ec62e88b668e9719d435384fc8cbb1734679460f847a006400886670fda1cf40f88491a57e2892128c4910c1e19942c08b2504a2139a307c66509ce124432e872f108e183c32e823d00221cbc2e78665063a094453f905507d229e23a2c5cd15691cbe9778a248e4f175c540466b8fda1cf43f5847f25f119760fc865c8cbf0fa4815465d89221604307c491047a183c97680110032199c3f6874f0c2f173450392f51491183e98f849183ea199424884e68bd30f5451d4491978e07c4152823d003217a42e68491144117a635980110cce1fcc3e38ab7153a2af41f492df0e710566317815884a30e4c12845e18d6618022e3c0e719b106f607281bc825b03742e34091812204b22d7c67b129915f62be89bc8b5302042f442f585ea2e7a246c48d1339168e20091f286e300fc1b8447b886e11ea2bfc0e3139d00360d1800c837b068c0de4393902215fa11ec0b103c2199418e8393264e08f42d48a3b0b9e17342d18c048b534c9c0f092ef0b4b289458b85cf0b9a2ecc2d1c3c708e914ee59e883c88df27cc97a8a12872702c431b81e10cca0c740088ded09ce102c11e8393017902c60f08665063a004405881351ede138c913930906cf174444f40b183c2199418e80110162135c0e58fdf264e0cae5ea85cd057b27a49268a5e8163199427381e1057a199418e80110a2e02c46f686b306070cdc6eb40b181620af4177c5cd0ba2281a058c1e1057a199418e8011144a19b498f87ed0ede07ec39e80b114164afc7968ad50126301a15ec6652612139a15cd06f1d7e0fec834428187620ebc53b41e183e207e489b81e10576197c186821506021cbc13bc94906b108f69b783570022235482241e18656163c9b787330b020784100c5cd19ad07860f085a8818f031c1ac41ef816a06be11e84c882b30af40978277057d04b60969081040207ba052c2591f3500460ac81f1014a06bc0ac80110016199401182a5054e4e8430185ff03ea1a9c0f981e706ce0c7414082b9024a420420682d3931a08ba15cc01102b24e8415286650016029415381e70bfe008c0d7860303ea1a9c0f9828108de1a049a285d910320ef441c81190cd60bbc3f685e10e7a44145204281a7461a0433c828121ea0ae48068a16857318dc26683c70cc64e4c41c40a582b207c400882d302b206bc011851d078e1144052847500164dbc2668b3b226e4c2499381e7057220e42e681190b5e2892169c15903e2056400893a1054a17fc16985ed0c061a0433c8949054e4c240d7936f0016199401181f303ce0c74181850d813e0342181c023099a0d5c2c7863725861ffc140935d045e05442d185a52726005442b4281826200dc1de8838835f056418181af050211be6b282a525260f442ff93130d4e11ba140c1af060605640538335054a0b4c2ff41af82b207c40d74009a082) (ReplayFast.packedGroup 6 0x16c1e085a708a1048e84883008217123418c40a99232198415d86390cea1a9c2a7813b118e326483d8db70782016a03bc24904862d640058159021601dc63081b304e204a40b184d100f61b4a03bc79b0a320aec89b863900ee02a429d864308c20a0423d410b8492090c3308b590576056489b86390216318419981230a4205a402d88330776225c9b1867924c5042e1218b590492056403b88328153198415d863922460c6433e9263040501de16986610b6201dc08582b90151042e31c822480ef0f2c03b40a998ba198415d8639015211441dd831908c2042c0998281020a06ba18cc639224619f4463805a85a7198415d91370c7219d4353854f118e23e43428bd720f63192121cb5905a6090c1248159123211243cd830d8cb6151c173c80f0829090e5ac824902b20b4c48c844b04850b4e5ac913705ce1acc3cd841512960ab43648449120e4b4c2358ca082c70ab40b142258cf61a141129122859f086c2fe42b9811a02fc62e4281951a16144a04159a26e0c3400c413b8a2204ea013c1f903e244dc013831902b107a63cb8853115d058e9d185e082af4af468b415588da1562097c15713dd009e013833106661a1434184b503f204bc3018df3055a4bfc62e412f8572009c1988333050248642e291370d0a04bc0aa82cf09ba447431081e90fba2e640b18838859f44dc013833102b104be25a82b909b6009c26686630666135c14083bd0cfa18e409783cf091e18c40f4858485730a0415c81f907b50ae60138683096a0a0421682b906620ccc90c85c5226e0d5c342867d0c7207e461d8d2922ae123c99782cf0fba1f845cc816305a6194c26c81cb002a137c7a489d885a7169401342b985a617f2140c02705021a0c9b1428183f21714013833106661a1434191370502447431084ad26b6235412982b921760b668e8841485730d5c82282d9057240ea16cc2d91d6a100483242d9880e0fe475b42b994d60c945374281a26e009c1998331096a0b644198bc7050242ec902831685032f1c46a8357050240ec15c85b90b6e204a140c8d506ae41a45e382810b920eb453e42d98b8a44dc013835706661a1416c80190112021c05f88b11136071c7a4453b895614ea2e2c2d7004d12d60138683096a169689b833103f20562216c04d0859109632c90c485b3123c2564027a26e009c31c80190d660d5c39782950c3a447445886dd04a708a430140099b523e5c7e181010011031e067835a804f07c40fc802725aa094a013d13706ae031c397852105b202d41f2844d1aca021c013857d02b10b6639780c705b24d3c30e911c85b3031c89b872f011a009c00c839f19f610940f8846b0822148427481f9081e171427185a502320b6441e86fa8b4b00cc1ab8745105a17dc142920b0296195c2e685a4905b087c4ca48178b9a34223cbcc6d19360cec610475d80322d7a397c1f10e5d0b2e16588368e5f07e45ac4035804200d404688231a990b2e165834517b630e21c6c38d08123b7c76845b98b6e16e467345c992a6174c2ea8b52875f3afc83983ff20dd0ae615c83af19d5171600c8b78875f0eb41d88cdc85730ebc1d88ccc846f22dc11b892282b300645bf40c7818e056426e930903f2094e5bf8249a26e00620fbc2b9141d056689b81f903e205640fb81e90492447430e86510b6202a412944df802a0d5c0e5855326f61cbc7f09027046e2f52129c01506ae072c5ac832b07ca3c547ea851304a61cba15cc9ff140a1e5c500407780ee103a0acd13703e220ea0abcab1036a2992097d1b102ad031e063812f230603c420a412f83e244dc0ac8357017e071c423801b005604bc099415983e2056416c8623223a17120acc15903f214ec2e280c70d5e12d422485c5018e1abc25a84d303f244dc96e814506ae005415c84df156a172454c83e91e61137e2da84de8de319dc43245c5a26e20ea0acc1f1018e145c09786f103f205645ac412f8956031c26c8517226e0d5c3598019116204bc36e8dd6825f031c31c8bc70b8a2d62063d137039604bc06388470eba055e412885110da20b440b81571095211e0438089002a3d2440b412f83e204ba41cc357039600543978f490ba227b2097c83303d207e40fb812f107212345ac483b8032185a41cc1f9095620e490285c3178d20e625484ab03f211445ac483389c213a4329911c8f532b1453046178c2e2b0a3becac30b9e2a0a3a2cc31181e30643d48c1e884f4d24283439d884e0e72399c5cd15711cbe4fa89d313ee28145018157141d1cae06f83708df7008431686230c5e0ea426486090aaa14542128b548df345ac5d744398872224c7b9466b80660f822e2c5c50529109e21380d0857f19ac73d412f857e04ba378c95f0959164e37885930b2a415a378cffd0b22401a335cffd0cbb0ffc8004657a0863e7c17090028c8700cc01081328393030c0e446178ba22832307c03d0076000a18bc3170df1171639086fb07ee1c02172c2e50b89170e45d85c3203a3ab20acc4ab078205622eec4b720ad1716758905d07fe4152097c12f05b1170e96283f71d4d0d762ab80cf06b916966898d1c8a77015c3958033026512d632883190ce512463be85330ff511ee6b692ab21a221343bc43d390220f4c28e8b3908a2014441c81ed0152031495590ec88df196c03443d58c7e19046464115822a)) (q (ReplayFast.packedGroup 6 0x3c6c73d803b2002115c32f80d30b8e1bc436f871b0f061e3436b8ffb0df611dc48a8433086e1c0e7de92211ffd1bee800855b267213ac21f866381a60dfc04b89bb0cc51b5e22b843d08f1116e32f80e901d639ec7e792712002052c7fe80e91cf603ac7e786f101da3fdc22b865f01a6031436786d70db21dfc39b879108fa156c80287031ff2155c344869b200e164c22d46f1895e13140968f928dbb0ce41b0857f046624b220cc6dd1e35091e32f900101a644ec4cc414b829607e67fe80c3018a4004801855d1f9e12f478d84191ffe07e406180c5200215747e784bd1e3603cc7fb824701860314800855d1f9e12f478d80ef1cf61a1632f888a883340042ae8fcf01e63fdc06180c5097a3c6c0778e7b08b2197c1cc84370d0a1ba436f86db237a1da427c852508311a1606182468297400c7fe86dd1e36052c7e780ef0cd71a143358ffe8d0b03bc73d803b2002116432f8cff03f340040628433087a2e047fd414b80fe018c800865f03f2052c3428e7b01e23fdc13092a51fe11ade219843d19620e7c7fd414ba00e052c7fb80f11cf603cc7e7865f20021f5c3c685c78cbe1ada0a5c07f00c6400422c865f01a603146d78db104ce171c0fc878b0f123f3c8ea87c300da291407781ad1ff23ef473d866b1f2600ec7ff810d1c4610cc21e814b208e3fec17d931b03be1f7236ec0ed01d208ba361c4af208d1a1680084590cbe1a143c686b7a3ea2662355d1751f791a7612b915e8d0b197c80080d308f919ae73d803b2002116432f938a848f093412782471fe1198e7ae86431ffd197e8008ffd0caf0ff48024649a0020314219843717023ffa321c16b02de3ef40838d988c7313147c943d7951206d44f043d1a3120e221e1d2a507a1076632a86330cee48a42bd83d7078618c441181d913bd11063288c6a867f0cfc5354117909a11044148d4b022d18261888f588bd7037469145dda0c217747d144318a0223da214c171008203ec040806308ca099c218924f0e0e47540ae809709d610cc21445c98956329a136c08304d916ae406832e89f71c648c5871b23520404489815d095e12762758552885f416421b8f2c8857447c00c436b8e7a0a020afc36b02be31f4153842b1699057e2158b4d02be217c660442b8ba232f20afcc4502be2084628815f1976176c65e436b804e2e9a0afc15f1d9e32e21a2d25b07a1057e97881f517fe0dac2f58cc10c9232f42ec8b4d188a057c1a28df686d7009c5d3836b197e00447678cb9223e478c5ff436ba0722f1a1b3c7670e861d5c1b340afa29e10bc8a780af196217fa057d14f015e086c215846b0b5502be155836b0c721724304914f011a127405741ff83fe07b401b40af854a190c1b584fb0cee195c31a8027066e0f946a9936d003202ba32bcd8d0436195a321c5c90c861a0c97f8df28c8707ac8a7867706d613ec31a86870d6a0f94987821b0c721724304808d006e423c0868025079a190c00c8657844e0bfa321c229044e0b94539436b86d612668a78cb086d7453c04685fb08561a04234850709320daa107c9e713c627c410789e08c73023435986030bf611ac407460795be2bd458287b515c9178623185a28b93453c21590eb08d6403a26fc0eb2585066e0cd8197020e4042203c4df07f2101c73843c9879202f2048c3cd012117161ab80b48b73030c1aa45a381be098c2d145b788aa10d43fc45b187ee1b0a2d3c0e7235e1b1412684330d25169637a9185096e118c43384168ab300fc0378c8501ba3f4229dcf19152d137e7f284011cdd12d620483fd1d6d128e00e866a89274984214449180ba018c754448f94ea2b041f48a9e835706ac3f2434f8cb60d3c0d7447b8b2a128a213c515084d0eee31083ba88c30b6c822901f1ede1c247e244519ffa118c80142378016429a045c0230116270c4c5895d0cbe08dc4e543a99bc60dd691e825c865b124c1d484c908d21552092c3cd024a43a211fc32d06ea08fc50b444b903a38421e2c6610789112631986750d4a42b2216c6550d5e19ca1f5c6af25c902be5068a83026a289c05788bf13dd0f661e4936287a707ac0fd89c0879f176c512438d871a421a1e1c3c307ae14ca1e5c33512190f16161897e84330864246433187620cc21ddc62b0c5e150a1ced0470739083e1078b2086630fa432590e31f6a1e6429187c706621a721cec5110916109a199c21525e5028605084208663176439c4075a51201d206bc0d71a79079e0f381f310de206203bc20900ed0c966949157000d0c662e68a3a85a70ce41cd42b98fda1fdc39e874f0ece0d9a15bd3a1066d0a0608d82cc84e31a5c3a340938126104c79c426f8ba617345404243805e0e7211ec5110479089632583ea84471adc4784203970a48ca0fcc0e513a107c6044808d0a11079632c8372824b18ac092908083c30f641e2849083671aac30141afa6564d0a0b1c11b0c0e368c333415985960de41f4826e82771acc37840a597220292094c5130fb1049e629841318d102960ef8d7880a3014405241238cea079413f410b82320adc1e9402d8d4e24a41114027805a2c6c0169365004d00b60fc81f1005a2dfa054c21f024601ea03bc46b0d39016e5dd88591d3d00b60f881f903c2092415d8159226e2d64121807700b600b401780c90b0a1d7c3fd405b8216049c054851d1232) (q (ReplayFast.packedGroup 6 0x2fe0408ff70b4e09941308ff90d3a3fc204dc107026204dc0b5817f09363c6c21e85ba81333ff403184570002347c0058067076a20bc7fc8d711fe1019e7fe90070b26083486340558002015400e807b1ffa018c800845701ca0fd40888031001a3fec7de8f5d01f605b40ce80811b5e36c4801855d02023c6c0338ff902a234e41148ff70b4e09841338ff1200e095c3c0406781020e1c6b88ff71fe209d412a824480ab00040068ffb24ae400c02a90011ffa053407283f5095e26c48de878d0fe101560009182801b10341149386800b009c09a40018832019c80180051f9e40042ae84590cbe034c03f835108ee1e2c3c4878f23aa1c7402a81bd012e000401d800d1cf608a47fb828b0135015604c8f5d000a3f3c02a816b02de052a04cd00100ce400c0028fcf0aba116432f80d3008205cc0808ffb0c924dc404b4005800a031406184bd01e63c6c7fb81dd017e1b7c06180c5097a3c6c0778e7b0076015480080d31afe1ba404c8ffb1ffe10cc93a40bf8186031425e8f1b01de171c73d405589d602fc0768fbd02263c6c0b88f5d00aa001427580bf01da3ef40898f1b02e23d740848067019a04e2089c067000a13ac07680cd1f7a02fc0b580eb1f9e05b47ae810905a2220a076c0bf02d6362c00240bf80ce07e40768fcf01de02fc78d80670cd6400a080c43d26e21fa2076c0672006068c800855d01a606ec03390032002197c5f1871e817f4004033900308b2001406980e901da03ac73d8ff71f9e01742ae81a3017e04047fc836104ca06f438b87af148a14dc3618fbc8203043c17940bfa002019c80180eb1f9e157407480d31f2616f438d91f508a9019e002865f2002034c0d580bf1f9e093c0df8ffb00ce39ec2ac803f0d9e1b4436a80b923aa1c740898fbd03c61fa46ef81bb1e36156c07693391fee13ac1b0815d1ff2040412341e383c61062089c1bf1ff6197c05f80671cf61564367876904060014800811302ce366431141e3837e3fec32f80bf00ce39ec2ac86cf0ed2080c7e78005200205bc0f18fbd1ffe044c0b384eb072d019e10180bf1f9e00140748f1b09e206fc7fd900101d23c6c21e80f11fee080c00281ab017e3f3c127865f0fd21b6c37280b90f2220d4803823305ea362c14d8f9300ce3ef2119d00101d23c6c0df8ffb0fd21b8438e80f11fee00140d580bf1f9e093c06987751ff1080e0df8ffb017e3f3c32f900102d6080c7de829301e203a47fb8f1b008610f43f491310dca1e4441a90070b563fe4119836104ca24bc22d87fc8527080c7de816b037e3fec00281ab017e3f3c127865f2002034c73d8559007e1f9c36786d51bbe3c6c05c871d01da06ec7fb855b06c24ce47fc84eb05ea05740808f92840705ac0df8ffb2002080c73d87e70831080e0b581bf1ff602fc7e7865f2002034c07880e91fee3c6c21e87e904061b8c37287370f2220d480385ab1ff20d8414941bf800a06ac05f8fcf049e197c80080d3037e39ec07880e91fee3c6c03f840d1ffa018c22b857f0c5e130c7ae81910082080c04a86db0dba1f0c7fc8267065e401a317c0bf1f9e06fc73d80e91e3615fc206865f13b915fe002816b09e305bc6c58fbc849f06840cf8ff9048f0bd47c941e382e6091a0dfc0bf1f9e093c7c9819f00d60174002900101a63ff422b86d701da3fdc0df91f518fe3fc40f184f1010a02047ff8fbd0226001a278c00500d602fc7e78ffd0dae03b47fb805d049e3e4c0cf900108ae034c0df91f518fe3fc427889631ff113c603580bf1f9e3ff436b80ed1fee400422b805d0afe1b3c22a424f800a06ac087814c817f093c7fd80bf018a030c2788ff7097a3c6c0778e7b200218bc21984371a4a3ffa317c65f000a030c0ee888a849f030c06284bd1e3603bc73d80bf09e23fdc002862f03bb09341278ff103ba0912317d001087a1a12311c4eb0c85080e00286230c5e030c6d7824d049e080a321c3971ffd06ae80081ab08b7115c7fe420384063fc222ace7b037f197c93841ab895e001480081ab098a3ff47c984551cf610a46688fcf21aa15a44898fbd1b16449c0df854b277911567fe80050cbe034c06180f101de3fdc7e7819f001e099c13090071fe21a6c0f18245054e378a09cc16b004e04e20d5cff9017e0314061845b1f9e13c47fb826508aa3c6c0778e7b007601fc32f80d3098a06ac7c9445b9ff212bc32f80d30342116c73d80f11fee09942628ffd001e3e4a261c0270212172222dc4292001115680080e901d639ec7e784298de23ff21bfc4551ffd0d4621f9000848f190c7ae414b86a23ef2002c14b2002034c7fe806308ae116c78d824701de3f3c0028ffb087a010c1bf8ff9200a16c43c6878b237a35dc8ea89b103ae198c257859309d60a6a1bfc0ef1f9e03c47fb807f0cbe4004069826503421b12002c24701de3f3c0788ff708b63c6c8008ffd0296034c062804d081a001421984371ffe0e7c21883dd1f7a12ac0ce8f5d08521adc8034005848e03c422d8f1b1ffa052c32f8daf1b62130c3a880ef1f9e400422b865f01a64d749c1855b09d611dc3c5918b1aee475433189bb06fe00147ff8f5d0a02190c6e98fbd19960572261c40d098612fc318858b178d091e22d8f1b20023ff422b8e7b0df6091a384c4af13611bee219814b08b63c6c80084371ffe10f46928ffa8daf) (ReplayFast.packedGroup 6 0x1b3c642808f1cf502ee25780071ff646144d88ffc811f12bc0098f1b000e3fec023927d07ea3ff403189b108ae091c21982d51f7a02040bf80ed1f2606a426290028027001c7fd8013095e023c7fe90010196036c21e89b108ae0fdc0b591bd0f1a0be4860408f8026023c73d80d51cf612bc0038ffb000a3d747fe921719921b3c8c286f51a8202ec2288baf0c71004e0028f5d00263ef40b880ca81ef0fe48024013a08e3e4c1039003000a3d7407c80071ff640047fe83f708ae105c25b86ff24a63502003c0051eba001c78d80131ffa400406580db02e605c47e78fbd0e5239ec15f8cc90d9e411c7c985a5040e400a003c39f000a3d7400081010886014c055816b020a39ec01e80f707ea4004070806f0da2459c00383e309360484089c0f901f63e4c8238fbc800f000422191ab03da001c08980530002110c05584691baa4c8a089c443170103de8008001088646ac02980ab073e0f74484849b000a3d740828e7b007a05ac7fe808d07fe038403786d122ce048407b81fe82131e343e585be81df00147ae80f901f63e4c7de90470e123ff2065cffd200200147ae804108ae032c7fd843d07ee03ba065c105200200147ae80411cf60afc21f80ca8203000422191ab274236b40808e15064a133c25386e682033ff40298443000236b48d5839f095e00147ae83f5081a133473d9001200a0f8c01e80e108ae07b40378043000e1b3c3c680f7230a044c0b78f93098a3752009c39f095e0234000807f02020fd42068ffd1cf61244800900501c2266422b80430d9e1e348c283ed07e2004c2c9811308d63e4c26290030272352a080d0010202042473d4101895e0e7c7fe810101b600147ae804100de1b643c884570d9e46141f6801302263e4c262900300c601fc0468001026211ac06881398f7e097c0368ff882633ff422b84af000a3d7402080db00de1b3c8c283f1025b164c802411399a2435422b8913082e3ef48018df90861042600087bc8203000403ac00d057d013e25784b7208e3e4a01fcc85251216da01dc02702610016000803f0076013c73d855b1ffa001480082bf08ae038403a8ffb09560404219847700861e32080c0751ff6038401d803f0ab600046d68b971e360e7c4cc8fff0db210dc5ef4005807e135c01d800480eb00ec01f855b025a321494487f8809f2fc426b8004807736c46d7803f00763c6c000804f00ea00ec78d803f031a36bc6d8829480eb102c05640578866110c1bf8476807700fc0b5855b02023fec0848e7b00763f3c80082bf01aa266403a86d520061c7425d403b821239ec01d81011ff6015c0b5803f02f23ef40898f930b1a374c8008139057e032c2198fa4822739ec2ad900102264012099c1a50dea02e43e1878722a2097c1a182db06aa3fe2089c1a50076035420480cb133210cc21b86cf0db23ffc05c8791248213ac93a845308f904260808ffb020b000400641018202036c800410182d600fc2ad8001020a2fc48008ffd07ea115c080410582d639ec3f390008197266406a8d588137097c068407581ca00ec4cc86d10daa475438e809722c22454219870280cf039403a4039800200e41329007076a3fe2021cbed1cf500fe800820d07ea00fc00080431f9e03940848ffb019639ec0248ffd200a009c1ca8023026a404404d816b020a3ef46658f930226400c09981b906be05fc25784e30cca1dc403383b51ff2450c00a417f991e26c2099c71b09f646f43b882731361044e072855d0b4a1c5c2de40cb8226032a096c001086610f41858f1a822704247fd8c850daa1c747e780e5007e36c40b587e71e3606340bf818f1f7a06740dd855d200610a41f284e282133f3c065810902263e4a084c20d1ffa103473d80e507ea00fc09684af096e138c801877104fa154c275819f02d600fc383871d248222ac7de835f020e44846538307002a3fe2065c03f0009010e800820d07ea00fc00080431ff6015c2068e7b1ffa04241a38133217a400c07b8f93096e032c20b4109a00a008c8008e7b01c23ff40b5818502f23c6c7de803b13321b3c36880b923aa025c8b084331ffe0e7c92a859b0b92042407b8f93034a16940ae91f72005010e10683f5007e3ff40138457026a05ac0c28f1b008610f4077420d807e20ca101d2d50d5a1dc423684b883c729f454185b314fd00fe24d900109563fec10684cd040610cc01f8e7b200a3ff412381d70b26384c23589b126c61a9c0f181dc848f46f43c6806584523fdc07385b0807f08cc01f8c850da21dac0328ffc841b4004106900109563fec119849b00022fc473d803f190a1b443b58ba1077108ce1fb8ffc8407080c2558ffb2002133421d8a78840740042578203041a136c541801120090836255843b1ff5080e7fe84ab1ff612a480083f7000236c453484e7087a3c6c027830b0f7202b20fcd3331529078e1ce8f93096e155c80141dd8aa64dec80141bf869a48120dece7b010236bc6d8836d06fa3fe47fb82650f9906ae7e78ffd08ae018c2ff8ff702f63ef4040818903560ddc7fc81a704ca169a0d5cfbd0712203480181a9017d05be7fe84f907e23ffc14e8592829709ec2358d4a827339ec01d8057095e36c41d083a3073e25147ff8ffd057e4e3c86e4113804e042608285c881df036c43a809681db000421980ad04523fdc2d382570df9))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7ff839908ba3e4c007803907e6010c37b8d77137613ac8ea918b0b1e004c000804f105e3fc402980450d763fe4355800d1f9e00147ae832121e63c6c02382a72601014e0068fcf000220bc7f880051eba03e40b580551f7a350c0298ff90386341202ac16b001a3f3c0028f5d011205ec34f8f1b1fee010406c809680a700044178ff1000a3d7407c8d430d823fe2027cffd000e3ffc1cc845d001e010c37b8d77083617048034045801a3f3c00092728087001c7ff8ffd1f26003c01c839908ba0fcc0028f5d01f2000420b8913271a400c7de8ff901120ed40964039800a3d7407c80071ffe0e6422e800d1f9e00046d787730eee35dc86a841b0286105c489938d05b6400c7de8ff901120ed490884ff1f9236f41bb86990245004e73d800f1ffa19740028f5d007a001c7ff8ffd08ba4004070914c801f3e4c8008433000e3ffc0068fcf086e10d478d8ffb00a6247c16a816b03163ef400780e10e5239ea007c1a5000a3d740038fff1ffa1174031800d1f9e02143948e7b057e00f403781bd02661b3a006c001001a068c800800f01ca157478d80431ff600e42198dad02d606ec009871a80730114009c013001e3c6c7fe803924fa0afa01cc0071ffe0e648fa91bd200203940028f5d023a00e49d58e7a808b0034800855d01ca001c7ff878d2185010e009800f1e360034800855d000e3ffc01f804480273ff41fa804300263fea021c0071ffe0e6400690010aba039422f8435007e11dc73d878d007246f408e401387ea003c78d800d2002157407281a300021034021871b0f1a004c0dd4045a4fa39ea01cc4af001a148c002804f096e0152009c16b00ae36b2006c00d1ffa004c07b8ffa8027000403a800d800a3d74801800d1cf600f406e806f0db21e4436791f5008a3ff4800800f1e36014c0098f93033e00e2009d003008a003c78d8053010e4004009805d02be3ff40038fff08ba0e640028f5d001a39ec01e80dd00de1b3c8c283ef0c961b643c891f500c602140008daf1b6200e40ce824f03423ef47fc810d217e0ed417d90071722165c01b81d10d7203f407f87a3090d00e604380071ffe1174031808500021f0c12f803901a23fdc236900704da3fc405f8478801f00140078f5c801b00040068045800e3ffc7fe839900263fec022878b2002039443f4045800a3d7402280071ffe40043b5843517420eda02ecffd000e3ffc00280671eb9004e7fe80071ffe00147ae83f500ba01940098067895e131427c80b31f2501960028f5d00ba3fec02283f5000e3ffc7fe839908ba156c26e900101ca10d423b878d237a1db480281d7076e163c2c38d6d03c501761fa80071ffe3ff41cc845d00c600147ae8001081a400473d900501ca00f4037802300861b3c8c283ef0b260ed47fc81a1138a20bc7f840139ff6001c7ff9001086a03947fe90050b621e343c591bd1aee075c1cb859309d64cf2003c0051eba004c7e780071e36003e0b980ca800f3ff40098fcf001e3ef40ce808100ce01748008433000e3fec046800101360fdc22b806326f9003e032806700ba40040038ffb07ee115c0098fcf01ca111404680011b5e36c4068825f011e06043438567069212bc2628f93033e003a047c0650a0245d2032c05d2002001c7fd83f708ae004c7e780e5086600147ae900300ca068c2ae81bb08ee05b43c68fbd237a013c4d8406780ba40040038ffb07ee115c0098fcf01ca10cc0028f5d08d2108c8018065034615740dd847702d605b43c48fbd0b4a42cc7c9405d80263f3c0038ffb2002039402e846900cd017680080131f9e001c7fd80051eba023c02e84af098a3ff47c9845707ee3504059d0d7190d01767fe808f0026001402e8e7b0ffe1a4c059856504d214045d640b380ba39ec34987ff011e004c002834904d214546a6405da002115c0038ffb072a018c02e808f0a46004c7e780e5000a3d740228411190a367c3679185017226c432580b30ab60d247de808101f606740b6811f02ba185435c9095090a0ad42bc90fa8167400422b8063011e004c7e7808d000a3d7400080d104be02cc7de85011a9902ce040819d02da17aa047c0131f9e400407280071ff6019e80181a30aba01940dd816b0ffe39ec20280670fe101967fe8717017601740038ffb0e3647d46428e7b237a400c0098fcf000a26c402785a500ab01547c9405d800e08cc7fd4013a0023ff40038ffb00ca39ec64286d90f2247d4070805d011e004c78d800101663e4c0a6904702a200747de808101da06a40d390031ff211a41048353234903b622b80071ff6023400091c104be0344235900704da099c7f885b11fee02fe21991928167115c0478099000e3fec0328e7b190a1b3c37a91f501c201740008417200615a41a482091f7a097c04081a52381026600281131eb901960098f1b000e3fec0468001008e01ec1fa8ffd200a018c1ca84570132091c07783ef0b2611ac3df80651ff21bd40598ff704ca1dec12692651f7a069c05f40b3811a00040a5869f1f26105c80140658f12019204cc00100263c6c023807b1ffa115c0038ffb072a018c80283f5011a00147ae843301560b540b58fbd010203ec07680b30352069480180991f2503560008047000a3d747fd80451362091c21980ab05aa02b40b58fbd03ea03ec54c83b30241023e0038ffb0176) (ReplayFast.packedGroup 6 0x429c2cf84b1146a0b748b8400d955e00b400640538d12176c2d09307214e08145508339073a0c22023c4d7265100362e78a7a8013009c00b40038006002420a892b001a15ec0238621043616b2023c0090006143c20a86b30ade14fc584880e801b000c28780090d6615bc29f89068007014c359807500064b94006400380ae014c02a805d09a6011c991806700ea000c037815f080207e454d85951d05019e037804700a601d40478057008e149a001c06f00da48e402380552646014c269805d00ae000c31a86d300ea13640458089011e019c046908c811f0fa45fb408d896e3eb2045d0e109a6053c21686550941022654e85cf14f101e619f841f07d2287203ac6b3071501be02983eb00da48e4023863500ae014c02e870109b20154037866f004e42ac1ee406f80ba011c02a932300ae413c172806680db162c02a406794da29c42098a6880cb286c52b8a9304f228c2031ca55150a286413c8a2e80ab014c02b86b321d2009c26c8047052e017400180090c0648d418b8051026a0cfc21c8a6880a7011c3be81f500a6000c032806300320e6c19c80270d6600440048603246a0a2436380550619019635990ca80c7002402e80470c6a0044369849725ba019402980570d7e357c03184e480cb0abc07a40638006002428b900a80a744dc02b80bd00ba0044369802700a61e5409a4053804e015c05e86b300ba004436983030d66145c301822700a63dba02ec6b304a5015e00186b3001248d426b83f50b0e009c984813500a6487c7b68f6b1ede3d4c3eb80110211014e01389c680071acc4a5841508da09ec00185f70af6086c31380568007014c20a8289129611b435992f70012135c0138047175a1b241488089003600ac04381370322086c1138f3f00064012029c047175a1acc2fd8603226e11b4152806300ba151440780bd120e4bc4043805280c71acc3018227040501763598603054a17ec236913700ae4dbc34a869b101e089c10d808b035e0062029c01900a5015e0aa85fa808f0024023892b0ef21e6c3598078808f00243bc86b3008e013e96a8203242611b43ed85f6808f1acc02380bd07924d8a023c0090ef2148c3cd85190c6a1acc027867d05b2113485d8421073e0e9417e84690b160164023841506d2241c1449293053e42443cf8337003222c416b8f490c0d013e00487790c6a1acc09d939d0841002602b86b30c0617ec2b585690012009c11382ab03ea08a43778dd704b6013c19b90bb093e0f22027c6b30bf612640fd81eb00ae15ac2b483730ad61acc301822704521bbc6eb81f50556009c19b805700ba0c342b586b30c06089c11486ef1bae096c10d82ab24920a242fd92130ad200240d886350b0e05ac0c3817d03820d6405e85ed016e0fd4268856d0a8618ec027800b233a1182027ccf1000201840278abf0b7e328c2ca87c904d6414c794905101b601b202ec6b30c0607d415580090eb9015e35986030ad615a43cd81f1044e008c04680870112417c82e90591f8a10bc276896680ab241443e893726ae2312029c023116e226c4e5896f0126267a027c24120b2049c63b4009809e43a435992d50c0600248be80b508d641fa004c04f21d21ca42b5856909ba1acc30180f324264b54269863507ca088c12d822725ca1dc44d28151120e0d6c0e3846b05ca05ac0be83790011013e359861f243e19ca021c35702be0b2c021400380063dbc1c78f6908f63d9a023c50f0a79011682389b30981010e1d784b520d6100475d403f836a373433683390d421fd201cc6a70c0100764078750802f28940588a250b9a07d451040138512176495a400f867a08da006c3e7050a0b3a003c1c10a8201a41438ae8800b1edc2f34001801e3ff40038fff000a3d74800865f09f2494c36c80011cf600f44c34001802605ac0658f1b001a3f3c32f801702f6062c0c491c3000e3ffc0078ffd09f21dcc8b3900100020aa439480d4802f004c0068fcf02d6032c78d818b200236bc6d8801701c2039c73d8ff706fa3f2a00bc0071ffe003c7fe84f924a61b64009800d1f9e05ac0658f1b0312062c0bd9001000a3d7400093ab1cf6470c7e58017086602b415081aa802f001c7ff800f1ffa13e48de878d2002117423c4013801e3ff40068fcf000e3ffc0028f5d2002004c8608e7b057e00f4070836e80274004007800d1f9e3ff40038fff000236bc6d8855b0026005c78d80db086e195c85b40178ffe06fc2238cf6802740040038fff1ffa117473d82bf001a3f3c0038fff000a3d7401e80e1007e01bc7fd86d90f2211dc2198437123e3c6a007c013095e00347e7800f000a00040a6802b0222043c89b8116802712bc0068fcf001e001c7ff80051eba05ac0098e7b007a053404c9047022205447de80170ad2400c80082bf035213b407086b0802f00347e78001039e0d3c21381dc802712bc0068fcf001e001c0008daf1b620544823814d07763ef400e807b226e3f2c26e815b001a3f3c0038fff0ad2400c80284ed00162a9a007cffd001a3f3c0008f93001e12dc80185690f09003e009800f000a3d747c980f9000e3ffc7fe839908ba018c0068fcf010a00e427c80430dee35dc8ea89bb083613ac022900309da3ef4023816b02f63c6c020809701b2027400b8ff7049a074411a932f1fe1011e0068fcf07ea26440b340459ffa)) (q (ReplayFast.packedGroup 6 0xbc0fa80670cc2122431b80370ff6077c05292b9210238d402291df00970c5c0a24045807607d4244851f0c6e1984033803703be00bc05287fb257238d446384cf274212bc022809300162afc023c1570b6a32ba022d27d060a065c0229148807700bc0fa84cf00ce19842448637226e00ec3fd81df014a4ae4265804b004e1584256868104a612bc0e5804701273f7c758905520b2024c826404ba26e18dc244866100ce07d401784cf0076029426587fb03be4ae411581cb095e089c023832b1fda39dc7f38feb0e563f5a023c1cb001604bc0238bc68077198426581cb006e08ac3768033001604ba01bc67500961bba019cded04561b4a017c1f300ce00bc31b866100664e8401b821502920c2428e83c504421f6413b4037805e00cc28e80671ea20e02019c48900ce18dc01790df0cc207d49d084cb07be00cc2568037103e00ec7d98168806f12240338637005e437c26582152742041c11e86870d4e23642aa903080671a0401980510c0500ce9d086810a3e00cc24480670c6e00bc86f82150cc2077c04e822723a643e404b8036813b019c10a866127420ccc18084c51d460ea2019c60906220a8426f83d0805f122433d930d013a00bc019809f0dde08744ca809c813f087c387409d8912027c05584cb013902ae33b86250cc203148c186ef0b5a0bb417881ee813f19ec31286610912132c256809d018a2fc49a986ee813b19dc31286750cc24edc2aa92b70839025e3308149114a0c22049c0dd06e1019e266809300ce025c095809d018601ec059409d813a025c28f809302560b0416182bb274235a401b809f0c364e2404e80970a3e024c09582c105860aec9d08d69006e027c03384cb0c5a198403d8243016208bc17b80aa8163025c04e80670996024c09582bb274235a416082c3006e090c316866105d602ae3a5832c813f4e8412c82990546065c1219126812f1d6c049c0672742122484082df095a1a040f980b92582180a033c09d00ce1ad4304406780b20b0416180bb010e00dc1de862903c20aec39682bb058618a405d808703c201641608037077a196431682b10cc202ac2888239127a024c0338549013e01140a9852301a22b3410880b11636025c2ec801705921cec850868d114502c617f8339002e47b403a40ab813a4e8405880ab0a3e0652055c4cb00b20b0416180bb010e00dc1de927d078218a40f0809d0c5a4e8431b80ab0186031456684a70d0e1a9c2fb8097028a0cac17140bba74202e615280b6813b07cc31493a10c6e027470c80b90c52027427e81ca817318a49d0809d19320c4427e81c90c3608fc616409d89964e8404e853323a60e1405c409d8d6a4e840e580bb030a027205dc68103964e84246933105aa02760e787230186027205cca29039902de0ed825c81670c5c03640b18586452204dc09b0153153c00e409d8c36097204dc09b10221a9c04e92e509d10276564834b013707d43d940998b9a33d204bc2270bfd024e24580251212142a048cdab2189023e32786a50aa102361eb8a5681173544523407580de293400385d113ed01be03a8a51149e01bc5264089801619a203bc00b0cd901d642f89f70ba2293202ac05500062922037ce0f0e7a17442e68027002e01bc2ce89f680df005c0fa8d511491004e036806f00ea1abc2698a0100ee28242da83e91c1641541f28b1b0636004c507864f09b20cc44ff401393f227d4500864b0682004a03bc06f09a62804036936f09b2283c50589ff0c8e15d41d880c105662c6c4fa40758a3223d2037c6af252501b65388bc70ba207d44fd4047880e011a034cc552209012e02580a880cf07c40f2405d801646da009cdf30026180a02bc1631511014e35683d8800f1ab494940018a823a8c495800108de1504354865b1e8a143c029800708d61424282817d0c321c2a029c053038e03cc20a400180a6150435480010053193c1df400180a600640138abf0052017402b835505060c7445e800080bb01740144057804e014c00c85410cee268403486210c26334c85f8fc90b72461c1aa80cf063a071c02b840b0bba1cd45b5405d80a62fe2014c41501e61504354850f15d21a8c310827b0a0a11ac014405782f60942014cf450a8220a43df802919a5014e7a285410d52014c49586eb038a2ccc068405392561aa406280cf0a82143c33b81c30e6211ac03b86a30c260db2023cfeb1fce0fec73b400d801a136c30b800d09b6011c0fa8ab8808f136c7c5800d8022011c469862b079a19b43f6873d001a02448408e31002d00360238053264e003433687ed0e7a13341fa80571aa2002202bc66d0fea1f043f987c7147e2764526882b1496209c52181b5222a173c31f82250ac646746e6852d0949014e02383cd0d6a4d8a023d137008e133454c800d0cda1fac8508a5f00a62aec1188a4880a7135c00680470492133454c80530e9623ca029ca5f0cda1fd43e089e9057a44546ff8dcd0a460b4c55d40478492135c26684db0cda1fb439e826f0a3a0f1c7098047004e005c10c847f00a6045408c88b300ab1734526405388224344955805326f6196c6b340538cda1fb43d384ef26f1011e13783c708ea0802016c5cd1415003626b804715564c9c55688d30c3e18b42b88851024a133454b86410022199c3f590a10fe61f1c557800d1566176c2d0930700a6) (ReplayFast.packedGroup 6 0x24c17488c08127009c466407f80e2020c4df9399122d019e018807106be006401c804710b6021404185cb0bb2019c4df807f0fda017203fc0710102020c3a78e05122d019e018807106be10aa023c08501063f344df85d103ea22e201cc071004e00ec3f687f70e9e1f443b3936f10b6019c19c8045008e17641b182890071019e9b7885b00761fb43e8874f004e00c4038835f003201144bc8047810a020c023404b8b9e25a2023c5770b9501165128e89123900ee01880110cd900c60228031103500de3a69236806300dc0188085008e009c03f8097099e00ec443888910e622140499096807701fc01380470096005c01d8993126a05d438691eb00cd00ee0258831007601fc01b884f010202140ba81b50e1a1c4c3d2876511da13ca04bc027002e011c04f8097107d027e02380310102021444388811b7e024e3d687571d1221e203fc03709b200dc040808500fe1c343d291eb012636fc27a848509a625ca049c027008e019c466407f804e00c440a8093107d00ee435803b109e027c01b804700fe02c400180aa81630204042899b1b7e13dc4bb84cb131102ae04080850b9a265c6df84d912e901fe01b8031010201fc3d687150eae000c05585cd02ee136401392468157012c0408083127e0296702891c8077011c0188081010a029444e88871bde1eb43ab803a814b011c025807102ea02d4386404780ea00c440a8047006e029405580b109b226ba058c001109d02ae052808100fe02ac0138001002e371c54440ab808e020403f897d01621d543898dc9015502c60238e89015502960238071006e020404181750e1a47ac744832706720294055c02711b502960ba87150f8a30f490e4071809620c2023c24d006e012c0408083013e011c48e893f1c0a1d5438981751352000c0b284dd136a004c5124047806e012c0408083008e029435680ab1206230c1938323124a01c2055c0810106381446085cf03a6242a052c0471d1202942e68916814b00dc0238e890096240c04f807d010a020c0018a4702ea1c4438985cf0f9e1d944858fcd2622216c0ec88e0808f027c01b808501061d4c3aa87cf0e2617347e6885b014a005c02386f3122d029602581fd127605d40b289a6813f00c4040808310f222542e6888f03fa3714439403b8062012c040808310f2381443d4037806222640258943006e26ac0ba870d23d600ec490403180622484018802711ae011e04080831b8900c602580a50062011a038c8e5067a2382018c08500fe020c03883cb0062027c79085a90156316468540ab879601c404f85a922ba00c40558653099212548a440ab80e201fc042809f079600c49bd8f36813f0f2c04f80cf267e11ac1ac80ab0171027e01883cb00e218cc03f80830176353c4c080b9013e193c22491270925027e03f8083228a3c74041807f130245747808f23016231e425b809e817301c4018833517760dd403f807101063c940188bbb1e4626041e58f1d016202e205dc0310796446c5dd8de3015702ac0188bbb079601c4040808500fe3c347878f0701721a2c2678947124e268c4be833b1b7e23fc3d687571e0a3a2418788da81731a2c04f89af0a4a268a018c3cb00e202e45d690cf0c66021403f80831aae3c842d49149224e13fc018863101761554352827e817701fc04280831e42033c23685831e763cd442d85911e7102e6224855508d2481a04fc933131e0cf44874071866a18cc05c86a50e1602e43528027013e01c405380bb09fa02fc05e85d312c902f60408085017a36fa05fc5d312c102f605e85d3119102f63d687571d12174c48540bb81721a94013809f00e2020404280bb122e265c4688e890eaa13f43d58dbf12e902ee05c809f014e07b4352864f01020214041934104fe3f0205cc335121a027c03886ad09fa029c04080850172249c4d1897112fa36fc3d685d30eae26fc74481fd11b502e619a890d013e01c435684fd014e02e405a8793017625942e7899a817702040428def0a521eb43d58757100e02ec48189311d122d2c24188c3036e239205dc081010a37bc3d687570106381441540b98102021404189391326291c54491651c09027e356809e816b020404191eb016a24d44d18e05122102d68f587a5010202140418def09ea379c49340b1a2ba194c28184c8813f060c19a8633013e1a1a052c0a5066a027c8aa40aba3c2452204fc08500fe020c33b80710156353c04f8d56815701c418f8677014e463c05588a5049602d40678d4c815701c48ac8085010635bc6e5872518be373a052c81b0baa000c42a409fa3c2452a04ed17700e1025e6f488488127020403f8dc9002d00de01b8003137100ee744803a80cf3a24488404b854e011e40d80458ba2218201dc02711ad00de2e689c8806b40ec752806d080a4102019d1df00f603a40cb402f899a00ec01780330d6a13f2019c6790622182450886ee805f00ec01781f500ce19842448637006e00d41138033014a19e42d78909214900ce01b84cf03ea00bc01d8227008a19e4019800b157e17f41e18046808b00ec28f866100ce07d401b80352742009c6b481e7045618dc9308044806b00dc01781f500ce19842448637006a488c0524035806e00ec28f81f500ce19849d08637099628a48dc939103ce089c02583a7068a00d2025c22b008b38d402540378076))) (q (q (ReplayFast.packedGroup 6 0x15347a88a22800f001c01c4045805600e601c804480ff16d403640779baa000201cc24900ee1fb439e80091aa200e2012c025000101f6066800080f70eb40364037806e2f4a038c2e500d900ae00d864f0d5e020c015860280cb0cd48ad405987b601642518424805700ac11687708057137426c83db016500a6014802a80af00a4094405580520a52029c029215501460148876809f00a46fa404b80524972010c0290d0d006600f80210b0900462898000801f170c036400b85660d0439f400180a60044000800b1552013c051800f0e9601f2007c00b00220004554804f0e96028c2ea804a801744dc008801900a21744005800f00aa07d46314055802201dc3f6873d1aa2003c013800b03ea2f02007c5cd00a1002e59a9137168a00440058bf500ee1fdc3b3923701c622b43f590a1259e068c007826700a2177c0484051802201dc3f6873d18ce009c6a88a2480972dbc2e68b6c8023205c68181f516e100060008011009601442ea80112612280a001c3b100d9000600180010492015403880771552015c15c807700ca1fb202bc057010a2be2038c00b00aa000c89b8ae302c6295a02ac011004e01c40138003226e2e740008aa90022092403b87eb0fee174c8508767176214645c693ad16ee4b3a001c0290006092489b8077001217543fb80110a2e296c4f28a0300aa0d9c55493a10fb1000e0088003154501c60018bc080cb0dac62b405780060046008805380360202028c01b154500be0718090802344dc0288c97226e009c5ce8ae3255e295c00c8c950022173c2e885cd19022d14648802f0ede0f540384051a26e009c028801715ee33f400c807700ae014c5544057a26e027c59840538572291a028c05100a6319c2e881f51669014e0288c670b9a318a028c02700a22b3c5e181b5226e00640088bf515521a9c0524051856a35443a0873d0f821d8403f8afd036a2f9c39f8aa906720cec60c855f0735011e1528336807f038c0d18090805319fc31980450022089c6f540238b123e9a000c027005201dc3f6873d0002008c01f8281144900fe2e680468047013c02385cd13d90006023804f11d200740008a5715120044011803e808f00440278027008e014c57680511771014e023804f13d24abc0044051803a00040118057255e295c01fc6a7007d013e014804f01360804479404f804e000400e83352676199456484e2808f007404f402b901648d42358877240d00060158029008e17cc011854700060004013833505de14ba023c0470f361eca023c5f30046151c001802b0a6a03445ac8001014100ae015800319d2000c0158acb0052000c00580270056058c58b402b8052009c00180470f3600aa023c0290be6008c2a380030002009c068804700574a3403b87ed0e7a002c04a40238046196c014c01d0031008e3278044803b0aac0d9401b804e0144027892900062c6c89f81f5004600a42a5801d003600ac09b8959002e2104412884b1e7e01a2028c1f5009e025c029809c809f00a4356804e8053000c6fd86ad00521354267822726b500a66fd806500a601441fa80290cca161c11382291d5241543ac8f2880cb37ec155802703ea1ab431a80650cee089c339831300f6440c1e98dd5066d01ee6fd80650556000c05584e080cb37ec156800303f601ec04b80ad00d900a60328b1b1bf60aac35680291636497c6fd40659bf6089c03240ada6f60e32032c0651bf61ab4339861f243a2c6c37982ab004e07d400184db0d9a02bc4c1801700da4dec2478fab254e2c92032c6ad0ce6187c87483ab1bf648e4310921d16360ab4155802703ea000c05a83f500a602b405792d50bb201946fd8229243a2c6c15586650006161c0584065986e005c0328063041e005408d85d703ed02d600184e0816300549bd8f331d7a1d6483a40ab8bf21ab44c180af26b248f494a40959aa20b340c985cf012902a606485568117022c00b40a58cb6002c01f40a38e96008a04cc09919e607d45b485d119e9027e35392930136006204ec37b0e4e282a04dc6a725ca000c04d84e300471a9c0139137013a027c2a792990046472447782b6804744dc001809f0136006404e84cf0a9e4a6457580a3004625744cf89cb135a25bc20984732115028e054809f8d4e025c1e69362812f025c3538603044e1dc204ed1370d4e009c33a8c9907260cda04bc00309cd0256625816315b100c60189112812700c48954091806246ba044c0c70aad02162e68afa8107151c3cd82e681032a942e68aa280ff0ad4008909280fb2db42e88d0080e319a43f6873d00fa0b34085807080fb19a43f6873d1aa22b6c9578c5680e3004433487ed0e7a354463385cf189901be263815080cf0fd4515405d8062067c07c8c8722261bdc8d491d50e36025414581b880972b0c0018732808f028c048404595861ccc0fa86168077485439d8d508073199403740318062173401c87ed007500e6013874f008900c6018807106be00640238081010600e44e6805d0fda1d3c05240478062004402387d30fde19b2023c039008e216c033804b006201c41af80190af6085c018801100e20d7c042808324b640bc1ac80ae80cf00c4038835f003200e4023885b0cca01f404080850106019c2b886050c16183404487ed0e7a1d3c3d3807f0c6a04fc04e92390afa13d43cf83290592) (ReplayFast.packedGroup 6 0x28dc51c8a310ae6120401d405d804e005c04c82b300d601e402e8573004a02bc039808d09021f8c9714079804a009c00b92a70baa01d42959293140901d60129293140101ae013801700d62a6201ac027002e02b40328001006a2a6451b806b91522aac020c52b254d00d60138017001a02b403286890162000401a809d00fe017405e92a6806b03dc30e8035001a02b403280b1000201045568a9701024152020c00d015a1a2403580ad20be0104295851f01da2282035c35d20aa03ec8224035800201dc0328689006a01e4035807480f30194344800100ee00d400680bb00e900d6082800d004e1cb48ef8015006901d6006802501ee180c31082ad21020eac3de809b020d019600c806501ee034c54f406580ea01940408abb00fe415203ac027002e003406d80d500ca2a4c55d8a3d153e01c624085730c9a00ee01d807480cb00640588ac0808b034c07b404181b63f7c82f80e101bd00f605380648003025c04f8027000202140228071019603442ad804100f6005c03c8ea9207a00f48a9879d1fb611c408d80cc80f70214000809f0196034401380791f31010604f80270002021403880cb01a201e4000809f01a201142ad8f9924fa01ac81e8f2922a601043ce81071fb605cc0cf89e100f6035a042c027013e000409a80d1015501c6013809f000204d406880450156229c4eb834101ea005a000c0710186021406880450f7a00048a9903d00da4112061c0d10196025c93e851b013e011401380850f7a1ca406180f103360cd407280fb047604041224097813e032c0688096810b0004022808901a2005481d8085208901c60688070820f41243de8ea8820b454c3c2410183d6113a07fc5250a622aca07ec01b15dd03ee89b8158808f44dc3d44039a26e011a009c0130071018e89b8062808744dc02140f9a26e07a207bd11d007103d689b816081df44dc19540ed8f7200e2074d1371001039e0a08038802b44dc00a40e5a26e232a070d1371f29037e89b8d7a81bb44dc9c840db8ee200e206cd137066d035626a803881a7194c01c40c78ca200e205cd137193902be89b8a58811b44dc52b4089a26e0d5a03bd137039501ce89b8a5c80cf44dc531405da26e2982026d13713f1012e33880388067012c7b1804d006602ba026c22b0001012e1138000809303cc3c24033807244dc26d80b500023e042078f79062a38e406f80331ebe098c2f085950b463dfc232845d1a3e3e0c7be8f4118b60e7c7b8889105c2110c105860f00cd00ce10e80008057006c576400f80362782000c039226e003c26e80331f9600e400784d50ee2009c00b802b20b600040a9807520a2012482384b71f39012689b8a591f522a7a000c0390056416c00784dd09aa1dc4024802700fa012c03b805b26be000434186210ce500ae01c800f09ba1dc401584d50aad00ae01c8b1b226e00e43b880c7005500ce01c8b1b007244dc00784dd09aa1dc40198039001e103c82884dd09aa1dc402484db1d5a009c82d804b00ee17240a78f6b1f3a00f40d684b70df201ca025c039226e009c00b800f0ee2137426a81cb026a3f747b5853b011a35ec2958fae80670224015c015208100963568038801f00e489b800f004a1abc01584d30066414402592e501361ef484881592081012e82880d5209500ce01c84d3012d0096419800fa26e00e40198f6b015a13640589051009a0094007804924fa012c7958fdd02e601741c89080804305f4010405da26e14ec04089ea809b00e4058905109b202b40198f6b0ee2026c024927d009a1ef439488431e56034c9ae8fdd206601040b9905b00fa118c05e9047010201747ce40b1a55a00e2024c0b9016100ce8288039226e009c3b8905d0136020c0248bf1209612ac2e48705026a041c29080330d064b9400a85b920810356041905c818b44dc7e540c187ca00e200dc0c1003a033406291371512295c3ef89b70f76428459085d90072006c0a081d4819b0334068c4dd0071033601c801b00122a2c2ea80128183030401c801b1515032e2698038818300e40608a8909a62a1a064c3150071030606080c580322a4a060c027226e295c00e85cd144a303491290848133191432380988147028c36940bb813602ec82a40bf8b123d8205ecaad158214ac04c40b981724e5455940b98a6202e205dc09120a102e62948a96816b006c01c40378f6a00dc291853102a601f2058c49d20b5026e04d808f00da3ab204dc09b1d6102be71c8f81011e3de2056c4cf0071021e043850c81573dbc7b3806d1ed502960528fe91fde023c73940a5814a02540368e76814b39c40488fea81471c04036872081433af4047906c813f136401c409d946e01fc51c409b812a417204bc4e50d5e1394220867280e70fd4039406d87fa01b204ac3ff00d90246204806c811f10040364085880601b2041c3f900d902061f4806c8003141c000405b8a2a000202bc6770001012e0158fca808f19d42e2401f827a011c20a40198032007658d80388033011401c8057003a006402d85f1011d006600e80390c9e1a9c00c84bf077d006601c864f0d4e006426a806d0ce61d441168316803300e426a80810c9e006c9b780270cea014c25183e1003e0b1400c804a810300e4267803900ae01149b3801d051e0d5202bc03900ae006c0038b5880af015c28980390c9e)) (q (ReplayFast.packedGroup 5 0x6009800100ee001c00480fd002e107c09a8047017e3d6a000c013000e002420a8001083e04d40194013802e005428c84150002028c0608013049a036200ac007002a173401840158052005c00a85cd004627b200ac5cd002e005408d8007026a03bc7ad4015800e005c57f80e9244a04d47ad400f91521734033400d800e148401e4009800e008400a800f0032005c016808d0baa2a4c004801313fe00345448529254d00b60108015001e000c2ea85730c9a02d40168017056621c4308848300ae00349d08845004b00440604015800e00840078019002e009404680151525009603880d500322a7c00a80ae8043005c0078019016a2aec4548015805e09e2007c01d016a17a2006c057006900260078007803200740568089000e156c004801501ba155c0068021007214ac062804280430024003855b00ee147c05680dd0aae00540448025006e00e42928057004201f201cc03920da41d4394808320cd00de0568a9e8013003400480070ab602b49ae80a9004a0da2004c007011200240528015006e157401cc0a120e900de8359073011e3aea004c02504a5001e003809f01f1001e0038009013e00e461a8a4701120034559864700e600dc01f8647090a03fc3ea907520e21a4403687a1100900fe1448ab3148e01f40a992d90eae202497e868e8073148c1638ab30c8e1a44401873d0115001e0038039016a02b43d885cd007302b454e403180362bc2017c5d901ce02d400e8581004e0f3c022803f00c200c42f185e50c8a0d0401c8dfd005e1a5c3b0403f856600fc13890e4808b176c033403f80621764073804c806317542ed8031016a02e2018c3410566176401890e50e921d8c0a340318c8a17942f1803f0b320acc164800b11be4a9c696873b03460a3435e8103096600c2017c365005e0d8a01fc5d9016a039c503402f833e00ba01cc6cb0e9220243b1869106ca00fc1b14001845a0002019c033007201b40488e36807300e471e4029805201dc20a802901e61e7201cc0951ef500a600080490052034411580b280530124068809f016a00a422783db014e0162014c001009202d406880c9009600a401c8044805300040638049013e02d406883db004e14e42b585690192013c0148199218a033c109867d00a616b431585f4809f05f4024809f016a03441ed84a322960152014c0010092027c05a80d101920f6c3cd80270a7215ac2b4804b009e19f4014894a809f013c0cc8039921200e2024c00100960124301404581d601441c1403b8002032418c4001803a000403780f6800302d4000403580b603b2000c045000200d405880650132009c00b805d1466) (q (ReplayFast.packedGroup 3 0x1d2002c001016a03449a64003816a003a000c027016a00144798001066a000c07382a50bda17bc04380b6800b000c00c80290002080400e80e7001a17642e98062800700640048ab50076000c00b800f00124a9c69682790016173446f81a308ce099c071805f000a024a001c00915810006003801100020f6c00b81350026006c08d8003017e3dda009c0011089004631e8001802200044f44011803a001c000802b002e046c0078019002600548f280690e7a015c008876101824e84926921b2605005600b800f0236006460e8c27036a160422593a100ae0092009c007000200ac51b8017023601a402b801f00a9) (ReplayFast.packedGroup 1 0x405a801d000603540688027002e00640028aab153228dc0208aba800b000400c80d5000a21a401d85d50082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32403 : (runProg 6 (evenMask 217) (s32403,get4 s32403 0) p32403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h82 h84 h93 h99 h104 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s32403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R (R Z7592 u28 28) u104 104),(R u1 Z3 1)⟩,⟨(R u82 Z910 82),(R (R Z4775 u12 12) u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1828,(R Z5450 u117 117),Z1828,Z1828⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6620,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4083,(R Z7822 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z5600,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),(R Z6811 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4368,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5042,Z1389,Z1389⟩,⟨Z2336,(R Z5824 u117 117),Z2336,Z2336⟩,⟨Z3441,Z6905,Z3441,Z3441⟩⟩,⟨⟨Z686,Z4592,Z686,Z686⟩,⟨Z1650,(R Z5309 u117 117),Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z6232,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R (R Z7165 u104 104) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3988 u12 12) u76 76),(R Z7651 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z1001 84),(R (R Z4793 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1898,Z5493,Z1898,Z1898⟩,⟨(R u121 Z2956 121),Z6715,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,Z4192,Z288,Z288⟩,⟨(R u84 Z1219 84),(R (R Z4876 u12 12) u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5645,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3260,Z6833,Z3260,Z3260⟩⟩,⟨⟨(R Z462 u12 12),(R Z4415 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,Z5209,Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z5960,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z4646,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5346,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z6312 u28 28),Z2635,Z2635⟩,⟨Z3719,(R (R Z7255 u28 28) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4012 u12 12) u76 76),(R (R Z7736 u28 28) u104 104),(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z4814 u12 12) u76 76) u93 93),Z1049,Z1049⟩,⟨Z1955,(R Z5516 u93 93),Z1955,Z1955⟩,⟨(R u57 Z3021 57),Z6751,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4259 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z4897 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2219 108),Z5679,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3322,Z6855,Z3322,Z3322⟩⟩,⟨⟨(R Z515 u12 12),(R Z4456 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1560,Z5237,Z1560,Z1560⟩,⟨Z2430,(R Z6024 u116 116),Z2430,Z2430⟩,⟨Z3569,(R Z7048 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z799,(R Z4696 u117 117),Z799,Z799⟩,⟨Z1743,Z5391,Z1743,Z1743⟩,⟨(R u54 Z2722 54),Z6452,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3762,Z7337,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7767 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z4833 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5559 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R Z6772 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4315 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z4978 u93 93),Z1358,Z1358⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5748 u117 117),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3376,Z6882,Z3376,Z3376⟩⟩,⟨⟨Z632,Z4515,Z632,Z632⟩,⟨Z1614,Z5267,Z1614,Z1614⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6124,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3615,(R Z7118 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4741 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R Z5425 u93 93),Z1762,Z1762⟩,⟨Z2840,(R Z6536 u28 28),Z2840,Z2840⟩,⟨Z3833,Z7458,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3886,Z7602,(R u1 Z7 1)⟩,⟨(R Z940 u20 20),(R (R Z4779 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,Z5463,Z1837,Z1837⟩,⟨(R u57 Z2941 57),(R Z6644 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4095,(R Z7831 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z4861 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z5616,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3211,(R Z6816 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),(R Z4376 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5195,Z1393,Z1393⟩,⟨Z2345,(R Z5833 u117 117),Z2345,Z2345⟩,⟨Z3447,(R Z6925 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z692,(R Z4607 u117 117),Z692,Z692⟩,⟨Z1654,(R Z5327 u93 93),Z1654,Z1654⟩,⟨(R u54 Z2572 54),Z6252,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3689,Z7179,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3994 u12 12) u76 76) u93 93),Z7659,(R u65 Z27 65)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z4798 u12 12) u76 76),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1919,(R Z5499 u117 117),Z1919,Z1919⟩,⟨(R u121 Z2960 121),Z6722,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,Z4206,Z294,Z294⟩,⟨(R u120 Z1224 120),(R (R Z4882 u12 12) u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2175 108),Z5657,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3293 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z483,(R Z4420 u93 93),Z483,Z483⟩,⟨(R (R Z1472 u30 30) u61 61),Z5216,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z5980,Z2404,Z2404⟩,⟨Z3505,(R (R Z6994 u28 28) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R Z4659 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u99 99),Z5357,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2661 u116 116),(R Z6332 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3737,(R (R Z7273 u99 99) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4019 u12 12) u76 76),(R (R Z7741 u28 28) u99 99),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z4820 u12 12) u76 76) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5531 u93 93),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),Z6756,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4271,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z4928,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R Z2241 u99 99),Z5712,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3337,Z6860,Z3337,Z3337⟩⟩,⟨⟨Z535,Z4468,Z535,Z535⟩,⟨Z1574,(R Z5243 u117 117),Z1574,Z1574⟩,⟨Z2438,Z6036,Z2438,Z2438⟩,⟨Z3575,Z7059,Z3575,Z3575⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4715 u117 117),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1750,Z5403,Z1750,Z1750⟩,⟨Z2738,(R Z6468 u99 99),Z2738,Z2738⟩,⟨Z3793,Z7367,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4046 u12 12) u76 76),(R Z7774 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4838 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5564 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6777 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z4996,Z1369,Z1369⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5775 u117 117),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3384,Z6888,Z3384,Z3384⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4531,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5280,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),Z6172,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3620,(R Z7131 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u84 (R u82 Z892 82) 84),(R (R Z4745 u12 12) u76 76),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1773,(R Z5430 u93 93),Z1773,Z1773⟩,⟨(R Z2850 u56 56),(R Z6560 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3854,(R (R Z7469 u99 99) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3966,(R Z7615 u99 99),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R (R Z4784 u12 12) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,Z5472,Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6664,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z265,Z4100,(R (R Z7846 u104 104) u116 116),Z265⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4866 u12 12) u76 76),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),Z5626,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6821,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4391 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1425 84),Z5199,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2380 126),(R Z5839 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3455,Z6934,Z3455,Z3455⟩⟩,⟨⟨Z699,Z4620,Z699,Z699⟩,⟨Z1658,(R (R Z5336 u93 93) u117 117),Z1658,Z1658⟩,⟨Z2619,(R Z6268 u99 99),Z2619,Z2619⟩,⟨Z3696,(R Z7200 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3999 u12 12) u76 76),(R (R Z7690 u28 28) u99 99),(R u65 Z31 65)⟩,⟨Z1025,(R (R Z4803 u12 12) u76 76),Z1025,Z1025⟩,⟨(R Z1923 u117 117),Z5508,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2964 121),(R Z6729 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z298,Z4236,Z298,Z298⟩,⟨Z1235,(R (R Z4887 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2200,Z5666,Z2200,Z2200⟩,⟨(R u126 Z3303 126),(R (R Z6846 u28 28) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4431,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1544 126),(R Z5222 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,Z5996,Z2413,Z2413⟩,⟨Z3524,(R Z7002 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨Z1726,Z5365,Z1726,Z1726⟩,⟨(R Z2665 u99 99),(R Z6412 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3752,Z7294,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4024 u12 12) u76 76),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u54 Z1080 54),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5538 u93 93) u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3046 121),Z6761,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4291,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u82 Z1322 82),Z4946,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u108 Z2273 108),Z5725,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3352,(R Z6866 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4475,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1588,(R Z5254 u117 117),Z1588,Z1588⟩,⟨(R Z2449 u79 79),Z6060,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3593,Z7070,Z3593,Z3593⟩⟩,⟨⟨Z811,Z4732,Z811,Z811⟩,⟨Z1754,(R Z5414 u117 117),Z1754,Z1754⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6488 u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3803,(R Z7418 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4056,(R Z7788 u104 104),(R Z164 u20 20)⟩,⟨(R u7 Z1148 7),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R Z5576 u93 93),Z2035,Z2035⟩,⟨(R u108 Z3116 108),(R Z6786 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z366 71),Z4346,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R Z5017 u117 117),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z5795,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩,⟨⟨Z657,Z4551,Z657,Z657⟩,⟨Z1638,Z5290,Z1638,Z1638⟩,⟨Z2507,Z6192,Z2507,Z2507⟩,⟨Z3642,(R Z7140 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u84 (R u82 Z901 82) 84),(R (R Z4750 u12 12) u76 76),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1790,Z5435,Z1790,Z1790⟩,⟨(R u120 Z2859 120),(R Z6576 u99 99),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3861,(R Z7568 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3982 u12 12) u76 76),(R (R Z7625 u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z969,(R (R Z4788 u12 12) u76 76),Z969,Z969⟩,⟨Z1893,Z5486,Z1893,Z1893⟩,⟨(R u121 Z2952 121),(R Z6688 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z270,Z4115,Z270,Z270⟩,⟨(R u84 Z1209 84),(R (R Z4870 u12 12) u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),Z5631,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,Z6826,Z3256,Z3256⟩⟩,⟨⟨Z440,(R Z4402 u93 93),Z440,Z440⟩,⟨(R u84 Z1435 84),Z5203,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),(R Z5859 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z6940,Z3470,Z3470⟩⟩,⟨⟨Z703,Z4630,Z703,Z703⟩,⟨(R u1 Z1672 1),Z5342,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,(R Z6288 u116 116),Z2626,Z2626⟩,⟨Z3712,(R (R Z7250 u28 28) u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4006 u12 12) u76 76),(R (R Z7716 u99 99) u116 116),Z35⟩,⟨Z1038,(R (R Z4808 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1931,(R Z5512 u93 93),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6743 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4251,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1254 57),(R (R Z4892 u12 12) u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2209,Z5674,Z2209,Z2209⟩,⟨Z3317,Z6850,Z3317,Z3317⟩⟩,⟨⟨Z491,Z4443,Z491,Z491⟩,⟨Z1553,(R (R Z5231 u93 93) u117 117),Z1553,Z1553⟩,⟨Z2426,Z6008,Z2426,Z2426⟩,⟨Z3551,(R Z7025 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R Z779 u12 12),Z4687,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1738,Z5376,Z1738,Z1738⟩,⟨Z2680,Z6428,Z2680,Z2680⟩,⟨Z3757,(R Z7300 u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4030 u12 12) u76 76),(R (R Z7757 u28 28) u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1114 82),(R (R Z4829 u12 12) u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1986 7),(R Z5550 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3056 121),Z6767,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4310,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1337,(R Z4968 u93 93),Z1337,Z1337⟩,⟨(R u108 Z2280 108),Z5738,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3359,(R Z6872 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z618,(R Z4498 u117 117),Z618,Z618⟩,⟨(R (R Z1603 u79 79) u93 93),Z5262,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R Z2453 u79 79),(R Z6084 u104 104),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3610,Z7076,Z3610,Z3610⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1758,(R Z5421 u93 93),Z1758,Z1758⟩,⟨Z2825,(R Z6508 u99 99),Z2825,Z2825⟩,⟨Z3821,(R Z7444 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4067 u93 93),(R (R Z7798 u99 99) u104 104),(R u84 Z186 84)⟩,⟨(R u71 Z1163 71),(R (R Z4850 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),(R Z5586 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3195 126),Z6806,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4356 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z5030,Z1384,Z1384⟩,⟨Z2323,Z5817,Z2323,Z2323⟩,⟨Z3425,(R Z6896 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z679,(R Z4576 u117 117),Z679,Z679⟩,⟨Z1643,Z5301,Z1643,Z1643⟩,⟨(R u57 Z2522 57),Z6212,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3649,(R (R Z7153 u99 99) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R (R Z4771 u12 12) u76 76),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1821,(R Z5439 u117 117),Z1821,Z1821⟩,⟨(R u120 Z2913 120),(R Z6596 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3866,(R Z7588 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨(R u82 Z915 82),(R (R Z4776 u12 12) u76 76),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1830,Z5453,Z1830,Z1830⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6628,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4084,(R (R Z7824 u99 99) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z4857 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z5603,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),Z6812,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4371 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1390,(R Z5043 u117 117),Z1390,Z1390⟩,⟨Z2339,Z5826,Z2339,Z2339⟩,⟨Z3443,Z6920,Z3443,Z3443⟩⟩,⟨⟨Z687,Z4595,Z687,Z687⟩,⟨Z1651,Z5314,Z1651,Z1651⟩,⟨(R u121 Z2548 121),Z6236,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z7166 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3990 u12 12) u76 76),(R Z7653 u99 99),(R u65 Z24 65)⟩,⟨(R u84 Z1002 84),(R (R Z4794 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,Z5494,Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z6716,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,Z4194,Z289,Z289⟩,⟨(R u84 Z1220 84),(R (R Z4877 u12 12) u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2164 108),Z5646,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3261,(R Z6837 u116 116),Z3261,Z3261⟩⟩,⟨⟨Z472,(R Z4416 u93 93),Z472,Z472⟩,⟨(R (R Z1469 u30 30) u61 61),Z5210,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z5964,Z2401,Z2401⟩,⟨Z3500,Z6979,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),Z4647,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5348 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z6316,Z2652,Z2652⟩,⟨Z3722,(R Z7256 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4014 u12 12) u76 76),(R Z7738 u28 28),(R u1 Z42 1)⟩,⟨(R Z1070 u93 93),(R (R (R Z4817 u12 12) u76 76) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1957,(R Z5519 u93 93),Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z6752,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4263,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2221 108),(R Z5694 u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,(R Z6856 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z517 u12 12),Z4463,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1564,Z5238,Z1564,Z1564⟩,⟨Z2432,Z6028,Z2432,Z2432⟩,⟨Z3570,Z7055,Z3570,Z3570⟩⟩,⟨⟨Z800,Z4704,Z800,Z800⟩,⟨Z1744,Z5395,Z1744,Z1744⟩,⟨(R u54 Z2723 54),(R Z6456 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3763,(R Z7353 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R Z7768 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5560 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3069,Z6773,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z342 7),(R Z4316 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,Z4983,Z1361,Z1361⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5749 u117 117),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3378,Z6884,Z3378,Z3378⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4518,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5271,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6136,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3616,(R Z7123 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4742 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R Z5426 u93 93),Z1763,Z1763⟩,⟨Z2842,(R (R Z6544 u28 28) u99 99),Z2842,Z2842⟩,⟨Z3835,(R Z7459 u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3895 u12 12) u76 76),(R Z7605 u99 99),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1844 u44 44),Z5467,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z2945 57),(R (R Z6648 u99 99) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4096,(R (R Z7835 u104 104) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1184,(R (R Z4862 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z5617,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,Z6817,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R Z4379 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1421,Z5196,Z1421,Z1421⟩,⟨Z2346,(R Z5834 u117 117),Z2346,Z2346⟩,⟨Z3449,Z6926,Z3449,Z3449⟩⟩,⟨⟨Z693,Z4616,Z693,Z693⟩,⟨Z1655,(R Z5328 u93 93),Z1655,Z1655⟩,⟨(R u82 Z2596 82),(R Z6256 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3690,Z7185,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R Z7671 u99 99) u116 116),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R Z1920 u117 117),Z5502,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6724 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,Z4212,Z295,Z295⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z4883 u12 12) u76 76),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2177 108),Z5658,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3294 126),(R Z6842 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z484,Z4422,Z484,Z484⟩,⟨(R u126 Z1539 126),Z5217,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2407,Z5984,Z2407,Z2407⟩,⟨Z3506,(R (R Z6996 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),Z4667,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5358,Z1712,Z1712⟩,⟨(R (R Z2662 u99 99) u116 116),Z6340,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3739,(R (R Z7276 u99 99) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4020 u12 12) u76 76),(R (R Z7743 u28 28) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z4821 u12 12) u76 76) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5532 u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3032 57),(R Z6757 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4272,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4931,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2269 108),(R Z5713 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3339,(R Z6861 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4470,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1577,Z5246,Z1577,Z1577⟩,⟨Z2439,Z6040,Z2439,Z2439⟩,⟨Z3579,(R Z7061 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4716 u117 117),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1751,(R Z5404 u117 117),Z1751,Z1751⟩,⟨(R Z2745 u61 61),Z6472,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3795,(R (R Z7378 u99 99) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4047 u12 12) u76 76),(R (R Z7777 u99 99) u104 104),Z141⟩,⟨(R u7 Z1143 7),(R (R Z4839 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5565 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6780,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4330,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,Z4997,Z1370,Z1370⟩,⟨Z2295,Z5777,Z2295,Z2295⟩,⟨Z3385,Z6889,Z3385,Z3385⟩⟩,⟨⟨Z652,(R Z4540 u117 117),Z652,Z652⟩,⟨Z1633,Z5283,Z1633,Z1633⟩,⟨(R u108 Z2493 108),Z6176,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3633,(R (R Z7132 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u84 (R u82 Z894 82) 84),(R (R Z4746 u12 12) u76 76),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1782,Z5431,Z1782,Z1782⟩,⟨(R u120 Z2856 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3858,(R (R Z7472 u99 99) u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3974 u12 12) u76 76),(R (R Z7616 u99 99) u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,Z5473,Z1879,Z1879⟩,⟨(R u121 Z2949 121),Z6672,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z267,Z4104,(R Z7852 u116 116),Z267⟩,⟨(R Z1206 u56 56),(R (R Z4867 u12 12) u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2123 121),Z5627,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6822 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4392 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,Z5200,Z1427,Z1427⟩,⟨(R u126 Z2382 126),(R Z5848 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z6936 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z700,Z4623,Z700,Z700⟩,⟨Z1659,(R Z5339 u93 93),Z1659,Z1659⟩,⟨Z2620,Z6272,Z2620,Z2620⟩,⟨Z3707,(R Z7217 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4000 u12 12) u76 76),(R (R Z7692 u28 28) u104 104),(R u65 Z32 65)⟩,⟨Z1027,(R (R Z4804 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1924,(R Z5509 u93 93),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6731,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4240 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R (R Z4888 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z5667,Z2202,Z2202⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6847 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4435,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1545 126),(R Z5224 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2418,Z6000,Z2418,Z2418⟩,⟨Z3545,Z7006,Z3545,Z3545⟩⟩,⟨⟨Z768,Z4676,Z768,Z768⟩,⟨Z1729,Z5367,Z1729,Z1729⟩,⟨Z2668,Z6416,Z2668,Z2668⟩,⟨Z3753,Z7295,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4026 u12 12) u76 76),(R (R Z7751 u28 28) u99 99),(R u65 Z68 65)⟩,⟨(R u54 Z1086 54),(R (R Z4826 u12 12) u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1977,(R Z5540 u93 93),Z1977,Z1977⟩,⟨(R u121 Z3047 121),(R Z6762 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨(R u82 Z1325 82),Z4955,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u108 Z2274 108),(R Z5728 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3353,(R (R Z6867 u99 99) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4478,Z599,Z599⟩,⟨Z1597,Z5258,Z1597,Z1597⟩,⟨(R Z2450 u79 79),Z6068,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3594,(R Z7072 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4734 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5418 u93 93),Z1755,Z1755⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6492,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3805,(R Z7421 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4059,(R (R Z7789 u104 104) u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1149 7),(R (R Z4847 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,(R Z5579 u93 93),Z2041,Z2041⟩,⟨(R Z3119 u116 116),(R Z6788 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4350,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R Z5025 u117 117),Z1376,Z1376⟩,⟨(R (R Z2319 u46 46) u61 61),Z5802,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3413,Z6893,Z3413,Z3413⟩⟩,⟨⟨Z663,Z4555,Z663,Z663⟩,⟨Z1639,(R Z5294 u117 117),Z1639,Z1639⟩,⟨(R u57 Z2509 57),(R Z6196 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7146,Z3644,Z3644⟩⟩,⟨⟨(R u84 (R u82 Z902 82) 84),(R (R Z4768 u12 12) u76 76),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1791,Z5436,Z1791,Z1791⟩,⟨(R u120 Z2860 120),Z6580,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3862,(R Z7571 u99 99),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3983 u12 12) u76 76),(R Z7643 u28 28),(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z4789 u12 12) u76 76),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1894,Z5487,Z1894,Z1894⟩,⟨(R u121 Z2953 121),(R Z6704 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z271,Z4116,Z271,Z271⟩,⟨(R u84 Z1213 84),(R (R Z4871 u12 12) u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,Z5637,Z2136,Z2136⟩,⟨Z3257,(R Z6827 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z459,(R Z4404 u93 93),Z459,Z459⟩,⟨(R u84 Z1438 84),(R Z5204 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2390 126),Z5868,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R Z6961 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z704,(R Z4635 u117 117),Z704,Z704⟩,⟨(R u1 Z1674 1),Z5343,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2629,Z6292,Z2629,Z2629⟩,⟨Z3713,(R Z7251 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4008 u12 12) u76 76),(R Z7733 u28 28),(R u1 Z36 1)⟩,⟨Z1041,(R (R (R Z4809 u12 12) u76 76) u117 117),Z1041,Z1041⟩,⟨(R u54 Z1936 54),(R Z5513 u93 93),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3018,Z6745,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),Z4252,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1265 121),(R (R Z4893 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2210 u44 44),Z5675,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,(R Z6851 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z492 u76 76),Z4447,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1554,(R Z5234 u93 93),Z1554,Z1554⟩,⟨Z2427,(R Z6012 u104 104),Z2427,Z2427⟩,⟨Z3563,Z7026,Z3563,Z3563⟩⟩,⟨⟨(R Z780 u12 12),Z4688,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1739,(R Z5378 u117 117),Z1739,Z1739⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6432 u104 104),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3758,Z7301,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4031 u12 12) u76 76),(R (R Z7760 u28 28) u104 104),Z88⟩,⟨(R u82 Z1119 82),(R (R Z4830 u12 12) u76 76),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u7 Z1987 7),(R Z5551 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3057 121),(R Z6769 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4311,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z4971 u93 93),Z1341,Z1341⟩,⟨(R u108 Z2282 108),(R Z5739 u117 117),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3372,(R Z6875 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z620,Z4506,Z620,Z620⟩,⟨(R Z1604 u79 79),Z5263,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2454,Z6092,Z2454,Z2454⟩,⟨Z3611,(R Z7080 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4738 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1759,(R Z5422 u93 93),Z1759,Z1759⟩,⟨Z2836,Z6512,Z2836,Z2836⟩,⟨Z3823,(R (R Z7446 u28 28) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4071,(R (R Z7801 u99 99) u116 116),(R Z189 u76 76)⟩,⟨(R u71 Z1165 71),(R (R Z4852 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z5588,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3198 126),(R Z6808 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4364,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R Z5032 u117 117),Z1386,Z1386⟩,⟨Z2330,(R Z5819 u117 117),Z2330,Z2330⟩,⟨Z3427,Z6898,Z3427,Z3427⟩⟩,⟨⟨Z680,Z4584,Z680,Z680⟩,⟨Z1644,Z5302,Z1644,Z1644⟩,⟨(R u121 Z2535 121),(R Z6216 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R (R Z7156 u99 99) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R (R Z4772 u12 12) u76 76),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6600,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,⟨Z3868,(R Z7589 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R (R Z7595 u28 28) u116 116),(R u1 Z5 1)⟩,⟨Z917,(R (R Z4777 u12 12) u76 76),Z917,Z917⟩,⟨Z1831,Z5458,Z1831,Z1831⟩,⟨(R u57 Z2939 57),(R Z6632 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4087,(R (R (R Z7825 u99 99) u104 104) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z4858 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z5604 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),(R Z6813 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4372 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5056,Z1391,Z1391⟩,⟨Z2342,(R Z5828 u117 117),Z2342,Z2342⟩,⟨Z3445,(R Z6922 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z689,Z4596,Z689,Z689⟩,⟨Z1652,(R Z5323 u117 117),Z1652,Z1652⟩,⟨(R Z2556 u117 117),Z6244,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3666,Z7175,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3992 u12 12) u76 76),Z7654,(R u65 Z25 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,(R Z5495 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2958 121),Z6718,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z292,(R Z4200 u93 93),Z292,Z292⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2171,(R Z5649 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3291 126),(R Z6839 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z473,(R Z4418 u93 93),Z473,Z473⟩,⟨(R (R Z1470 u30 30) u61 61),Z5211,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z5968,Z2402,Z2402⟩,⟨Z3501,Z6981,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4648,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5351,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z6324 u99 99),Z2657,Z2657⟩,⟨Z3733,Z7262,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4016 u12 12) u76 76),(R (R Z7739 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1959,(R Z5523 u93 93),Z1959,Z1959⟩,⟨(R u57 Z3029 57),(R Z6754 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4264,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u93 93),(R (R (R Z4900 u12 12) u76 76) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2222 108),(R Z5703 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3328,Z6857,Z3328,Z3328⟩⟩,⟨⟨(R Z518 u12 12),Z4464,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1566,Z5239,Z1566,Z1566⟩,⟨Z2433,Z6030,Z2433,Z2433⟩,⟨Z3572,Z7056,Z3572,Z3572⟩⟩,⟨⟨Z804,Z4708,Z804,Z804⟩,⟨Z1746,Z5396,Z1746,Z1746⟩,⟨(R u54 Z2729 54),Z6460,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3764,(R (R Z7360 u28 28) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4042 u12 12) u76 76),(R Z7769 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4836 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5561 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z6774 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),Z4319,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),Z4989,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5752,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3380,Z6885,Z3380,Z3380⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4523,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5273 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2481 108),(R Z6144 u99 99),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3618,(R Z7128 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4743 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R (R Z5427 u93 93) u117 117),Z1764,Z1764⟩,⟨Z2843,(R Z6548 u28 28),Z2843,Z2843⟩,⟨Z3837,(R Z7461 u99 99),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3915,(R Z7612 u99 99),(R u1 Z13 1)⟩,⟨Z943,(R (R Z4782 u12 12) u76 76),Z943,Z943⟩,⟨(R u108 Z1859 108),(R Z5469 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2946 57),(R Z6652 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4098,(R Z7840 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1196,(R (R Z4863 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z5620,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6819 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4386 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1422 84),Z5197,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2347,Z5837,Z2347,Z2347⟩,⟨Z3451,Z6929,Z3451,Z3451⟩⟩,⟨⟨Z695,Z4618,Z695,Z695⟩,⟨Z1656,(R Z5332 u93 93),Z1656,Z1656⟩,⟨(R (R Z2607 u116 116) u118 118),Z6260,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3691,Z7189,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7672 u99 99),(R u65 Z29 65)⟩,⟨(R u84 Z1013 84),(R (R Z4800 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1921 u117 117),(R Z5504 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2962 121),Z6725,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,Z4221,Z296,Z296⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z4884 u12 12) u76 76),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2187,(R Z5659 u117 117),Z2187,Z2187⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z485,Z4423,Z485,Z485⟩,⟨(R u126 Z1541 126),(R Z5218 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2408,Z5988,Z2408,Z2408⟩,⟨Z3517,(R (R Z6999 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),Z4668,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R Z5359 u117 117),Z1723,Z1723⟩,⟨(R (R Z2663 u99 99) u116 116),Z6404,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3741,(R Z7281 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4022 u12 12) u76 76),(R (R Z7746 u28 28) u116 116),(R u65 Z65 65)⟩,⟨Z1076,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z1076,Z1076⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5534 u93 93),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3033 57),Z6758,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4283,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R Z4933 u117 117),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2270 108),Z5715,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3341,(R Z6863 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4472,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1578,Z5249,Z1578,Z1578⟩,⟨Z2441,Z6052,Z2441,Z2441⟩,⟨Z3589,Z7062,Z3589,Z3589⟩⟩,⟨⟨(R Z808 u79 79),(R Z4719 u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1752,Z5407,Z1752,Z1752⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6476 u104 104),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3799,(R (R Z7381 u99 99) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4048 u12 12) u76 76),(R Z7779 u99 99),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z4841 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5571 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6783 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4334,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z5015,Z1372,Z1372⟩,⟨Z2310,Z5789,Z2310,Z2310⟩,⟨Z3386,Z6890,Z3386,Z3386⟩⟩,⟨⟨Z653,Z4546,Z653,Z653⟩,⟨Z1635,Z5286,Z1635,Z1635⟩,⟨(R u108 Z2499 108),Z6184,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3635,(R Z7134 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u82 Z897 82),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1787,Z5432,Z1787,Z1787⟩,⟨(R u120 Z2857 120),(R (R Z6564 u28 28) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3859,(R Z7477 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3975 u12 12) u76 76),(R Z7621 u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),(R (R Z4786 u12 12) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1885,Z5476,Z1885,Z1885⟩,⟨(R u121 Z2950 121),(R Z6680 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z268,(R Z4107 u117 117),Z268,Z268⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z4868 u12 12) u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),(R Z5628 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3254,Z6823,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R Z4396 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1429 84),Z5201,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2384 126),(R Z5853 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z6937,Z3458,Z3458⟩⟩,⟨⟨Z701,Z4624,Z701,Z701⟩,⟨(R u1 Z1663 1),Z5340,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6276 u104 104),Z2623,Z2623⟩,⟨Z3708,Z7224,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4002 u12 12) u76 76),(R Z7696 u28 28),(R u65 Z33 65)⟩,⟨Z1030,(R (R Z4806 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1925,(R Z5510 u93 93),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4246,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R (R Z4889 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,(R Z5668 u117 117),Z2204,Z2204⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6848,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4439,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1546 126),(R Z5227 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2420,(R Z6002 u99 99),Z2420,Z2420⟩,⟨Z3547,(R Z7016 u99 99),Z3547,Z3547⟩⟩,⟨⟨Z774,(R Z4679 u117 117),Z774,Z774⟩,⟨Z1734,(R Z5369 u117 117),Z1734,Z1734⟩,⟨Z2669,Z6420,Z2669,Z2669⟩,⟨Z3754,(R Z7297 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4027 u12 12) u76 76),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1105,(R (R Z4827 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5541 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),Z6764,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4300 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u82 Z1328 82),(R Z4962 u117 117),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u108 Z2276 108),Z5732,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3355,(R Z6868 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z602,Z4490,Z602,Z602⟩,⟨(R (R Z1600 u79 79) u93 93),Z5260,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2451 u79 79),(R Z6076 u99 99),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3595,Z7073,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4735 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1756,(R Z5419 u93 93),Z1756,Z1756⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6496 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3806,Z7425,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4060,(R Z7794 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z4848 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R Z5580 u93 93),Z2048,Z2048⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6790,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4352,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1379,Z5027,Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5807 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,(R Z6894 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4567,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1640,Z5298,Z1640,Z1640⟩,⟨(R u57 Z2512 57),Z6200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7147 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u84 (R u82 Z903 82) 84),(R (R Z4769 u12 12) u76 76),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,⟨Z2868,(R Z6584 u104 104),Z2868,Z2868⟩,⟨Z3863,Z7577,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3984 u12 12) u76 76),(R (R Z7645 u28 28) u99 99),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z4790 u12 12) u76 76),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1895,Z5488,Z1895,Z1895⟩,⟨(R u121 Z2954 121),Z6713,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z272,Z4119,Z272,Z272⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5639 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3258,Z6830,Z3258,Z3258⟩⟩,⟨⟨Z460,(R (R Z4407 u93 93) u117 117),Z460,Z460⟩,⟨(R Z1443 u76 76),Z5207,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2391 126),(R Z5871 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z6973,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z4636 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1675 1),Z5344,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,Z6300,Z2632,Z2632⟩,⟨Z3715,(R (R Z7252 u28 28) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4010 u12 12) u76 76),(R (R Z7734 u28 28) u99 99),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z4812 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1937,(R Z5514 u93 93),Z1937,Z1937⟩,⟨(R u57 Z3019 57),(R Z6746 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4254,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u44 44),(R Z5676 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,Z6853,Z3319,Z3319⟩⟩,⟨⟨Z493,Z4452,Z493,Z493⟩,⟨Z1557,Z5235,Z1557,Z1557⟩,⟨Z2428,Z6020,Z2428,Z2428⟩,⟨Z3564,Z7037,Z3564,Z3564⟩⟩,⟨⟨Z782,Z4690,Z782,Z782⟩,⟨Z1740,Z5381,Z1740,Z1740⟩,⟨(R (R Z2691 u20 20) u56 56),Z6440,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3759,(R Z7322 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4032 u12 12) u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z4831 u12 12) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1990 7),(R Z5552 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),Z6770,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4312,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,(R (R Z4975 u93 93) u117 117),Z1352,Z1352⟩,⟨(R u108 Z2285 108),Z5741,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3373,(R (R Z6876 u104 104) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z621,Z4508,Z621,Z621⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5264 u117 117),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2463,Z6100,Z2463,Z2463⟩,⟨Z3613,(R Z7097 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4739 u12 12) u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1760,(R Z5423 u93 93),Z1760,Z1760⟩,⟨Z2837,(R Z6516 u104 104),Z2837,Z2837⟩,⟨Z3824,(R (R Z7448 u28 28) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,Z4072,(R (R Z7810 u104 104) u116 116),Z194⟩,⟨(R u71 Z1167 71),(R (R Z4853 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),Z5589,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3199 126),Z6809,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4366,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1387,Z5034,Z1387,Z1387⟩,⟨Z2332,Z5821,Z2332,Z2332⟩,⟨Z3428,(R Z6899 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z681,Z4587,Z681,Z681⟩,⟨Z1646,(R Z5303 u117 117),Z1646,Z1646⟩,⟨(R u121 Z2541 121),Z6224,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R Z7158 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u82 Z908 82),(R (R Z4773 u12 12) u76 76),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1824,Z5444,Z1824,Z1824⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6604 u99 99),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3875,(R (R Z7590 u28 28) u99 99),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R Z7596 u28 28),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),(R (R Z4778 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,(R Z5460 u117 117),Z1834,Z1834⟩,⟨(R u57 Z2940 57),(R (R Z6636 u99 99) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4091,(R (R Z7830 u99 99) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z4859 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z5607,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6815,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4374 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,Z5193,Z1392,Z1392⟩,⟨Z2344,Z5831,Z2344,Z2344⟩,⟨Z3446,Z6923,Z3446,Z3446⟩⟩,⟨⟨Z690,Z4600,Z690,Z690⟩,⟨Z1653,Z5326,Z1653,Z1653⟩,⟨Z2560,Z6248,Z2560,Z2560⟩,⟨Z3670,(R Z7178 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3993 u12 12) u76 76) u93 93),Z7657,(R u65 Z26 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z4797 u12 12) u76 76),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1908,Z5498,Z1908,Z1908⟩,⟨(R u121 Z2959 121),Z6719,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,Z4204,Z293,Z293⟩,⟨(R u120 Z1223 120),(R (R Z4881 u12 12) u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2173 108),Z5652,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6840 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z476,(R Z4419 u93 93),Z476,Z476⟩,⟨(R (R Z1471 u30 30) u61 61),Z5212,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,Z5972,Z2403,Z2403⟩,⟨Z3503,(R Z6992 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z4651,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5354,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6328,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3735,(R Z7265 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4018 u12 12) u76 76),(R Z7740 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4819 u12 12) u76 76) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1968,(R Z5524 u93 93),Z1968,Z1968⟩,⟨(R u57 Z3030 57),Z6755,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4266,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,Z4922,Z1288,Z1288⟩,⟨(R u108 Z2225 108),Z5711,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3333,(R Z6858 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z519,Z4467,Z519,Z519⟩,⟨Z1568,Z5241,Z1568,Z1568⟩,⟨Z2435,Z6032,Z2435,Z2435⟩,⟨Z3574,(R Z7058 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4714 u117 117),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1749,Z5397,Z1749,Z1749⟩,⟨Z2735,Z6464,Z2735,Z2735⟩,⟨Z3789,(R Z7363 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4044 u12 12) u76 76),Z7773,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4837 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6776,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4320,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),Z4990,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5774,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3382,Z6886,Z3382,Z3382⟩⟩,⟨⟨(R Z650 u93 93),Z4524,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5279,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2486 108),(R Z6152 u104 104),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3619,(R (R Z7130 u28 28) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u84 (R u82 Z891 82) 84),(R (R Z4744 u12 12) u76 76),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1768,(R Z5429 u93 93),Z1768,Z1768⟩,⟨(R Z2848 u56 56),(R (R Z6552 u28 28) u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3840,(R Z7466 u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3939,(R (R Z7613 u99 99) u104 104),(R u1 Z14 1)⟩,⟨(R u84 Z947 84),(R (R Z4783 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5471,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u57 Z2947 57),(R Z6656 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,Z4099,(R Z7842 u116 116),Z247⟩,⟨(R Z1203 u20 20),(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z5624,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6820,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4387 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1424,Z5198,Z1424,Z1424⟩,⟨(R u126 Z2377 126),Z5838,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z6931,Z3452,Z3452⟩⟩,⟨⟨Z696,Z4619,Z696,Z696⟩,⟨Z1657,(R Z5334 u93 93),Z1657,Z1657⟩,⟨Z2613,Z6264,Z2613,Z2613⟩,⟨Z3692,(R Z7192 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3998 u12 12) u76 76),(R Z7676 u116 116),(R u65 Z30 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4802 u12 12) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1922 u117 117),(R Z5505 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2963 121),Z6728,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,Z4224,Z297,Z297⟩,⟨(R u120 Z1228 120),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2189,Z5661,Z2189,Z2189⟩,⟨(R u126 Z3302 126),(R Z6845 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z486,Z4425,Z486,Z486⟩,⟨(R u126 Z1542 126),Z5221,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2409,(R Z5992 u28 28),Z2409,Z2409⟩,⟨Z3519,(R Z7000 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z4671,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z5362,Z1724,Z1724⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6410 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3750,(R (R Z7285 u104 104) u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4023 u12 12) u76 76),(R (R Z7748 u28 28) u99 99),(R u65 Z66 65)⟩,⟨Z1079,(R (R (R Z4824 u12 12) u76 76) u93 93),Z1079,Z1079⟩,⟨(R Z1975 u118 118),(R Z5537 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3045 121),(R Z6759 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4284,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u82 Z1319 82),Z4944,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u108 Z2271 108),Z5719,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3351,(R (R Z6864 u99 99) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z543 u76 76),Z4473,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1586,Z5252,Z1586,Z1586⟩,⟨Z2444,Z6056,Z2444,Z2444⟩,⟨Z3591,Z7069,Z3591,Z3591⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4720 u117 117),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1753,Z5411,Z1753,Z1753⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6484,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3800,(R Z7413 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4054,(R (R Z7780 u99 99) u116 116),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z4843 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5573 u93 93) u117 117),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u108 Z3107 108),Z6785,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z365 71),Z4338,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,Z5016,Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5792 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,(R Z6891 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z654,Z4548,Z654,Z654⟩,⟨Z1637,(R Z5288 u117 117),Z1637,Z1637⟩,⟨(R Z2504 u104 104),Z6188,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3641,(R (R Z7135 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u82 Z899 82),(R (R Z4749 u12 12) u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1788,Z5434,Z1788,Z1788⟩,⟨(R u120 Z2858 120),Z6572,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3860,(R (R Z7481 u104 104) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3976 u12 12) u76 76),Z7622,(R u1 Z18 1)⟩,⟨Z961,(R (R Z4787 u12 12) u76 76),Z961,Z961⟩,⟨Z1888,Z5480,Z1888,Z1888⟩,⟨(R u121 Z2951 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z269,(R Z4108 u117 117),Z269,Z269⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z4869 u12 12) u76 76),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z5630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3255,(R Z6824 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z436,(R Z4399 u93 93),Z436,Z436⟩,⟨(R u84 Z1431 84),Z5202,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2386 126),(R Z5858 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R Z6939 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z702,Z4627,Z702,Z702⟩,⟨(R u1 Z1666 1),Z5341,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,Z6284,Z2625,Z2625⟩,⟨Z3710,(R Z7248 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4004 u12 12) u76 76),(R (R Z7713 u99 99) u104 104),(R u65 Z34 65)⟩,⟨Z1032,(R (R Z4807 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1928,(R Z5511 u93 93),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6741 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4248,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5671,Z2207,Z2207⟩,⟨(R u126 Z3306 126),(R Z6849 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4440,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1547 u93 93),(R Z5229 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2423,(R Z6004 u99 99),Z2423,Z2423⟩,⟨Z3550,Z7024,Z3550,Z3550⟩⟩,⟨⟨Z778,Z4686,Z778,Z778⟩,⟨Z1735,Z5372,Z1735,Z1735⟩,⟨Z2674,(R Z6424 u99 99),Z2674,Z2674⟩,⟨Z3756,Z7298,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4028 u12 12) u76 76),(R (R Z7753 u28 28) u99 99),(R u65 Z70 65)⟩,⟨(R u82 Z1108 82),(R (R Z4828 u12 12) u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1984 7),(R Z5543 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3055 121),Z6766,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4307,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u82 Z1331 82),Z4965,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u108 Z2279 108),(R Z5734 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3357,Z6871,Z3357,Z3357⟩⟩,⟨⟨Z609,Z4494,Z609,Z609⟩,⟨(R (R Z1602 u79 79) u93 93),Z5261,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R Z2452 u79 79),Z6080,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3596,(R Z7075 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4736 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1757,(R Z5420 u93 93),Z1757,Z1757⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6500,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3818,(R Z7442 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4062,Z7795,(R u84 Z183 84)⟩,⟨(R u71 Z1161 71),(R (R Z4849 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R (R Z5582 u93 93) u117 117),Z2052,Z2052⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6791 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,(R Z4354 u117 117),Z387,Z387⟩,⟨Z1381,Z5029,Z1381,Z1381⟩,⟨(R Z2321 u61 61),Z5810,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,Z6895,Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4575 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1642,(R Z5299 u117 117),Z1642,Z1642⟩,⟨(R u57 Z2518 57),(R Z6208 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7150 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1819,Z5438,Z1819,Z1819⟩,⟨(R Z2877 u117 117),Z6592,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3864,(R Z7578 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3986 u12 12) u76 76),(R (R Z7650 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z4792 u12 12) u76 76),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1897,Z5492,Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6714,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,Z4120,Z287,Z287⟩,⟨(R u120 Z1217 120),(R (R Z4875 u12 12) u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5642,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3259,(R Z6832 u99 99),Z3259,Z3259⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4408 u93 93) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1458,(R Z5208 u93 93),Z1458,Z1458⟩,⟨(R u126 Z2393 126),Z5956,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,(R Z6975 u99 99),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5345,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6304,Z2634,Z2634⟩,⟨Z3716,(R Z7254 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4011 u12 12) u76 76),(R Z7735 u28 28),(R u1 Z39 1)⟩,⟨Z1047,(R (R (R Z4813 u12 12) u76 76) u93 93),Z1047,Z1047⟩,⟨(R u54 Z1940 54),(R Z5515 u93 93),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3020 57),Z6748,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4258 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),(R (R Z4896 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),Z5678,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3320,(R Z6854 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z514 u12 12),(R Z4455 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1558,Z5236,Z1558,Z1558⟩,⟨Z2429,(R Z6022 u116 116),Z2429,Z2429⟩,⟨Z3566,Z7038,Z3566,Z3566⟩⟩,⟨⟨Z798,Z4691,Z798,Z798⟩,⟨Z1741,Z5389,Z1741,Z1741⟩,⟨(R (R Z2692 u20 20) u56 56),Z6448,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3760,Z7323,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4034 u12 12) u76 76) u117 117),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R (R Z4832 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z5558 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z6771,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4314 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,(R Z4977 u93 93),Z1355,Z1355⟩,⟨(R u108 Z2289 108),(R Z5743 u117 117),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3375,(R Z6881 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z625,Z4510,Z625,Z625⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6112,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3614,(R Z7102 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4740 u12 12) u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1761,(R Z5424 u93 93),Z1761,Z1761⟩,⟨Z2839,Z6524,Z2839,Z2839⟩,⟨Z3830,(R (R Z7451 u28 28) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4080,(R (R Z7821 u99 99) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4854 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z5597,Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z6810,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4367,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1388,(R Z5038 u117 117),Z1388,Z1388⟩,⟨Z2334,Z5822,Z2334,Z2334⟩,⟨Z3430,Z6900,Z3430,Z3430⟩⟩,⟨⟨Z683,Z4590,Z683,Z683⟩,⟨Z1649,(R Z5308 u117 117),Z1649,Z1649⟩,⟨(R u121 Z2542 121),(R Z6228 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R Z7164 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u82 Z909 82),(R (R Z4774 u12 12) u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1825,Z5445,Z1825,Z1825⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6612 u104 104),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,⟨Z3880,(R Z7591 u28 28),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32403 ok32403)
