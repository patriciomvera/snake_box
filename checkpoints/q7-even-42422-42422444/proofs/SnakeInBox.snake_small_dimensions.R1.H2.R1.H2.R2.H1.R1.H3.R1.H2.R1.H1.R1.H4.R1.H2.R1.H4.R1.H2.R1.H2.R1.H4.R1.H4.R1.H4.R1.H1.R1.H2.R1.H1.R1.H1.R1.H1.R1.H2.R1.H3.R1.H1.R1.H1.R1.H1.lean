import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s39439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 7231889365801174908940) (lf 90117)) (node (lf 15235063971) (lf 131950724448368) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 8633895980591412068404) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 8053882952) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 221195) (lf 3473785) (lf 6272640665065582018582) (lf 221195)) (node (lf 792726454291169416) (lf 864776898415689756) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495237412451287052) (lf 8855473082258443518004) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735783) (lf 1080987063925211232) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 8053424139) (lf 1044946174962384928) (lf 10134659219)) (node (lf 132503030800529) (lf 837761894499958824) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916691) (lf 1035927976699265078) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 127556503167044) (lf 991349) (lf 991349))) (node (node (lf 18143888236565) (lf 105562176946240) (lf 936856480001851454) (lf 18143888236565)) (node (lf 532521) (lf 864793387331960876) (lf 532521) (lf 532521)) (node (lf 53332690001951) (lf 954868679756546112) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 127552476135432) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3424597) (lf 1044942875085275148) (lf 1204359)) (node (lf 99517145063557) (lf 954848888547016732) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284410613892) (lf 7527136372163099492404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132506789404841) (lf 9371909871923351961676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7526974222789667537028) (lf 3506559) (lf 127553415659542) (lf 7526974222789667537028)) (node (lf 1053944579064422538) (lf 954848890963263516) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 8486340043499488362550) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 9372026982006338224234) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801187861) (lf 1053941275965161483) (lf 7674728330355460833316) (lf 46732801187861)) (node (lf 12550856883) (lf 1053934678895558696) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109332) (lf 7822284280641524072506) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986667575) (lf 7674476113383164837896) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321998758028) (lf 128652189450312) (lf 1044949475913236548) (lf 86321998758028)) (node (lf 12550750362) (lf 1008911876090232876) (lf 12550750362) (lf 12550750362)) (node (lf 17114587351) (lf 954868682172563520) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 5903624713299868942348) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 693635710636474388) (lf 4630683653)) (node (lf 127004935774371) (lf 810733701544968220) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035945575865442438) (lf 98964100153396) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407546245291) (lf 8634085149367948017748) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302667) (lf 85771236081692) (lf 1044923084815204378) (lf 1302667)) (node (lf 1433647) (lf 1144000075715772444) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 963870381587365942) (lf 14966972619) (lf 14966972619)) (node (lf 132507057660081) (lf 720652914447876108) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838725143) (lf 918834388602028086) (lf 7674728331454972461094) (lf 5838725143)) (node (lf 134152566751380) (lf 92367030616104) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441649815) (lf 1080966172667084858) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 1044917586049024008) (lf 2089087) (lf 2089087))) (node (node (lf 10671579287) (lf 1035944469373550603) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 139646433034284) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 1053947873974894656) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178801) (lf 6272568601973985820684) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3342703) (lf 972885281584218132) (lf 1122439)) (node (lf 26940786663433) (lf 7084387479601361141788) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980291) (lf 8265105214304626065460) (lf 13758980291) (lf 13758980291)) (node (lf 62129856929895) (lf 1144030862041350228) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288604689) (lf 100064886702124) (lf 1044925284241145888) (lf 3288604689)) (node (lf 16040452263) (lf 7822230227550390878248) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595533) (lf 954863183272247350) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 118757323087894) (lf 811091) (lf 811091))) (node (node (lf 270357) (lf 1144014370239397942) (lf 8781532978078582079530) (lf 270357)) (node (lf 4362526773) (lf 1053941275965161516) (lf 4362526773) (lf 4362526773)) (node (lf 123159866687700) (lf 1008908577824047162) (lf 123159866687700) (lf 123159866687700)) (node (lf 3252619) (lf 7453232278088559411208) (lf 3252619) (lf 3252619))) (node (node (lf 123705863938193) (lf 128649974808587) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581216) (lf 8053882924) (lf 1581216) (lf 1581216)) (node (lf 15772442787) (lf 1035944469373550664) (lf 15772442787) (lf 15772442787)) (node (lf 3162431) (lf 972865489837752332) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 972870987395973132) (lf 286731)) (node (lf 12013887651) (lf 6715371533333206204444) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 7084387492795500675124) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 126451891093576) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 3375485) (lf 1044926383081701398) (lf 1269899)) (node (lf 1044931881915957384) (lf 1008892084880998428) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886871749) (lf 1053941276905127988) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735727) (lf 126451891093604) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403111059) (lf 837768496066019380) (lf 7231871364596804927524) (lf 10403111059)) (node (lf 1080961229026295952) (lf 7527136365566029725736) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728707) (lf 1144014369366769718) (lf 1728707) (lf 1728707)) (node (lf 2007253) (lf 118761215451216) (lf 2007253) (lf 2007253))) (node (node (lf 10477894764999764770828) (lf 1144019867797536832) (lf 936857579513495614) (lf 10477894764999764770828)) (node (lf 11511308769138041061416) (lf 963872580610506796) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 12913288357932668928030) (lf 1035933474257174592) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326223) (lf 972885280778911752) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3408215) (lf 8191264172823892541452) (lf 1597579)) (node (lf 98967120789636) (lf 1035913683047645212) (lf 98967120789636) (lf 98967120789636)) (node (lf 98530627489893313900199942) (lf 864790091213045812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638249640) (lf 1080976068271964236) (lf 15638249640) (lf 15638249640))) (node (node (lf 139275) (lf 9329115143) (lf 7674728322658879438870) (lf 139275)) (node (lf 33538393350187) (lf 8486511165991677591580) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 864791188845625398) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713616) (lf 134701181263908) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516339626117) (lf 98964099989511) (lf 765703200279183398) (lf 99516339626117)) (node (lf 12550824083) (lf 7822338313941447966760) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 8486367067296275890234) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 5903624711100845686792) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846487) (lf 9060679752) (lf 972891882009526342) (lf 2214846487)) (node (lf 4094124085) (lf 1080969471201902636) (lf 4094124085) (lf 4094124085)) (node (lf 140202699579599) (lf 963875881427320896) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 1044923084412551188) (lf 13221568645)) (node (lf 127005338427555) (lf 810733702887145500) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120453641) (lf 918833286741590068) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 1080980466318475348) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 92363808899083) (lf 6494019610548032061466) (lf 1695879)) (node (lf 7449485359) (lf 864783491727196200) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1053942375476953142) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919390896) (lf 738671711003901972) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118209782210711) (lf 1008906381149601846) (lf 127557845696550) (lf 118209782210711)) (node (lf 4228309031) (lf 1080956277599633448) (lf 4228309031) (lf 4228309031)) (node (lf 118211661586583) (lf 918836585276473402) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902398014) (lf 7231844327605877866504) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1318945) (lf 116557561659476) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608856891438) (lf 112158239719468) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1013431976446263456) (lf 954875276826345544) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309873) (lf 7674521151578461880332) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3457393) (lf 972891878654083092) (lf 1122313)) (node (lf 2751766537) (lf 837755299309240348) (lf 2751766537) (lf 2751766537)) (node (lf 129206509461699) (lf 1008905279289163828) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574823) (lf 117655798054998) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 9060286508) (lf 1044928582776078368) (lf 10805715085)) (node (lf 62126769446957) (lf 8855247895680004816936) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 8265105215404137693238) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 936833393143447578) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 954865381221548043) (lf 1071984266072408106) (lf 1269787)) (node (lf 4362526761) (lf 837769590141796396) (lf 4362526761) (lf 4362526761)) (node (lf 15034163412) (lf 1080966172667314234) (lf 15034163412) (lf 15034163412)) (node (lf 3482023) (lf 7453250292487068925960) (lf 3482023) (lf 3482023))) (node (node (lf 1008894837821505680) (lf 8053882891) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 1144042956669141036) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245797105700) (lf 1144030862041055304) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3350935) (lf 6493992581253686394892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 7453277316283856453644) (lf 548899)) (node (lf 55528357404707) (lf 8264898035527627112476) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042086981) (lf 8264979113515059462196) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1144042956669141064) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 3473789) (lf 972870988067061782) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 85769960620060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 1144013269855305780) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 1144042956669141092) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161240211) (lf 918833285130780683) (lf 7674611236765148987428) (lf 14161240211)) (node (lf 1466419) (lf 864783494143279144) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304900) (lf 8855491097756464660534) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121147495) (lf 127558247997534) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478020867438799912972) (lf 123151745351691) (lf 118761215098942) (lf 10478020867438799912972)) (node (lf 34638576050203) (lf 1053944574500093996) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114603743) (lf 7822338327135587500096) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 7674755336560062316552) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 1071984264059142156) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1144000075715149852) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 9371810779537410097204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 1035940072535146572) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 810733704162213916) (lf 972886381230080022) (lf 647179)) (node (lf 33538124898317) (lf 9371954881531346681884) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989319) (lf 864791190724673590) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107241) (lf 675614719150833672) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 810733704834072708) (lf 1144013269854748679) (lf 1044931881713664038) (lf 810733704834072708)) (node (lf 3557187605) (lf 8855355982071061905448) (lf 3557187605) (lf 3557187605)) (node (lf 12618104422856248672326) (lf 9371810782835944980538) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716307161204) (lf 1044916486537379848) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 4228112411) (lf 139646433034251) (lf 1071984267951456326) (lf 4228112411)) (node (lf 4362575917) (lf 116553870278700) (lf 4362575917) (lf 4362575917)) (node (lf 53332689952801) (lf 1008911877701107776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 7453151215494289850380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 7453223277486374420500) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 819740898920677404) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477224663142154248) (lf 9371864822732938641460) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1071986469458493610) (lf 8855473099850629562452) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7600842271574581133446) (lf 92368305684520) (lf 7674611231267590848538) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1053934678895329320) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 7822338321638029361206) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007733) (lf 1103490770289606676) (lf 1007733) (lf 1007733))) (node (node (lf 963870386419851398) (lf 1035927976698888203) (lf 882798990016888874) (lf 963870386419851398)) (node (lf 100617327796375) (lf 864790088797028396) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 9371864826031473524794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114775790) (lf 1044923083607244808) (lf 17114775790) (lf 17114775790))) (node (node (lf 53328528777233) (lf 117656804851798) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581121) (lf 116556286296108) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1035940071326974024) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 6272586616372495335436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 756683911430455428) (lf 3391859) (lf 7231844335302459260950) (lf 756683911430455428)) (node (lf 128104447402149) (lf 7527136358968959959068) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1008905280631341108) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 1053959968602800214) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 116553870049291) (lf 936836688792502304) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 819747495990444072) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609906966672) (lf 8855401025763917086774) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023651) (lf 127554087247904) (lf 2023651) (lf 2023651))) (node (node (lf 10671595675) (lf 1144016568389681163) (lf 7674728336952530599984) (lf 10671595675)) (node (lf 8120623145) (lf 954863182198259756) (lf 8120623145) (lf 8120623145)) (node (lf 14899888330) (lf 1035930176930496570) (lf 14899888330) (lf 14899888330)) (node (lf 3227913) (lf 7453277314084833198088) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453062800) (lf 1080990361923141643) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13356277955) (lf 7084369478396991160372) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1053959967663112264) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 7674584201973245181964) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 909804095509348364) (lf 1204357)) (node (lf 55528894341157) (lf 837755296490553372) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561924366530) (lf 8855274923874838855732) (lf 116561924366530) (lf 116561924366530)) (node (lf 8781695141208057757862) (lf 954875277900152908) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 86321394720901) (lf 3383707) (lf 891795194289569814) (lf 86321394720901)) (node (lf 129205167055019) (lf 918820093944234012) (lf 129205167055019) (lf 129205167055019)) (node (lf 936861435992506508) (lf 7822257256844736544822) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372026984762366017742) (lf 1053968764695822438) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3556941843) (lf 98965375451188) (lf 7453277329477995986980) (lf 3556941843)) (node (lf 12282405043) (lf 954855485617012776) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 9372026953419035902006) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800663) (lf 6272523563778688778248) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223348365) (lf 126452897726536) (lf 130857453862974) (lf 88521223348365)) (node (lf 94905178115550791936065562) (lf 105557948629036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025162911) (lf 918839885153534016) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473693) (lf 127557845450760) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 7674521155976508391444) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 810733699665920028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 98962757976116) (lf 127008023109831) (lf 127008023109831)) (node (lf 13355992209000575352874) (lf 1080976068808933452) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1187975) (lf 1008892087766876188) (lf 1044949472826228758) (lf 1187975)) (node (lf 11068316686594672508964) (lf 1144000075715608604) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027448519) (lf 864791192066850870) (lf 14027448519) (lf 14027448519)) (node (lf 132507192074417) (lf 675616918174089228) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230220957683957892) (lf 864791193073483830) (lf 118758396379174) (lf 7822230220957683957892)) (node (lf 33538661720085) (lf 954855488033030184) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 1008908577555415098) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007677) (lf 7231799291609604079624) (lf 1007677) (lf 1007677))) (node (node (lf 6375858207) (lf 112159246712908) (lf 1071984268622544976) (lf 6375858207)) (node (lf 4094009373) (lf 126450682888236) (lf 4094009373) (lf 4094009373)) (node (lf 193520556703776) (lf 105561170149440) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440941) (lf 1044916486805815308) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3539307) (lf 7453250299084138692628) (lf 73735)) (node (lf 26940786663461) (lf 8486322014807327686684) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328513094792527882) (lf 8634031088580233429044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726093) (lf 1053958869091172436) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288473613) (lf 98959536521227) (lf 127557845598234) (lf 3288473613)) (node (lf 11879702695) (lf 6862999535715749363752) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 8486421108292781178934) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 134705744871444) (lf 974899) (lf 974899))) (node (node (lf 2214780937) (lf 100063611633671) (lf 7305793452179133595690) (lf 2214780937)) (node (lf 135252212596886) (lf 963869282075574316) (lf 135252212596886) (lf 135252212596886)) (node (lf 9076798002144061472918) (lf 8855392020763685584954) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 1044925282630533128) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910173) (lf 1035951066443415563) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362477601) (lf 123153356161068) (lf 4362477601) (lf 4362477601)) (node (lf 15772475619) (lf 1144026463994478664) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 8781343810401557757964) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92368641532038) (lf 3375481) (lf 6272631657866327261206) (lf 92368641532038)) (node (lf 97318121808009) (lf 864776897073512476) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 1080962874132430900) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 1144037459110953056) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027202705) (lf 126450682658827) (lf 1044942876427452448) (lf 14027202705)) (node (lf 132503030849705) (lf 8633895973994342301736) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 8486511180285328752694) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 909820591472197674) (lf 1859763) (lf 1859763))) (node (node (lf 12550660251) (lf 105562445217856) (lf 127557845778480) (lf 12550660251)) (node (lf 8120705077) (lf 1035927976698888236) (lf 8120705077) (lf 8120705077)) (node (lf 122059885199514) (lf 9371999934020294885434) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244301) (lf 882780298319216648) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 1080992562758418538) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 7896026217641687826484) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 123153356161096) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 8781388846397831544844) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 7305676342096147333132) (lf 286725)) (node (lf 11476983971) (lf 139647305891960) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8855256909476329340980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 139646433263688) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 352267) (lf 3506553) (lf 7305658333195195957270) (lf 352267)) (node (lf 1044931881915957412) (lf 918820090991411228) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1495239061920055308) (lf 1035926878395613236) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058063) (lf 1144037459111116896) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 9329115180) (lf 1044949473497317408) (lf 10403094675)) (node (lf 132504104607889) (lf 8633913988392851816488) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761491) (lf 1053942375477182518) (lf 1761491) (lf 1761491)) (node (lf 958565) (lf 118760544362566) (lf 958565) (lf 958565))) (node (node (lf 18143888236557) (lf 105561169854475) (lf 118760409694270) (lf 18143888236557)) (node (lf 8120705065) (lf 102259413696556) (lf 8120705065) (lf 8120705065)) (node (lf 69825498701903) (lf 963875879145504832) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 1071931485487349768) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3473749) (lf 7453376395475658784780) (lf 1597575)) (node (lf 98967322140834) (lf 963856087935975452) (lf 98967322140834) (lf 98967322140834)) (node (lf 116561924366468) (lf 7822284277342989189172) (lf 116561924366468) (lf 116561924366468)) (node (lf 16108036326) (lf 1008918474770874444) (lf 16108036326) (lf 16108036326))) (node (node (lf 918813498284261508) (lf 100064618266635) (lf 1071939182068744214) (lf 918813498284261508)) (node (lf 1053944578863022218) (lf 9371900838335818137628) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465227) (lf 8633913996089433210934) (lf 5436465227) (lf 5436465227)) (node (lf 9372022478413690945710) (lf 1144042956669255786) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516339626131) (lf 1053941278180196404) (lf 1044949473765752868) (lf 99516339626131)) (node (lf 12282388643) (lf 1080956277062434856) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 7896071256936496496698) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 972854494452875272) (lf 17114783975) (lf 17114783975))) (node (node (lf 87971467526284) (lf 131950455947336) (lf 999917877686157380) (lf 87971467526284)) (node (lf 102816283967642) (lf 105559827677228) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967038111) (lf 9371900858127027437632) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 1044919785877618708) (lf 9463472261)) (node (lf 100617059377319) (lf 8486313007608072929308) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 1144013269854912564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307900137643) (lf 1008922872817385556) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433739) (lf 1144000075715018763) (lf 6272631660065350516762) (lf 1433739)) (node (lf 3288719403) (lf 810740295393443880) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1008906378532159542) (lf 16040714443) (lf 16040714443)) (node (lf 132506789224625) (lf 909804098797781004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5838921751) (lf 954863185621057590) (lf 7674737338654227218470) (lf 5838921751)) (node (lf 1098977826827436180) (lf 1144006672785375272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 102262635036730) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826438225983) (lf 6272586614173472079880) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579355) (lf 1053958868151468043) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956063) (lf 954875276826345516) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709958062288) (lf 9371999937318829768768) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211569) (lf 6493929530858903093260) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3375473) (lf 972886381095862292) (lf 1237127)) (node (lf 2751782921) (lf 837755297430192156) (lf 2751782921) (lf 2751782921)) (node (lf 129206375243971) (lf 8634040095779488186420) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574827) (lf 1008923972329013334) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5436088337) (lf 102258474057739) (lf 7453232291282698944544) (lf 5436088337)) (node (lf 1450033) (lf 8264952085320225423400) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 8486457137089800208438) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 127553416159254) (lf 811059) (lf 811059))) (node (node (lf 172041) (lf 864793387331960843) (lf 7674755355251759988778) (lf 172041)) (node (lf 3691421737) (lf 1080962874132037676) (lf 3691421737) (lf 3691421737)) (node (lf 123159866687700) (lf 8634085135074296856634) (lf 123159866687700) (lf 123159866687700)) (node (lf 3318163) (lf 7674593206973476683784) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 131948912345099) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953452704) (lf 139646433263660) (lf 12953452704) (lf 12953452704)) (node (lf 1053968771877191842) (lf 1053958868151468104) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3244351) (lf 1044923083875680268) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 8191120057635816423436) (lf 548875)) (node (lf 15235113123) (lf 6862945485923151052828) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 837768491569725492) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 1144040757645852744) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 3391869) (lf 8781397859094644441110) (lf 1400971)) (node (lf 1044931881915941000) (lf 85768618442780) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 112713566560397) (lf 9371999930721760002100) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485287) (lf 1144040757645852772) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013723795) (lf 864790093830291508) (lf 1044926384021225508) (lf 12013723795)) (node (lf 1080969475564880016) (lf 7822284270745919422504) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1728659) (lf 8634112154473037873206) (lf 1728659) (lf 1728659)) (node (lf 2007221) (lf 127557308473424) (lf 2007221) (lf 2007221))) (node (node (lf 10478020867438799962132) (lf 116557561364552) (lf 1071965570347876414) (lf 10478020867438799962132)) (node (lf 1531963) (lf 1008908577555300396) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 1053947873035092032) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227927) (lf 1044942874816839688) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3277151) (lf 1044946173620207628) (lf 1335443)) (node (lf 98967322140804) (lf 1053928081825562652) (lf 98967322140804) (lf 98967322140804)) (node (lf 98531217785703672605851654) (lf 8633941016587685855284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957033582760) (lf 112158239916108) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 647185) (lf 85764859985927) (lf 972885281718435862) (lf 647185)) (node (lf 26941055131661) (lf 8634085118581622439964) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 7527136373262611120182) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 134701583917098) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117108525670533) (lf 98965107179572) (lf 7231889380094826070054) (lf 117108525670533)) (node (lf 6863008549520194945170) (lf 8265060171711282511912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641470535) (lf 8633941019886220738618) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781943) (lf 666607515802435592) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228128799) (lf 8053653515) (lf 1044949476047454278) (lf 4228128799)) (node (lf 4094124077) (lf 105561169854508) (lf 4094124077) (lf 4094124077)) (node (lf 140202699579551) (lf 9371909865326282195008) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326247) (lf 666609714825691148) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 6125057704176870785044) (lf 10000375941)) (node (lf 127005875298467) (lf 9371756723147742019612) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 8633995059783214399540) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 116556286427220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 92368305455144) (lf 7231889373497756303386) (lf 1433759)) (node (lf 3154468903) (lf 92363808931880) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1080963973643829302) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 1103473178103300116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 819742003734659206) (lf 100064618643510) (lf 1071984265803972646) (lf 819742003734659206)) (node (lf 4228309015) (lf 1144006672785539112) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068487) (lf 8633995063081749282874) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093884496544365527102) (lf 7305631303900850290696) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6509830175) (lf 1144030862041055243) (lf 6509830175) (lf 6509830175)) (node (lf 96114251527134608856825886) (lf 1144026463994478636) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709555343520) (lf 963882476215304264) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391797) (lf 972859992279531532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899282953) (lf 3482023) (lf 1044949472692011028) (lf 4899282953)) (node (lf 3288670217) (lf 8633913981795782049820) (lf 3288670217) (lf 3288670217)) (node (lf 15772278987) (lf 8486511179185817124916) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574799) (lf 1144031961552814166) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456909) (lf 4832198667) (lf 972874287273082912) (lf 11879456909)) (node (lf 62126769446953) (lf 810740299956912168) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670284) (lf 963870382527004726) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007267) (lf 118757994176544) (lf 2007267) (lf 2007267))) (node (node (lf 10404098780955983101962) (lf 102261292744715) (lf 882802288551772208) (lf 10404098780955983101962)) (node (lf 532535) (lf 864791188308672556) (lf 532535) (lf 532535)) (node (lf 14967005339) (lf 102262635266106) (lf 14967005339) (lf 14967005339)) (node (lf 3514795) (lf 1044928581165465608) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079196) (lf 9329115236) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033730115) (lf 131949449314348) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 1008923970718318664) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522881) (lf 738667308863750156) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 972874285930905612) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 756690507358601244) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 837768493448773684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 131949449314376) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 1044928582104989718) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 1144000075715379228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 7084387493895012302902) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 131949449314404) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 963869285632622644) (lf 972870989006585892) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 864783495485456424) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304852) (lf 1053942376416755766) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8121147479) (lf 130857453920366) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397525) (lf 9060515912) (lf 1071971067906097214) (lf 88521223397525)) (node (lf 94905178124558541550665770) (lf 1080966172666970156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321375) (lf 7896125303430559924288) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 1044946173351772168) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3473761) (lf 5903633724897170210836) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 6715425576528734748700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 918833285130944564) (lf 118211393151171) (lf 118211393151171)) (node (lf 58830516477995) (lf 9371981929517390020684) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 819740903148535836) (lf 1044943975268007958) (lf 647199)) (node (lf 33538393350181) (lf 1035913683048103964) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731143) (lf 8486367065097252634678) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107217) (lf 666609718516678668) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954848892909928580) (lf 1144013269854748683) (lf 882796790993633318) (lf 954848892909928580)) (node (lf 33538661834789) (lf 918826691014000680) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672278) (lf 918836583665827898) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040507) (lf 5903633718300100444168) (lf 1040507) (lf 1040507))) (node (node (lf 6375596059) (lf 139647305891912) (lf 1044949476315889738) (lf 6375596059)) (node (lf 4362575901) (lf 117653516124204) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818512) (lf 1035933474257403968) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309867) (lf 7674512144379207122956) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 972867689397911572) (lf 13221666949)) (node (lf 8486322024707362447494) (lf 7527091322972686172188) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663051) (lf 8265096207105371308084) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 1035944470581657684) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187857) (lf 1053934681110429736) (lf 882790193923866650) (lf 1187857)) (node (lf 7449468967) (lf 92367030157352) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 7896125297933001785398) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007735) (lf 134704671129620) (lf 1007735) (lf 1007735))) (node (node (lf 7896026205551422750854) (lf 1053942377423388726) (lf 118758664814634) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 98960878764076) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 8265096210403906191418) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114775774) (lf 6272631650169745866760) (lf 17114775774) (lf 17114775774))) (node (node (lf 53330676293661) (lf 123154362826848) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592305) (lf 1144030862041055276) (lf 4362592305) (lf 4362592305)) (node (lf 6778806339) (lf 1053954470104891464) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 693631312589963276) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79174032212100) (lf 3473779) (lf 7674566193072293806102) (lf 79174032212100)) (node (lf 97318121824393) (lf 7822284264148849655836) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 9371954894725486215220) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567638062) (lf 1144031961552978006) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14026940553) (lf 117657073008684) (lf 118757993725984) (lf 14026940553)) (node (lf 91882494649641645491191824) (lf 7527091329569755938856) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898670224) (lf 963870383869182006) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023635) (lf 134704671260708) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 105557948629003) (lf 7674737344151785357360) (lf 102814874558611)) (node (lf 991287) (lf 963870381587218476) (lf 991287) (lf 991287)) (node (lf 14899888282) (lf 9371981919621785370682) (lf 14899888282) (lf 14899888282)) (node (lf 3293449) (lf 7674638242969750470664) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 126451891093515) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 819754093060210740) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 1080981565829988424) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211591) (lf 972867688861040652) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 127552744570892) (lf 1335429)) (node (lf 55528357404677) (lf 864776894657429532) (lf 55528357404677) (lf 55528357404677)) (node (lf 954875284410613892) (lf 837768494790950964) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076843046387410583718) (lf 8634031101774372962380) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112710479126669) (lf 3408255) (lf 909809593067487254) (lf 112710479126669)) (node (lf 129205167022243) (lf 954848889621086236) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027697804) (lf 7896044233139708969014) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9372026984762366017710) (lf 1080990362460094566) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3557007381) (lf 1035926877187244043) (lf 7674638258362913259556) (lf 3557007381)) (node (lf 12550840499) (lf 963862685005971496) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 1144014369366933558) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 6493884492663606050824) (lf 8523800631) (lf 8523800631))) (node (node (lf 720662262378037388) (lf 126450682888203) (lf 972886384317087812) (lf 720662262378037388)) (node (lf 102816351084699) (lf 918839882200645676) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862863) (lf 9371864829330008408128) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490077) (lf 1071984263790706696) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 972859992816402452) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 7527082315773431414812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963883583311200390) (lf 1035926877187407924) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13355992207350703931434) (lf 1144026463994839116) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1302673) (lf 85768618082315) (lf 127557845565462) (lf 1302673)) (node (lf 11068316686594672508940) (lf 1053928082765594652) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966989007) (lf 9371810780636921724982) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 693631316683603980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087519248516) (lf 864791193341919286) (lf 127554489401382) (lf 954862087519248516)) (node (lf 93091568025196665124454420) (lf 963862687287787560) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653084887) (lf 102261292859450) (lf 135804653084887) (lf 135804653084887)) (node (lf 208915397509180) (lf 7305586267904576503816) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 10805829787) (lf 112159515148364) (lf 130857454731374) (lf 10805829787)) (node (lf 35738356244535) (lf 128649974579244) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179345) (lf 1144019866924908608) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 8781316788803793485836) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3260783) (lf 972870987932844052) (lf 188423)) (node (lf 2751782949) (lf 8633895967397272535068) (lf 2751782949) (lf 2751782949)) (node (lf 113813212455107) (lf 8855392017465150701620) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177933) (lf 9371999948313946046548) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 98965375057964) (lf 1071984264998666266) (lf 5435957261)) (node (lf 16040468655) (lf 7084360464600666636328) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 8633995060882726027318) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007715) (lf 127553281941524) (lf 1007715) (lf 1007715))) (node (node (lf 270359) (lf 100064618807350) (lf 7453367404769078444074) (lf 270359)) (node (lf 1107986125593821334) (lf 1008905279020367916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 954865383637680186) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 747672309095251976) (lf 3187075) (lf 3187075))) (node (node (lf 123705863954589) (lf 123154362990688) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806208975238779502624) (lf 126450683117612) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504007363) (lf 963886874261880904) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 6272613637970259607564) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92368641532036) (lf 3408249) (lf 6493992586751244533782) (lf 92368641532036)) (node (lf 128104984289445) (lf 8486367050803601473564) (lf 128104984289445) (lf 128104984289445)) (node (lf 1495239061920104516) (lf 98964100382772) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735787) (lf 1035951067651424352) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 128649974349835) (lf 972886381901168672) (lf 1204243)) (node (lf 132504104607919) (lf 819747499211669544) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 8634085132875273601078) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 134704671309866) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 1035933474257109003) (lf 1071984266475061296) (lf 12550627475)) (node (lf 434217) (lf 1053942375476805676) (lf 434217) (lf 434217)) (node (lf 1826911) (lf 1080966173204283450) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 891787497708175368) (lf 3293453) (lf 3293453))) (node (node (lf 11208532131) (lf 128652189565034) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 8264961099116549947444) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 126450683117640) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408201) (lf 6272640659568023879692) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 7453250294686092181516) (lf 548869)) (node (lf 12013854883) (lf 756690502258327580) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 819754096281436212) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 1053968763756265544) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 614411) (lf 3187075) (lf 7453232285785140805654) (lf 614411)) (node (lf 8560081976655523119240) (lf 954848888547246108) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724082885) (lf 9371981916323250487348) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058031) (lf 1053968763756265572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 139646432804875) (lf 127557845647392) (lf 12013707411)) (node (lf 864788446912512144) (lf 837761897721184296) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430134467) (lf 1080963973644058678) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 127556637384774) (lf 958549) (lf 958549))) (node (node (lf 15944730714125) (lf 105562445381696) (lf 127556502716478) (lf 15944730714125)) (node (lf 991297) (lf 918836583665713196) (lf 991297) (lf 991297)) (node (lf 69825498701855) (lf 1008911876090298432) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 7453367386077380771848) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3490133) (lf 7674755338759085572108) (lf 1204363)) (node (lf 92370051022980) (lf 1008892084880769052) (lf 92370051022980) (lf 92370051022980)) (node (lf 1630279) (lf 7896071253637961613364) (lf 1630279) (lf 1630279)) (node (lf 131957033582760) (lf 1035940071327170636) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 918820095555379338) (lf 9060286475) (lf 7305793441184017317910) (lf 918820095555379338)) (node (lf 8633913991695749628042) (lf 963856090218020892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 837769594302578742) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 1144046255204139120) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 1080962874132037639) (lf 127557845680164) (lf 117108525670547)) (node (lf 12282388627) (lf 92367030386728) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 8265006138411358617658) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783959) (lf 1044912088490803208) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302559) (lf 131948912115723) (lf 127557845942340) (lf 1302559)) (node (lf 102816283967642) (lf 1035933474257109036) (lf 102816283967642) (lf 102816283967642)) (node (lf 17114587343) (lf 963875880085143616) (lf 17114587343) (lf 17114587343)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 720657308400746516) (lf 10000343173)) (node (lf 127005338443943) (lf 8633886960198017777692) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 7822338320538517733428) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 1035944469373681748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 92361929850891) (lf 7453223280784909303834) (lf 1695883)) (node (lf 3288719399) (lf 819747494782402600) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 100062269603894) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919587536) (lf 127552745070604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84023517546408279781031942) (lf 954863185889493046) (lf 1044946175365038118) (lf 84023517546408279781031942)) (node (lf 134152566636692) (lf 1035920281325846568) (lf 134152566636692) (lf 134152566636692)) (node (lf 122609976631495) (lf 1144016568389795898) (lf 122609976631495) (lf 122609976631495)) (node (lf 14093884496544902529118) (lf 1044919785072312328) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966579351) (lf 116557293224020) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705591) (lf 1035940071326973996) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958062240) (lf 1080969471739166784) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244337) (lf 7231799293808627335180) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3408241) (lf 1044943975133790228) (lf 1368199)) (node (lf 3288670245) (lf 7822257242551085383708) (lf 3288670245) (lf 3288670245)) (node (lf 15772262603) (lf 963869284357554228) (lf 15772262603) (lf 15772262603)) (node (lf 62129856929871) (lf 1035945568885309526) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436219409) (lf 102263909990444) (lf 1044926383752790048) (lf 5436219409)) (node (lf 35737416605737) (lf 810740298614734888) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 954863184614424630) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 765696607303057434) (lf 679987) (lf 679987))) (node (node (lf 270345) (lf 102263910105146) (lf 8191264189316566958122) (lf 270345)) (node (lf 450613) (lf 98964099989548) (lf 450613) (lf 450613)) (node (lf 14564376788) (lf 1035930175722520634) (lf 14564376788) (lf 14564376788)) (node (lf 3350935) (lf 1044926382142177288) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 8053882887) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953452704) (lf 126451891093548) (lf 12953452704) (lf 12953452704)) (node (lf 55531981545509) (lf 1080980466318344264) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277119) (lf 6125057699778824273932) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 1044928581433901068) (lf 286739)) (node (lf 8338730055520019054755) (lf 7084306414808068325404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 7527109350565335220276) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 1080992560946430024) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 3416479) (lf 6494019608349008805910) (lf 1663115)) (node (lf 1400875) (lf 1053928081825792028) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1080962874669400116) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411994831) (lf 1080992560946430052) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161207443) (lf 98960878764043) (lf 7231889378995314442276) (lf 14161207443)) (node (lf 8855301943827497287824) (lf 7896071247040891846696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1744981) (lf 1035927977907241014) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 15571026043) (lf 2023543) (lf 2023543))) (node (node (lf 10478020867438799962124) (lf 117653516124171) (lf 118760812396606) (lf 10478020867438799962124)) (node (lf 34638710399019) (lf 102261292744748) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101321431) (lf 105561169920064) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 972886380290555912) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8781559983183671934988) (lf 1597587)) (node (lf 1368103) (lf 1080949679992438812) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8855301945472603127860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16108036264) (lf 1144026463994675276) (lf 16108036264) (lf 16108036264))) (node (node (lf 253963) (lf 85764859985931) (lf 1044942875756363798) (lf 253963)) (node (lf 33538124898341) (lf 8855446047466539712540) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989323) (lf 7822284278442500816950) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792661942320) (lf 134703731400778) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117110136348821) (lf 98964099989515) (lf 7674611237864660615206) (lf 117110136348821)) (node (lf 1482805) (lf 918826689671823400) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 8855301948771138011194) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577650871) (lf 7674512142180183867400) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375612447) (lf 9329115208) (lf 127557845958726) (lf 6375612447)) (node (lf 4094124061) (lf 1144019866924613676) (lf 4094124061) (lf 4094124061)) (node (lf 9371954918370892693662) (lf 1008911876358930496) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 6272631656766815633428) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 6863008536317934354460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1477224663142154308) (lf 8855355988668131672116) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071986469458690250) (lf 1144030862041186388) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695903) (lf 918826692289069096) (lf 7305676349792728727578) (lf 1695903)) (node (lf 4228243499) (lf 954855485616783400) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434569) (lf 100063611781174) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085497268139327664) (lf 134700107022356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963857191810515078) (lf 100064887078966) (lf 972874287944171562) (lf 963857191810515078)) (node (lf 3691307031) (lf 819754091852234796) (lf 3691307031) (lf 3691307031)) (node (lf 122609976533143) (lf 8855355991966666555450) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310388959) (lf 7674566185375712411656) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4362346525) (lf 117654455762955) (lf 4362346525) (lf 4362346525)) (node (lf 96114251527134608588390430) (lf 116554944118828) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 1008918473160097864) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 1044917586317459468) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 127557845549076) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 837755300651417628) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772246211) (lf 8634085131775761973300) (lf 15772246211) (lf 15772246211)) (node (lf 69826438324327) (lf 1035945570093285462) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14026940557) (lf 9328721964) (lf 882793492458749984) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 9371756729744811786280) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322190992) (lf 8486466144289054965814) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007251) (lf 118757994225696) (lf 2007251) (lf 2007251))) (node (node (lf 10404224882845061103626) (lf 1035930175722176523) (lf 118759067467824) (lf 10404224882845061103626)) (node (lf 8120705079) (lf 100060390408236) (lf 8120705079) (lf 8120705079)) (node (lf 14966939803) (lf 1144016568390025274) (lf 14966939803) (lf 14966939803)) (node (lf 3383707) (lf 7231916385199915925512) (lf 3383707) (lf 3383707))) (node (node (lf 8265006124671624773776) (lf 139646433263627) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 139646433427500) (lf 5033746499) (lf 5033746499)) (node (lf 1603345245796859940) (lf 117654455763016) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3547567) (lf 7305649320498383061004) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 1044931879968833548) (lf 1106053)) (node (lf 55528357437477) (lf 810733698323677212) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 8486340042399976734772) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 1144046255204073544) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 972874286601994262) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 8265060165114212745244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 837769591081353270) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452495) (lf 1144046255204073572) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 1008905281637974068) (lf 8191120070829955956772) (lf 1220629)) (node (lf 3959857203) (lf 9371810772940340330536) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 9371999931821271629878) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397517) (lf 6711476235) (lf 15571025982) (lf 88521223397517)) (node (lf 94905178124558541550665754) (lf 102262634922028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162959) (lf 918839883811356736) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391773) (lf 972891877848776712) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3490145) (lf 675621312126959636) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 6862999529118679597084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 954862082686779444) (lf 127007486173379) (lf 127007486173379)) (node (lf 13355992209000575549514) (lf 1053954471044661324) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 81605370723245044590002182) (lf 85771235688476) (lf 7674755344256643710998) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1053928081826021404) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8633941017687197483062) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 1103463281961631756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087519248530) (lf 1144013270727770164) (lf 891803990382592038) (lf 954862087519248530)) (node (lf 4094074917) (lf 9371864816135868874792) (lf 4094074917) (lf 4094074917)) (node (lf 119311441748167) (lf 954865381221662778) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007723) (lf 6124994647185017716744) (lf 1007723) (lf 1007723))) (node (node (lf 4228112407) (lf 112156897542155) (lf 127557845991498) (lf 4228112407)) (node (lf 4094074925) (lf 123151745351724) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818464) (lf 1053947873035321408) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326251) (lf 972858892767887372) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 1044925283435839508) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 8264961085922410414108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 954862083760619572) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1071985919098699946) (lf 9371981933915436531796) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1140957193) (lf 92368037412904) (lf 7453376403172240179226) (lf 1140957193)) (node (lf 7449600047) (lf 1144006672784916520) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 8265060179407863906358) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 118757188919316) (lf 974947) (lf 974947))) (node (node (lf 2214780949) (lf 1053942377691824182) (lf 127554757836842) (lf 2214780949)) (node (lf 100617260679318) (lf 918833285130780716) (lf 100617260679318) (lf 100617260679318)) (node (lf 9076798002144061571222) (lf 954865382295502906) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114710238) (lf 6493992579054663139336) (lf 17114710238) (lf 17114710238))) (node (node (lf 6509830161) (lf 123152013983755) (lf 6509830161) (lf 6509830161)) (node (lf 4362592289) (lf 117654455762988) (lf 4362592289) (lf 4362592289)) (node (lf 6778806307) (lf 1080976068271767624) (lf 6778806307) (lf 6778806307)) (node (lf 3211577) (lf 7305604284502109274124) (lf 3211577) (lf 3211577)))) (node (node (node (lf 756683911430455428) (lf 3506547) (lf 972865490508840982) (lf 756683911430455428)) (node (lf 128104984289447) (lf 7896071240443822080028) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921869) (lf 1035926877187637300) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 1053965465221365856) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 123151745122315) (lf 127554086748192) (lf 11879587985)) (node (lf 91882494649641645491159056) (lf 8264961092519480180776) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898653840) (lf 9371909859828724056118) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023603) (lf 127554355683364) (lf 2023603) (lf 2023603))) (node (node (lf 10537361555) (lf 105562444988480) (lf 972886382974910512) (lf 10537361555)) (node (lf 4362510377) (lf 1008906378532012076) (lf 4362510377) (lf 4362510377)) (node (lf 14899822746) (lf 8855491099955487916090) (lf 14899822746) (lf 14899822746)) (node (lf 3326217) (lf 972874285662470152) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 126453166309478) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 7527091336166825705524) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 117655797940296) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 8191093036038052151308) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 7674728317161321299980) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 85766739165212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112163408068740) (lf 9371783757939645825076) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076870068535266164902) (lf 954875279242330188) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 3441023) (lf 936831191234363414) (lf 112710479093893)) (node (lf 837765199679471754) (lf 8486457122796149047324) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 8264979114614571089974) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855513644349823500462) (lf 1144040757646000230) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704491029) (lf 1053941275965161479) (lf 972874287541518372) (lf 5704491029)) (node (lf 12148170915) (lf 92365688209448) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 864793387868880954) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 7231754255613330292744) (lf 7986798679) (lf 7986798679))) (node (node (lf 87971467575444) (lf 126453166161992) (lf 1044943978355015748) (lf 87971467575444)) (node (lf 12550815914) (lf 954868679756480556) (lf 12550815914) (lf 12550815914)) (node (lf 140202833862815) (lf 954868680830386240) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 5534689831825006821388) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 1044917586854330388) (lf 4630618117)) (node (lf 96218610196643) (lf 7822230220953321111580) (lf 96218610196643) (lf 96218610196643)) (node (lf 1035941177349128326) (lf 1053941275965325364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245347) (lf 8486466160781729382484) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433745) (lf 1035913683047514123) (lf 1071984264730230806) (lf 1433745)) (node (lf 11068316684945203691532) (lf 9371999917527620468764) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040730831) (lf 918834384642572342) (lf 16040730831) (lf 16040730831)) (node (lf 132507057856721) (lf 720652914045222924) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 100064618414134) (lf 1071947978161766438) (lf 1237015)) (node (lf 99517816152213) (lf 8855446054063609479208) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1035930175722291258) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007277) (lf 7674521149379438624776) (lf 2007277) (lf 2007277))) (node (node (lf 10805829783) (lf 1008922871206674443) (lf 1071984269562069086) (lf 10805829783)) (node (lf 35738356244511) (lf 131948912115756) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025179297) (lf 1035933475465379904) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506477) (lf 5903633720499123699724) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3285391) (lf 972874286467776532) (lf 319495)) (node (lf 22542605918217) (lf 819740902141902876) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 954862085102796852) (lf 13893214411) (lf 13893214411)) (node (lf 131957302051020) (lf 1080980466855444564) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 3288473609) (lf 100064618266668) (lf 6272631663363885400096) (lf 3288473609)) (node (lf 11745452199) (lf 810740296735686696) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 918834387595395126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007699) (lf 720658411603361814) (lf 1007699) (lf 1007699))) (node (node (lf 188425) (lf 100063611633675) (lf 7674728333653995716650) (lf 188425)) (node (lf 135252212498582) (lf 98962757812268) (lf 135252212498582) (lf 135252212498582)) (node (lf 123709622509781) (lf 9371900854828492554298) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 7231871349203642138632) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454623) (lf 123154631426144) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953452704) (lf 128649974808620) (lf 12953452704) (lf 12953452704)) (node (lf 15504007331) (lf 1008922871206674504) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 720652910354235404) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3424633) (lf 7231862349700968775702) (lf 1138699)) (node (lf 128104447385737) (lf 8633941003393546321948) (lf 128104447385737) (lf 128104447385737)) (node (lf 12248998395249496195084) (lf 1144013269855141940) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192090831) (lf 9371981940512506298464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812127763) (lf 131948911886347) (lf 1044943975939096608) (lf 1812127763)) (node (lf 106114751733905) (lf 9371765736944066543656) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745107) (lf 1008906380142968886) (lf 1745107) (lf 1745107)) (node (lf 1108019663920054450) (lf 127555160989744) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6862900449933387776138) (lf 1053947873035026443) (lf 891820483057057854) (lf 6862900449933387776138)) (node (lf 8120606761) (lf 100063611633708) (lf 8120606761) (lf 8120606761)) (node (lf 53332690001999) (lf 1144016568390189114) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326221) (lf 936823494652968968) (lf 3326221) (lf 3326221))) (node (node (lf 11476967587) (lf 1144042956669141003) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 819754094939258932) (lf 15235342531) (lf 15235342531)) (node (lf 135805726957799) (lf 128649974808648) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457353) (lf 7453232280287582666764) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155659) (lf 3260747) (lf 7674611223571009454092) (lf 155659)) (node (lf 15235080355) (lf 6641584557038233780252) (lf 15235080355) (lf 15235080355)) (node (lf 55530236715075) (lf 9371765743541136310324) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526599) (lf 1080990361923141704) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 3219847) (lf 972868789043773462) (lf 1155211)) (node (lf 1044928033423917192) (lf 963856087936204828) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323595) (lf 8855491096656953032756) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735759) (lf 1080990361923141732) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161191059) (lf 819754097288069172) (lf 1071984265401319456) (lf 14161191059)) (node (lf 1080969475564880040) (lf 864783492264230952) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430134419) (lf 100063612010550) (lf 14430134419) (lf 14430134419)) (node (lf 958517) (lf 118760812798026) (lf 958517) (lf 958517))) (node (node (lf 18143888187405) (lf 1144019866924613643) (lf 1071964470836232254) (lf 18143888187405)) (node (lf 991273) (lf 954865381221548076) (lf 991273) (lf 991273)) (node (lf 12913153249393488019486) (lf 105559827742784) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293455) (lf 7674728314962298044424) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3359063) (lf 972888579582279692) (lf 1335435)) (node (lf 810740302977712260) (lf 85768618213404) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630687899719) (lf 8265006135112823734324) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957033582760) (lf 1053954470105088076) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 918820095354028164) (lf 126452897726475) (lf 7453367393773962166294) (lf 918820095354028164)) (node (lf 26941055131685) (lf 1008892085149630492) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 9371783759039157452854) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 134700107522068) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 1080962874132037643) (lf 1071984265669754916) (lf 117110136283283)) (node (lf 12550824099) (lf 1144006672785145896) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070629994644) (lf 864793389747929146) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17114783927) (lf 5534689829625983565832) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214846491) (lf 131950724382792) (lf 1071984267817238596) (lf 2214846491)) (node (lf 4362575931) (lf 1053947873035026476) (lf 4362575931) (lf 4362575931)) (node (lf 17114587295) (lf 8486466149786613104704) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 6272559594774731063308) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 972865490374623252) (lf 11074084997)) (node (lf 127005875314855) (lf 8855247889082935050268) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 1053958868151599188) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 819747500218302504) (lf 7453232287984164061210) (lf 1302663)) (node (lf 4228259887) (lf 837761893560320040) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 1035927976699035702) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919587504) (lf 1103472078591655956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 1044949473899970598) (lf 118209782145171)) (node (lf 1499191) (lf 1053934679835361320) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 7822338323837052616762) (lf 122609976631447) (lf 122609976631447)) (node (lf 14093884496544902529086) (lf 720650711330979848) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999887088878043286) (lf 116556286296075) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 96111964126363120197550110) (lf 1053954470104891436) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709957996704) (lf 1144019866925072448) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260721) (lf 7453160222693544607756) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3441009) (lf 7674755343157132083220) (lf 1630343)) (node (lf 26940786647049) (lf 8264979100320919928860) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198019) (lf 9371909858729212428340) (lf 13893198019) (lf 13893198019)) (node (lf 62129856929839) (lf 1053959967663226966) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731940489) (lf 105557411594251) (lf 7453250305681208459296) (lf 9731940489)) (node (lf 62125695672361) (lf 8633886966795087544360) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 9371900852629469298742) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 909811795379175450) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261025489326342152) (lf 918836587893719098) (lf 127557845729322) (lf 1261025489326342152)) (node (lf 8120623157) (lf 1144013269854748716) (lf 8120623157) (lf 8120623157)) (node (lf 15034163414) (lf 1053944574500438074) (lf 15034163414) (lf 15034163414)) (node (lf 3416479) (lf 6494019600652427411464) (lf 3416479) (lf 3416479))) (node (node (lf 864779649745649808) (lf 9060679780) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1597507) (lf 128650914381868) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105732) (lf 116556286296136) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3309887) (lf 6272631652368769122316) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3440973) (lf 8781415867995595816972) (lf 548883)) (node (lf 1351717) (lf 7822176177757792567324) (lf 1351717) (lf 1351717)) (node (lf 55530236715013) (lf 7822257255745224917044) (lf 55530236715013) (lf 55530236715013)) (node (lf 135805726941351) (lf 128650914381896) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 3441021) (lf 7674611229068567592982) (lf 1155085)) (node (lf 58827831877675) (lf 1080949679992668188) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 9372026952319524274228) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411994799) (lf 128650914381924) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 98965375221812) (lf 7453250307880231714852) (lf 12013756563)) (node (lf 1080969475564830864) (lf 8265006128515753967656) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 46734814781461) (lf 9371981917422762115126) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 130856380227694) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478020865789331144716) (lf 117657073008712) (lf 127556905418814) (lf 10478020865789331144716)) (node (lf 34638576115755) (lf 1035930175722176556) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321423) (lf 1144019866924679232) (lf 15101321423) (lf 15101321423)) (node (lf 3490073) (lf 1044943974328483848) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3408225) (lf 127557845483532) (lf 1597603)) (node (lf 56628540153895) (lf 85769960390684) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 864790092555223092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 8634112166567665778764) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 85771235459100) (lf 7674737329858134196246) (lf 385035)) (node (lf 24741897609229) (lf 1008892086491807772) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 7896071254737473241142) (lf 7449731147) (lf 7449731147)) (node (lf 202317723467824) (lf 16443441275) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117110136283269) (lf 98965375615028) (lf 1044928583178731558) (lf 117110136283269)) (node (lf 3557187621) (lf 8633995053186144632872) (lf 3557187621) (lf 3557187621)) (node (lf 52232641372183) (lf 864793391090106426) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144050110474928310) (lf 972858892499451912) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 2080595991) (lf 139647037456456) (lf 1044957172628963398) (lf 2080595991)) (node (lf 4362575925) (lf 112155286896684) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 8634085138372831739968) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7305577262904345001996) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 738671706910261268) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 7084369465202851627036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477220814650114056) (lf 918833288083767348) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1071986469458690218) (lf 8634112170965712289876) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695919) (lf 92365687947275) (lf 7453250302382673575962) (lf 1695919)) (node (lf 7449468971) (lf 92365687980072) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1144014369366540342) (lf 53331750395977) (lf 53331750395977)) (node (lf 974965) (lf 1103489670777962516) (lf 974965) (lf 974965))) (node (node (lf 963870385950048390) (lf 1035927978913873974) (lf 1044931881982099498) (lf 963870385950048390)) (node (lf 34638307581975) (lf 837768490630152236) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 918836586618650682) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204243271902) (lf 972865489569316872) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6509830173) (lf 1035945568885194763) (lf 6509830173) (lf 6509830173)) (node (lf 96114251522628260181950494) (lf 1053958868151468076) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 112156897542216) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 6125012663782550487052) (lf 3473717) (lf 3473717)))) (node (node (node (lf 92918464454789) (lf 3359091) (lf 720658407912374294) (lf 92918464454789)) (node (lf 92919941079177) (lf 864776895194464284) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 8855446060660679245876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 9371981935014948159574) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715081) (lf 112155286667275) (lf 891800691847708704) (lf 10805715081)) (node (lf 91882494649641645491191848) (lf 7084369471799921393704) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080978823360118928) (lf 8634040096878999814198) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007219) (lf 127554087198752) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 102263910498362) (lf 127555160490032) (lf 102815008792731)) (node (lf 450601) (lf 918834384642424876) (lf 450601) (lf 450601)) (node (lf 14161633435) (lf 8634112156672061128762) (lf 14161633435) (lf 14161633435)) (node (lf 3178761) (lf 7305703361494888349704) (lf 3178761) (lf 3178761))) (node (node (lf 1008911880453079184) (lf 1053968763756265483) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6644359235) (lf 6863008549512073887796) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1035945568885194824) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7453223273088327909388) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 882782497342472204) (lf 1138821)) (node (lf 55528894308389) (lf 819740897712635932) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747289221) (lf 8633913994989921583156) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 139646433427528) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 1044931880639922198) (lf 81000834017446539126980612)) (node (lf 129204361715875) (lf 8633995046589074866204) (lf 129204361715875) (lf 129204361715875)) (node (lf 1062963875027697860) (lf 7527109351664846848054) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773452463) (lf 139646433427556) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946329107) (lf 98962757812235) (lf 1044928583044513828) (lf 1946329107)) (node (lf 3959873587) (lf 918826688061177896) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650685190164) (lf 1080963974181027894) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8523800679) (lf 6051162634893771505672) (lf 8523800679) (lf 8523800679))) (node (node (lf 86322065875085) (lf 9328951368) (lf 130856380121150) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 1144016568389681196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202833862871) (lf 8633995066380284166208) (lf 140202833862871) (lf 140202833862871)) (node (lf 3440925) (lf 1044949471886704648) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7305586274501646270484) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 7084360458003596869660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 963869282075738164) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355992209000575549482) (lf 9371999943915899535436) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1187979) (lf 954848888546885643) (lf 972891878788300822) (lf 1187979)) (node (lf 33538124849165) (lf 85769960849436) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448523) (lf 8855301946572114755638) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074449) (lf 666609718919331852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087049461892) (lf 837769595577647158) (lf 909818389160509478) (lf 954862087049461892)) (node (lf 3557072917) (lf 954855486690852904) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748119) (lf 963872580610621498) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 675614715057192968) (lf 1007675) (lf 1007675))) (node (node (lf 6375596055) (lf 1035940071326973963) (lf 127557846040656) (lf 6375596055)) (node (lf 4094074909) (lf 6711476268) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457250336) (lf 1080969471202197568) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375405) (lf 8191020978444014092300) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3506539) (lf 7453232284685629177876) (lf 1105927)) (node (lf 1384489) (lf 819740900799725596) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 8486457135990288580660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 8855491114249139077204) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731789) (lf 92368305848360) (lf 8781559990880253329434) (lf 2214731789)) (node (lf 11879702699) (lf 6715425583125804515368) (lf 11879702699) (lf 11879702699)) (node (lf 62127843385361) (lf 918834386253217846) (lf 62127843385361) (lf 62127843385361)) (node (lf 974931) (lf 1103503964429336596) (lf 974931) (lf 974931))) (node (node (lf 188437) (lf 1080963975187660854) (lf 1071950177185021994) (lf 188437)) (node (lf 135252212596902) (lf 954862082686615596) (lf 135252212596902) (lf 135252212596902)) (node (lf 9076770979996205891734) (lf 8634031091878768312378) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204243271902) (lf 7453223270889304653832) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6510092321) (lf 1035951068658057312) (lf 6510092321) (lf 6510092321)) (node (lf 35738356162593) (lf 123152013983788) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 112158239719496) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 7453178237092054122508) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92368171745412) (lf 3252619) (lf 1044923084546768918) (lf 92368171745412)) (node (lf 128104447402121) (lf 8265006121918684200988) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 1053941275965554740) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 123153356193888) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 6711246859) (lf 972885282389524512) (lf 14027071633)) (node (lf 106114751783081) (lf 819747497869492264) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728595) (lf 1008906378800791606) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 93466340605994) (lf 1859795) (lf 1859795))) (node (node (lf 12550643867) (lf 105559827677195) (lf 972891880533131312) (lf 12550643867)) (node (lf 532533) (lf 100062269456428) (lf 532533) (lf 532533)) (node (lf 14094516378) (lf 1053944575440011322) (lf 14094516378) (lf 14094516378)) (node (lf 3195149) (lf 1044931879700398088) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 1144040757645852683) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 7822239241346715402292) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 1053965465221333064) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293511) (lf 1044925282898968588) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 972885281047347212) (lf 1138823)) (node (lf 99517145063587) (lf 918820090991181852) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561454579844) (lf 864790089333997620) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870067985174806694) (lf 963882478497087564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 702640716170477700) (lf 3473791) (lf 118757322637334) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 8634031075386093895708) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062963875027648652) (lf 837769592960401462) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9372026984762365821102) (lf 1080992561483350122) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704687637) (lf 1053941277911760948) (lf 1044931881579446308) (lf 5704687637)) (node (lf 12148170899) (lf 1035920280117641256) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109380) (lf 7527136375461634375738) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798647) (lf 7453115184498247565320) (lf 7986798647) (lf 7986798647))) (node (node (lf 87971467575436) (lf 128649974579211) (lf 972891881875308612) (lf 87971467575436)) (node (lf 12550815898) (lf 963875879145439276) (lf 12550815898) (lf 12550815898)) (node (lf 14967038159) (lf 8634031095177303195712) (lf 14967038159) (lf 14967038159)) (node (lf 3227941) (lf 5682263784414951669772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 6051225691885624573972) (lf 2483200005)) (node (lf 100616656707747) (lf 8264952078723155656732) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575395639430) (lf 1080962874132201524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407546245323) (lf 963886876543598676) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695889) (lf 1053928081825431563) (lf 720660606935629850) (lf 1695889)) (node (lf 11068316686594672459788) (lf 1080949680529866780) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13893198023) (lf 954863182198407222) (lf 13893198023) (lf 13893198023)) (node (lf 132507057856689) (lf 1103469879031496716) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838659603) (lf 100064886849590) (lf 7305793449980110340134) (lf 5838659603)) (node (lf 134152566751396) (lf 1008898683561574440) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415303) (lf 1053944574500208698) (lf 135804250415303) (lf 135804250415303)) (node (lf 1999084) (lf 972859992011096072) (lf 1999084) (lf 1999084))) (node (node (lf 14966595743) (lf 116554944118795) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956091) (lf 8053653548) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025113761) (lf 9371981922920320254016) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 6051207673089068548108) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3309935) (lf 127553281441812) (lf 581639)) (node (lf 3288670247) (lf 9371765730346996776988) (lf 3288670247) (lf 3288670247)) (node (lf 129206509478091) (lf 9371900851529957670964) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 9372026969911710318676) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 100059182366731) (lf 7453223284083444187168) (lf 5435957257)) (node (lf 16040452267) (lf 7527082322370501181480) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 9371864823832450269238) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007667) (lf 720658412006014998) (lf 1007667) (lf 1007667))) (node (node (lf 2214764553) (lf 100064887242806) (lf 972885283060613162) (lf 2214764553)) (node (lf 1107986125593821334) (lf 1035926877187244076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123159866687700) (lf 963872582892437562) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227907) (lf 7305658325498614562824) (lf 3227907) (lf 3227907))) (node (node (lf 106113677893777) (lf 126450683117579) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581232) (lf 131948912345132) (lf 1581232) (lf 1581232)) (node (lf 15772442819) (lf 116554944118856) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 7453205258689818394636) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 3449251) (lf 1044925283570057238) (lf 106507)) (node (lf 128104984289417) (lf 8855301932278463594524) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495239061920104460) (lf 8634112153373526245428) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090799) (lf 1053965466160939104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422740499) (lf 9060679724) (lf 972888580924456992) (lf 3422740499)) (node (lf 132504104607913) (lf 7084387486198430908456) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916739) (lf 9371954895824997842998) (lf 14295916739) (lf 14295916739)) (node (lf 2007157) (lf 134704671522884) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 105561169854471) (lf 909834881834975294) (lf 1286173)) (node (lf 991285) (lf 1144014369366392876) (lf 991285) (lf 991285)) (node (lf 69825498701911) (lf 918839882200711232) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 118756383113224) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 131950456012912) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8486322028001467220020) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 131948912345160) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490121) (lf 1044926382410612748) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p39439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53e031814e829b018c0a645278e12149a291c7090a45147e384851e8a4b1c2429243418e160d021a2c70b068905f6044817c887f019c21f444180ce110221dc06708754836385920ca4070fe490152f781e647d297ac04923fd471603291c48f5b1eb414952f3837a49b6031926ca5e3177c01852ef8cb21cfa3ddc86b0f7549f603181bd02951e961a487a48f5f49f43d752ed808e47fa975c021005a10f2974c5c109e54b9e0df85bd03d1110e0338442a5cb16b4971c5030aed4ade33d8754a4c703dc27747e7905a1f9a3d2c2d100ba06c495b92630f4a21dc3f1508586920d2c84248098fd22022970c103006147de02391f6a5bf06f406852dd83f6089294dd29b0529477604591dca5b701248f352cb85be1a8a3c2c05d259501d63108074816b1e1405a40738176031c03952d981f212e406852d781f212ec06852bb80264aec3bc52d58d86189a03dc04904fe01ea969c5bd0aad4b463f8876e8ec701640428763257d4ab603292aca5730fb495c5275a4ea02d2967c2cb24c51fce3f98803910e200a966c08b05ae0342965c34904754b2607a81e8a58f019416c80d0a58b06c404080fd069e1e2a961c6611c21162e2d7858aa57f128c02c83ed257d4b0602c92bf889210aa3c1c78301694af640b84daa4d349a405a47838f061dc403647898f1202d295dc8770ebd4ae63188458a3e316c48f8476180b21d823bfc77f016908ae115823490e3223443886e6a56f0e441e352b58b62137293ad27504714ace3a183cc8fcb21743f2526f802602d4937875c8f6720b43d952b180c6071429e814c8ff31fa43fc47818f0202d28f8c0b509ba47c43bf52af81760c1290bc065242d0a4604182908fb322343ec477d903a1fa43be52ad8c0a1102940c08701d64a02955c11b023e2a7a954c1c907c14a9e16c824ca4b7197c30f521785b2496a43ec87f10f91e1e3c380b4903f223440f47ad8f5a485c17652a584860d5a3a4c7190afe1d22951c7d707c949ce02180e723f9491618b83c507291f5e07492728edb1db43eb48979132225c92252a1808e01da94fc4bd01a14a7602280768ecb039c3b2525d8176030492e529b816a49bc3d75299910a1eb290cc04724314a5e0fc85f104754a5643b87a48ee321dc3b8478b80b602d43c58144a52722643eb529181ee17040f7528f8f5e49f417851e18dce1cec8f0886ea51b1d24945c73b23c2225a944d1d110754a1e90385e8911f223c39d5281809a027a93cc8870f5d49d693c87a48f53078c1f247a180ba4a023b2c0870086027a3b1c7f9016a1d943c4475b8f421ea43ad87630ede1fdc93a47f58f0602d23b0c0b50efe1e0c3ad87610ede1fd493ad27500d94a1643b87f4a5071ea441687f6a50307e411a527f87da14bc2185277808a47fa8fac04723e91dde93b80b48127024c176877724fb221c3e1527b811a12dc068478b8f1649e643b8782a4ef1e1c17987c98ec61f2293ac005085549ce043819924b91e4e42e8792a4d749ac3d05271910a1e82038c06100e11e4644387908fe322143f8526f910e1e02934d2690f0d49b6080814a8f1b1e3442e87a6a4d722143b752698466499e3b187a8a4cb226c428c88d10a108ae3d480b50ec61e1a111c223003608aa931c1f904654986176925f816a1f04442877ea4bb012c04f525b83f6093203bc06100ed21a635587698ed221a292cc70f0e8e474e8e98730a4af1a043a8521f89aa487a92ac205040e1bf2929c37316ed4946384873ea49f07242da524d85fe48fa925c1cf0b69492604d849ea48f1c4439852458e1e2082921c7310e0249063b3887a8f9722343e5523b8e1648ea91fc1c907c91db63b6888991121cea91ec88b0b6548ee18c8340a47316d4445c82f0ecf1d9c445873aa46f07fc01852058e361d22410c7330e911f3639d92050f991e3e43f88208ed71dac3c7523583c6172a413c899104d48ce1cf83a1064e0a7a918d2290df948be43f87cca45b0f8c915c30305f60342914c02b005a178a913c20b05be0a7a912c1df0136067a3f7c6eb0e7d1d6616e829e8827104c00987ef110a1d62911c65908ca125a910c7330e8a1aa444b889910c5487e39885b309eb21f443f883089d713ac05f84f4a43b1c1427c8510a4370064016841a8a8b15342a28112a433018413e8076867f1c2c19f5217910a1f023f0c8850fc1485605f80cd03d1484e033843d0e5210ea908c85d0f19483e21e85f90c061bf2906c31b067d482e06280c90061482638185ed240f1cec41f920590fe223a0ffc1ff04021bf22a9c7290aa6019c25f843ca407019c25f843aa4031bc437b8554a3ff03bc8fec06100e507c6080813283d707c405d81eaa3f716fc8fcc4bb09e547de03080f104f201d28fac06104fa01d28f9c0f5061547c64428816a3df1c8c31151ed85b61a822acc5590de6154a8f5c5550aa61ca425c91e980ce0fc421e51e780c203cc03951e5897210ea8f1c6ed0e7d478644c8888a3bf19048eec2df0541476e101829ca3b321ec41ec88d1079475e15c91d58e761eec4358890a3a721e48e8c899112d473e37b86f30c361854170824ca39b0ecc1dc8ba894ff29fc1d88a2ca39713fc2808030a3930ba435751c78e6e0c5c1dd83a70725471610182dd04a9470e26791bea3830ba415c47318e021cc2711c4d109aa388a8dfc4270899) (ReplayFast.packedGroup 6 0x490439853ad8e7e1c2c48d83b511f14eae1dc88f8a7530c6c1ce53a7862a0e629cdc951010a01fc9cd89f12726196c32b8857109e26dc4ef89ef1026120438187350822270444488f907560ee41da896d117a246c18d812d0ea20e741a182df274707f414f539b92a24e6c9d19399136e19644f793a5a742277a9ccc08500fe4e629d1c9df102a1efc409807f01061c0c9d089ef11f24e8c43a82bd0e6e083c10c896d241a246a9d1c8f907560ed44b6891b06361d44320839ca74302140419390a7371a944a8808500fe215c42a88132736196447c89ef13be1cd4381887307560ed44b6891b06361d4c3a8839d05be132434e539f825a0d129cec87d10a54e6e4db939989a611fa9cbc2e3247d44de040807f0766426e0e9818ca10b426c842834d226d4e5620889de92a327cc393837312a14e4e04280830cae277c4f793918ba218ea9c7c12d0a414e36261869ca7170204042807f031211fc9c4c8110f314e1e02e87f7250a499c3fa800904694e1604284af0efd489691280d1010e067a437c5f5109a21ba1e7c391079d07b607b81eca70710ac968d2d100d94e0616383d7078d4dfe2ec864ca6fb1e1c3f383c6a6f740b42f89022a6f3010c050537785b61aec25e869ca137421484d527d821249f29bac59f26e7140c2b85371838204240be536f8e4a1d429b6c30506161ae4143536b821e0c6c0be407b81e201ea9b4c5030b1a15c29b3c1030376064c0be53658446089418e8340822305f40888570a51f0a9c0fb928ea6c70c2406784eea603014c98052698102017416881b124d11ec616581f907220d3c3d853618dd21cfa9afc6bf050d4bc62f092f08c0f181c30686fc8b0f02d44158586a6bb0ff41fd86fca6b7123c39f53599c1e0e146c553578ff210a294dc083059a0e4494d535581e222529a9d2b908354d4625c843ca69f13ec28f47b18f620a529a6c6870e9d4d2e263843ca1af0c6419f50d5a1ae17c486a5349898a110a3e6c7cd06754d1e39285970ea54d160e2814aa687196432953418d4a19c299fc01700e14cf633d8650a6770b6c182533985b61ae4184533784ae01c299ac349259d4b7e03192dea6671b0439f53318b9e17aa0f6c5bf03d94cbe099813b020a0cfa996c0f123f94cae1f484288cfb19f406853298a520532993c65b0e7d4c960a6802d08754c8e00c91fc8edb1db41c9532187e210ea98ec4c526394c7e32b8652a63b1534220531b898a10ea98cc6a50c4d4c5e23c8094a62b153421d5313897213b2988c6bd0e7d4c3e29c843aa61b0fc420d530b805e1072983c77f0f121dbc3fc9306a61307fc112530780da001421452bd8efe4af2982c123043e00c2981c3f108854c0628e841ea5ff07fc11452fd8ee201b2907c4c723d11ec690787b08fd71fac39d528f85864a3c14952fba40e17aa96cc02b02160d0411452c587e2107a3d6c083054e07dc3d652c1808e01c295cc3f707ea1bf295ac04d092a028a94bc7250b2e1d3a946d28b0e89024e06c803b056a024a93fc0f709d949d6268847b24b3204c43a5245808e47f2907d295259d48160a6835d8e5a0d5a1aac3550dea0d728e6d28308551eb616187ac812701fc049422b80ba08aa8e0c05d24e929fe399928c9133019c9074895808a47f23b1c4ab0ec51d6e02f875a8aa7154c2aa4893894e4ad2448c0852571223616892c4910f017c94b4885895a49fa03ac06100e921fe03392d890ef1294960486b8e6e4912430c73324b1217e399920480db016403646398e6a18e231dc7350c7518de39a86368c6b1cd431a45eb8e0617aa119c05d0465025e03f80968527020c149416b810205aa0b6c08102d910b602f842c8857017c2154457810a115a214c05f085110c602f8430885f017c217423780ba08da11dc05d047508d602e82348473017411c414580b6051222ac08508a9025603f809490bb134c23d433b8e0e0cea28bc7050a2d145638285148a271c14289429581060a5222cc08508b11d16399874487271cdc1c943998e6e0e621cbc737072d0e5639b83948a231c1428847478e661d1a3a5c7330e95212e8e68a7e907f0ec48e045ed8e0617b22f3c7030bcd17a638185e8906f21fc425480d90fe20fa400c88d10191e564468794802721dc009479f90ee1e7a3bfc8850efd1fb644288008fd71fb43f547df8fda1f7a3e9c7ed0fa51efe3f687be8f3b1fb43ce4835906e20d2412c8371049204e41b88128fff20dc3ff479b906e1e6a42ac86b10a92136435884c902321ac40847fd90d61ff2420c86b10811d7e44c875e909f226442748479132211a3f4c7e910c120763f4881c905b20b442f482b90ba20aa3aec8870eb91cee44a873a90eb224c39d487391221cea373c8750dcd21be43986e68ebf21bc37340138ebe004a3aec75d00254be61c881b1059a0f1a967c05d259d4ab625c92aca54f019495347498e661d22913c08b244d1d660458758a3cb019c8f251fb81ee47ea053c087014d028e04380a286871c2c1a1424d80ca0932237c08d08dd0956032825484a30194128424f80ca093a129c06504a50a9604582a4853b022c14e429f81160a7a150c08b0541476e04591da8547022c15145218e1214828efc08b23bd10f6033843c8297018c0a5415180c605420a9c06302a501e603080788143021c050409f810e027a052c0870149)) (q (ReplayFast.packedGroup 6 0xfb42f88430a1a743b40c190d2a87f0214256877ea87b0b440dc87f4a8771c5c3a3543981ea06fc0685437898e1102a1ac2d7286707f414e542fa85e3ddc1319130a86303bc960542f84be09ac7b24897912e21e2a16c5050a960ff437e541f80c6507aa15c503272950a62ae938f89f64e3aa13c5d10bd5509623a84731f59508e35594218ed22202a0fc0670ab1507607b80e91f654b46252844925a210baa0dc44b215550663088254a82f18c4339541580aa00c2a09c5db0e561bf23d7c2c305da1ebc1484293858607dc1538292a823033c05f940f849e006c038540d8d4e0bd2a05c1c10212054aa04c539280f131422053eb897e4faaa02c28d07390c3e07580a2860f0c3c05e8306a8070a3c3319156a8030c841ce51ed899247b29ffcc1d076a2e5a9fec34b210d4fee2e785e8a7f313e428953f78b9e19a42f485f5108e20ea9fac83511414fce37a8340a7e3140c2b9413b820605f209ac13b003204d29f7c6630e8d0e5e1d38396a7db195c39f44f181da13c29f5c3f908794fa627e851ea7cf179c9f2c80d10a54f56029841c88474f5424044198832007421153e390e61da435753e181da028a4f9c82510e911f623e89f2a79f204423f49f789fa148223ec47d10f64f3a48dc46526d123e6107834490430c6c1d1447d904211f44fb87010e661d9c48d88f8a7bf207c41e85e70dc214429eec4f9103e14429ddc4fd0a490e5e1df8396a76301fc04193b092db0c6c1a1491b876a0eac48d896d275b0c6c1a05393900220ba75fc889109e18e24f8c72d0ab51b1e17f86c693bf13ec29149d9a3aa0af24e7c87310aa18ea4e0c4fb0a4126de18c8342917b213c3db482188fa27dc3808733010a01fc41089c113e24e4c32d89df10ae21544db88f910264f7c43948219042276408a93ad117925ee385873e917b11f44fb87010e6621d43cd847d13ee1c04399808100fe22240c79293117a25ec4e7896c93df15ec2b949c1822a11f44fb87010e660204042807f01064eec444887310ea213c408879b2756063c4f788bd0cb226dc4ef848108223afc4e053bb88fa27dc387808501064f7440993e113de4eec9d553e1810a01fc32c89b713be23e49efc48107720ed420888bd123604b44e053dd88fa27dc9ecc70f27b14f6e289882527b3220c39853ab8cc618e24e7c177073e1bbc39f497b88fa27dc0408083072e0efc4bd883983c60f82410c839138204549ec882f103e144c28b84050dc22144400847d13ee20844e787010e66021403f80830ece11fc31d89b713de119432c8577093a065c9d588bca7b3045441088391382273c042807f010616cc2bd93cf10f6200440f88510a261b8423f863b136e27bc9ebc4650ae14f56427880a939f11f44fb84f70a06144c4e7881f0afe4f4e41785b2907320e475f81cf11794e560bb85729073208408a808100fe4f4c3ce88390b71208641089c108fa27dc387873110f6220c41a93d524964e529eac82113821e5408a808100fe16c49e9c189272b22f475fc12d06fe246a410c4cb022a02140418821272a20ba410c8211d7d4f463c78512904304542d893d1113620829e8c4cb010a020c9cac81f10a2144c28b86e1080a4e544db922327a120860e4847d13ee1c3c41083d507c225ea9e8c63b13dd3afe75f85b4a79f11f44fb93cd8e1e1cc29e5c2ff07c94f263ce873a9d7f11f44fb857f139e1c3c75f93c390f61cc275fc5030af60454040808500fe020c3ca881f10a2062428988bd0dc218ec2b9857113de05dc0cb93671d7e3f6c321873ea76b04ac2924eab909e22224cdc4cb0b65229e27e85708dff1bcc2b8447d8dfe27642c893b71d561bfc4ec8591114e01f423e88bd0ae605c43aa87998d121a1c06893c509d2171a23ed3b513823aac37f89d90b22021403f87990996138c4cd89b7081211f4407878f243a273c9e0c7250ea54ef634480d08f331bfc4ec85911d56171c0e4879927864ef23ccceab0dfe27642c8808100fe1c2c374891b0e9e277c1db867b031a27bc3cc885527414ed675586ff13b2164438493c327823aac37f89d90b221c249e193b50e9e1a1c34488a700fa4f142e393c78d661cfa9e2c1e103b603429e1c6ff13b2164447c857307560ee44b6817711794ed637a87091d561bfc4ec8591276a4f0645e93bd8e7e0204042807f0cb64e4c4db885910ae1e74409847f031a132c0e485c6a76b1c2403f80830e7e4e4c4ef88f910b21efc15e820f0432246c9d9c12d06854ec617482baa74b1eec3ee4eab8dfe27642c88eab276e15c2755c9f1277a26dc9d889c10e0a1bfc4ec8591274a4ed43a7865f0c7e19249d68eab10ca4ecc35453bf8f7e0af2755c0830ece3aac39f53b5810a01fc38689f30e6221ec40093b4a74b27c4042807f010627bc9d2865f0c72215c40993b4a74b1d3c38693a513e54ef637f89d90b224efc2b887530e1a4ef44f953bf8dfe27642c893b78de61d4a9d8c6ff13b216444f884fd0ae24ec438689f30e6221ec40093b7136e4ef623289ef274b4e949ddc853277321f439853b7810a01fc9dac47f276713444cd53b18dfe27649d7c5910ea54e6e31f873e92a305dc1cf46ffa7364eb44a8896d0e7e1cdc04080830e161bfc48d8ead91120c54949839892a34e6c9d68951010a1cfc3a986ff0dde16844f9839f139e15b43898ead2483) (q (ReplayFast.packedGroup 6 0x539aa6bc5f129ad54660319519088e11248544f9183ea3e42011c023002a122420e488b911616e2a8dc2910f66510a7fec07f010a3ff295dc3ed257546768ce844b23553d362b4856709f614927a5cf491e9a11147a5551980c6018479c9517888a3cf204bc2b5012d545614791c6aa2719a42f955118cd20f04a1d550f8df61bd42ad550d888e4692a85c449236d1e860fc822a85970b2c3d05501819202e4247950109dd3e4612c94e09e433e4423b8f20aa1305dca6e5507a88e17ca7bbc6f70de2155a30ecf771ec9186630e86f10c3154163878744aa07119432655018046005432d841ca9ff032401194faa9fb08642f654fb8cb6195c23754f5a9ea2522a7cc01100064e0aa7bc5cf0bcd3cce03180611e6553d626a8956a9e71dbc3f88428a9e3008c00a841ea067047c28b4f338f1a3ccc0b08f2782b63c9a799c0630f1a0184794cf3302ae3ca23c6c16502c60574819414584761e340a24f7784b23ddaa77c34f21e953b6032806306320d6a4a1c93d128610344a5507380c601848398f3d02b63d32839c16502ba41caa75d49b27a553a6032806306a9539e13f8078a9cb09cc038801b04994e060d59380a9c70f4c12f82f4a9c30b1411554df8eb608d2106c6f70df60832a6ec321073d536e2a0814ca9b307d4a6bc2d304694bf626c881ba5fa206aa6ac04900ed534e905843ca9a3033405f81eea99f1c9c3a854cda4aa09320d7c1af01fa0512a65c5052993100437e54c7820a006c18e8130a98b0b2c11d54c388ba4dd2a60c38106ee2baa65bc385196d52fe2618645080211baa5ec5030db21b542b9857102d2114c1ca94650c6952ee43988550c6952e6a5c811b023e2a6aa5cca41023a3152a5bc063029a009406854b580ca093c01380d0a96721ec41e85e6a9631a04a57c7230e9d52b627d94ab8e5a1bf2a54c40d294f17442f354a58e4e1d4aa51c5030ae24fac2ad54a18816179aa4fc4fd0b7e17042b9936713ed527631a92650e89526e20693de8a1f1b8428785eaa4af0ee492b5499833e067402580a2a91b119424e54759026210a92bc091090721cc4088482a2c31cb42a8512b8ba24f9c31a5109863e049c1a150a38ba220ec427863490bb496442e508f8cc2175c31a508b82ca16e283ec04f014d407608a834494070b8c3554937901a219a20dc41b12de0dcc49b49bb8b7e13b249fd0a30692422a20dc41b28de523449f80c50186022c48188c1137651d4500946d28e251fc501869f280627ea4ddc9bb012227ac4dd80870052005ca369471139210845018411078a405a20dd46d083527d61b2892e883724fc48183ab291a0c5c39b945913921c1420d912b20fa27d44fd8a0113ba031405b84f30116407426a89ac93eb023404586590ca617342ec91e10e3e27d283ec93f08365234a2c808d010e196c24d865b1392240c0618027135a4424847824d20f945763919256a2b31c343a8507d91ae26b44e489030052005c01389eb083e0894206907ca11f196c046808b0d8e4564411884110aa423c4fd865313d6173420685e6a11f197c1479121211e18da8acd12b0a2210344f5512b811a022427b8576a2431c1418b910d878a1db2884c9030186023404580270d6e19444fd828f2212521c1265109935a27240628029002e022c884862113ea10f44f5841f081a45848ac85f12255442646b89ad1392240c01480170116009c4f5841f2219106e49f8903291a516420d508f8bae280c34089f4a0fb085483e501d862e0a3c3b6834b211d106e4dd89c913ba031406180b7010e00a400b808b004e26b420d84ed099e1024884915d203a093415582af22e209b48905109899e10248a0834d215141f683e834d2211525e10a85ec9f93173c38191e09f8b525c7e484731f89525e23a847721515256269923ca9270c241f2549183d20f82886c225081a0854886548f93e64fe2a46c93f12bd51fe04680870052005c32c947ea8070f14a01548b8cbe1d527eec6571fb9522620885e6a90f188412a5485841e4822a40c6e7128b2094288493f927e0dcca368944929b194c32a86570d4124fe4709481104a521436b87150a222534206893ea90b0eaca41c7010e6e4902a40c3ab0e021cdc43a48e186e62382a3ac65b28e951fe20f849ca8fb197c3a847cf90821f3aa37c087011251baa3dc11503413b1e0908ec6a8f315744e054778e761e740c75475811a021c271849aa8e717442f45471811a02242c88574a8df078c0cf546d811a0224a34546b810e02240cf546989fa15da2fbc5f70df9519e43987690d51519642a87dc90d321a4439546390e621042f35461842a4fea4c4c8550c6d25864c48961077e24ea4c4c3bb078a262299eceab0c6d42fe94587468edb1cdc1d5876ca08b023404485030b4215e27eec08d01164cf27e9c7370ed906067e98181208a06147ee4fd39fa642faa2fd1f707c951764128512a8b7023404492e2a8b30094060814aa8af031405b84f2a8ab4f44447545393e61442a28c67b0d91513e380873110f6410641e87670db617a27e9d041030e3f4a0c0c18103063eaaa26c2dd0406093aa25c26d25b9512616c81fb04da093a59bc04f01452ca659b8b2908162c62a23c6d50dc214c23b6c28f0ed95116104820b0df9510e04182c30f0d51060fd8271049d1fce25583ed08621fcc22c50ed895e) (ReplayFast.packedGroup 6 0x237c461873b10e61efc40893b1279d230e31c957b11be25dc4be898713220204042807f0e66258c2b589c30902101477287bd0f36164446189ed031e104408a852513953b9639985911399270e40a88110f7e1644ab94987a73220543ce87bf226e4ec4456497d92ee237c9d5957b0c7222fc4be873313fa16449c4497d8c721c1c040808500fe1cec439879d1022063489b847f03922644265880f0b9525de46f93ab2af618e4383897711f64ec43de87bf10261cec9cc8733132216444fe497791be55ec31c8707010a01fc4bb93b111ee25f44398811273212044c88405082223c4480c90127d125f639b896302ee25aa4bbd57b0c721c1c3de87bf0f76204c39d957127321ccc4c8896312e316440bb897092c7020404280831dce190c77248dfaaf618e438389770f7a1eec4099399132216444c384f18e6621ca0c4c8d9031213c44e188df075e0ea44b148df89e2270c040808311be258c18a8977274a0e6246fc8df12d3205440887bf272d237e31c808500fe4e64240847f1322132c2e18901135625a447895710f764ec2278c639010a01fc27888df090211fc26584d10b862404abc48df92fa143438380850106205440887bf12ee21ccab993b111be1d3c31f86411df125de03f808311ce40cc4bb44f192fa1434352863908e201fc041899109a64e6440a88110f7e55cc278874f2aee237a4bed3ab0a1a18e445f897d2afa4e264c89399271244daabec6390102021403f880f0b86171426581c908fe4e240c6480fa75618e4480880e93874eac31c81771d5615cc2ba86fb0746190c407c80f138555ee1d783b511cd55e64d5957912e526ae20889aaaaf30de44e344f18c82021403f80830c7e1a448b184f1200955de15d82bd05d222ee10c89768313236431c818913224e6440a88110f3a1efc45d93972aeb05dc2b986fb073d55ce38388730e662732ab8c7070e6e0ea44395397a72e55ae1d483b511c54e5e38388730e6e25aa45dd3ab0e0e143443987330e6e22ec4b589cd0eaa1d4c320938b8dea0e724e6c07f0106241481989ec92d701fc041896b2066238a45dc08100fe020c45f88fb031a4e5c15d48b78e0e021403f80a51d8621cc286c3b7076a22b20c4c8d9275618e44e685c30b8a132c0e480f703c6143445b808500fe18e4265847f102a1efc3ce8081010627dc08a8189117622b4955c3b52067086415e450d88e2236428681352066029408f808500fe020c7d386431f6140ce45f92ab2715273631c8901116e26344d5480f933e021403f880e9357021403f8995101f1344204847f101e1e3c819498d8c721c1c042807f082212044078811101a1e3c28b85110dba143c19c8872916f18e4040808500fe020c47889bf076a086415e87bd0f36204c23f84cb0b8e07240f1818d116d240631c808500fe15744e6898d09a2102c23f880f10fa2034480498d935626344758713076a55a610c944e9203179c2f686d504321cc448049cd810a01fc4ca89e9139a1344389847f0e6221f440749918c72021403f808311ea27541da8219057a1ef44098481081626429e7c47f09a223aa46fc72712020d9c46f53ab8c5e1a948eac63908e21972847c1e30b8d3aae0bb9532936b1bd41cf49278e0e3aaa48bd3cf10e51ee68ea82ba8c731ee438389b50cb6196447b89e313c20ed439a8eab010a020c31c93ab211e197c4f6957108f924469d08219076a4efc42c48bd857a22f49d0490d86420d5a477c11f27f11ee63dc890d0cb223ba486c7b90e0e23ec39a93a10ba2214c42a880d10e60cd42f447b98e0e01fc0418219076a0af43dc87bf101a17a436d873a91b355a446c890d1222196448b89210e061cd49d085d110a6213cab9490d91b22434ab589272ad2245c205808500fe134423f880f101a204c38185ed0bce0acc36d8874aae720342f482b3111155be3898730aadb4584979556b810a01fcab55569810a01fcab489272ad7195c32d89211222245c9d08857102655b42405569aade2484ab5956908fa55bc490885110ca1aac32f8663126655c63918750aad355bc49080850cc255a4847556f8cb2244448b956d00fe19644888917010a1204407887d101a179c36a8731125955b6205890caad74e8448b556990a22194355556780560064113556583f60942ab1c6f90c35558637d835aaabf0c6c1cf521784da485aaaec0ed0149556e26182df0c921a72a6fd4f929bd55660fa825b046553160fc94c4aaaf1c9428185a10aa155562d093f0aaa71044a135551876e0ee45b2554f8f1a3cfc0ab8f2eaa9b1c7438987191d394676224919ca587552c9618e0aaa9719a43318e04aa930e141bf8c1eaa8f542c7cc55459872377c0908a8aaa17542c8d655438822103458b4e2f9c5e102c70255419ca61044718553f8bda54f649b86aaaa7707d41688232a6f3039c9bc5539808a07c2a9bca1f144e1044510553583fa0892a99c4fd0ae554c60e1813aaa5f1bf495c952d8bba00c28e9c70f23a61d12a95c3f123c954a61f5847308a9549e2ff934a8eb3080c3ac552585a20d248e0552381de01e2a90c6590bbe118c326551f81ea0c1234dc1fb04a91a6634c80cf0d351e7e37886eb0dee09d492a82d9049d1dee027809e8ef33cbc0ae903a843b01248fe4097858a07d415a80970ef21dec3cf87c9043a0ddc176551d81e2)))) (q (q (ReplayFast.packedGroup 6 0x20403f87590a1a033c26184bf053e0a8410581770ae63f3c7ec8fd50de6230a286c46f005e0ffc9ca82a280eb236428688d9101e1cd431c8707010a01fc03a88150996245a40ac8d9013206242a5889300fe020c805863908e2401c47b801d08de12fc80188151e32011c0228fe7066e3e9a47bc09900fe020c80388d90312152c44980811fa2402c31c847111ee130c25f9003102a3c6447d8fe7066e3e9c081813091f7088c13e82790d95205605480010892205403648f780fe020c80388d908de00bc1f983f9045240048018fe711d7111445fc995043223aa449c07f0106095c47b82231fcd205605480b100fe020c3ba881d09ba224c2d792151fb501d646c880f0c7211c439e808500fe020c3ac88bd00ea132c3599311096e11fc237880b07f2205245ec01b003a108e14f80cf08dd01d646c8759101e18e423888bd0846033c16f846f07f201d2211c7590c7211c414f802f08de130c25f807580ea1cd404280830d7e186421140758e6a021404186cb00ea108e23e8927084522f645e88d90eb20264407863908e202a405880af00fe0a7c11480cf05be0b5c23786cb07f222fc4718ff11fda3fe478b8fe51fd211242f8826129bd238e47b8968917f1cd438380850106238a45ec8d90a961d6404c863908e201fc01781fd08de130c25f88bd1fe23fb47fc8f171fea11243aa8feb0e8626c245ec8d911ee25a49af8280902b1864427847d0847175c31d415f8be2537a04cc8d90312152c31c8471102a19740af80ed01d2171c07380eb017a203c31c8471010a01fc0418423013222f48b2916321ce16c447a891113a922f605e880f0eb20a7c01781fd117e2312211c0a900020214041907d014e006c026829f22ca443c8ad8f6922c6439c47b844b1036224a0afc80f0c7211c432e863908e2029439e815f11e255aa0afc4710146012c02180a5010202140418423219e3da482c819502be439a211c4710146012c0268043003602943ac829f05460b7c16b88fb11ee25a421193110509108e23880a50146010c026804b11f62cdc36584230a4a1bec45e839e91f7020404290c51eae41440ca815f21bd108e042807f010623dc4b4862108fa175c47d84230c7523c60bb8574902b23642a5863908e223c405f80ed08de00bc00e83f307fe15cc47380a7032e149446c863908e2029c4b1956b04522052478c63908e22cdc05280a30036007402688f108de033c25b829f12c655ac40a496382ee24062b986fb0745205631c80810106205447d90c3222a44440ca85c721ba16c44ea8411137923ee47d8995081226fa47dc219120123de10b821311ed2056040808500fe020c24090cb101620540bb92930f7e258c4b5480f8c72021403f808311f60ed440749638102020c9d348f180964eea473c0bd017e237e14f802f08dd152e46c8639010a01fc04188bf0a9623ec407c9e104320af43de88130902102c4cf454b91b222fc383807f01061cd446f854b11ce083c39d93bf101d239e0418085221e01fc802863908e223c4053804b11cd23c604280830102433c03f9005032e239e19b90588a97237c46c91d5117e021403f87590a9602f414f801b005e07f446286bf01d640aa462c0bf010a01fc4628ffd1fde404412c88bb12d203bc14286210d6211f421e937a918b02fc31c84710102021407380a7117a431c862896312d20a1431086b108fa10f486a48bd832e22f22a5c8d90c7222fc3ac88df23aa11c4042807f118a3ff447888e70446152c81548f180fe021435f902a91cf01fc0428fef01023f5c0e18ffd00fa404412c89690a960a1403088cf0d9612ec4dd88ba919f132416f80d09177021403f901920223f7c1f183d71176239a2a5c07f010a020c31086b108fa40b42eb866d26f618eca03854b10b21d443df89cc918b1d6431c84710102021405280a30036010c026804b053e0b5c45e90c7218a258c4b88968917b021403f8083032a23c44b18971119e23144b488bc92e31cd4383808501060a14471c62111c611f24b4c8cf043223124b1c9631eae098488c496384b209747b848f1a0ae438c0af8f6091bf23643838639117e1cd423880a9001600040588081010a01fc04184c108de00bc00e83f308020fe42b6822911be3f4486190cb219a028c9f0830f01ce43448648f43088a099c036876f0fe210ac471c5d7139d237e040807f0eb20a8c14f80bd05be028c1cf8fd91faa3f3c37a88c38be2187c23e48bf876a23ec407c639010a01fc47b93a110ae204c240840b11d516de4f193a110ae13c64098481081626920c4c8d92756062446f84f1076a23ea278c80f102220543ce93ab0e0e230c45f85b71322164427889fc8b6f20cc2bd863908e21c1c040807f09a616dc439957103921ccc4788ebb293203b477448c3810201fc08d818e901f4eac0408085118618e4383807f273211fc4c884cb101e16442e589fd0392078c399850d117e1cec3ce818c91bf23640c488e311be258c39b8733118618e4238808500fe15b44788ec3014a03a407583e291e318e40bb897112d24e644c848e387520ed428688e302ee25f447884fd0aee261e32183a092fb263447b497789a616ca480c41111e1237e46c870724b2236431c807f010a120446f89ab06fe271a46fc08500fe18e42408405273224044c848c38c721c1c042807f2af6) (q (ReplayFast.packedGroup 6 0x10449c8821927ca17aa7f5cc292aa21c141468453244e3fac9b0cbe71d4638d49e48e8e9fd704841d9828d1fd5489e0bf922698530a349b084530e0a30a41db93bf174e370c6cb8db52793086439989d9812227629dfc121076e3fae38284531fd530a65a88c2b18520ee44c6536186f20ecc229929b051a1c143ac890526c2431638290c4a6c3263448b89cd2712197c2e693610c3d108e015802d084543165b08c7718961044048887510261202816d0c520594ed6382931719114ec62f391d9279936ae3898daaa757554c9d3d4750901270e9ef89c2880310042f153a58a1605ec2b95399904a145a9cbd4a118694e2e25b846e8fa31f443e988250e761b7428a538998ee3f5c63a4feb8e6a3faa9bdc733082227ce4f98516a6bf104490e5317938e322a982ca3b14823dc62088f70a5fb1ca430a52e18642504a96cc57f24714b464c689c718f94a6e1fc84bf08dd496639a8766a44f31ec7f789bb191127f60bb89fca3b74e2c3a951d58e6a1744943519d8e7e1bbc1ce51658e6a1744a5d516381f20f8a8add56d0ab144de39286fca2331ca430f5115896e170a887c08d2396147c29083f3024a00c2873c80d284d438e1b98c06a1bf0ddc6dc50dd839e29e286ac5b509eb13d439850d1811a147c29083f325c1433e20b93b4a19b2034a5350cb8e021c0c63d50c9a6ce1712863c385191143161bc83671959430e6db836d1a0941f61bb8dc6a0b30ddc6e050578a0a00c2828c71b07821d1a816cc2306da2fda815c137034140a61238618a04b00b400e8136a0470e1461449cb870a30aa488c9cb122140663938756a023096c2fa500f8a2a402e4128842a00b1c9c1ab50018cbe533a7fec66910c13fee07b84f29ff30db46014ff5876e0ebc5404fef94920ecc6174fed89861a7a7f5c9cd111e1b849e84fe9a79206427f3c8250a293f962e794629fbf13544454fdb839e41227ecc8650d513f5e2eb89cc9caf1c5c33487449c9f393c72b4fd589aa30f2727c6691c9d381e331866d1c0d3946331866d1ca13f3e28386fc9df3174477c94a89ee3174477c85e69ed310349ef887a9ec34d843a94f5789c2130c364497d8e0e25f27a1d2cd07bd1fae1d493a687b71fac1ed4ef9a7ca18ea72ac6611ca93ba621385f29dcf198c8e94ee5877e35aa761d3cd0e621c4c6334ebb904a4f62706d54b1c193ab609e853293fb478c2b949ed8cc621824b5c37912d5278e42a889f0e8d2786334943a93ab06ec06849cf9cfe0d9c67d49cd8e6a273a4e5c3a9076e29aa4e3c7330ece270e43d93cc937f4f942f449bd98aa31644ddc703131926c60e9818a9357074c44549a586ce295a4cfc20305ba0a924cac7550ea61c8caad499186f229ca4bec3a912f9263639a85d1139d25f639b8eac92e31c141db812128ed25ae1b38cb492d31c3c38a8c06924f1cdc39a8c16922f1cd475f4911982e0eb452249058e661cd464548fd97e60db462048fb81be4bf247bc221260923d60d8929a91d7040496c48e38e2e544a46cc2c729c52316072940c91870174a1e43cf81be4b42166c2cd079d22fe07988948ec7037c3b148bb8996467245bc2d929c9224ea8691ac912306cc0b64887870a5302442c7092959205606d9316901f12ac44847bd859e221a3cfc05f110918e625195288b6f06f40a6454b85c250620f6c1bf03d913c62fd879e88fb191c913433985ba476a0c4c055083902c632b865b015202c405f8963014902c632b865b015211bc4b1801d014d02a647388bd014501d603a86570312278c46c863900fe021404188fd076a086415e84f10f790266026822880eb062446c880f00ea01fc04285b70c7101d604c807f010a01d404190050a9640a446c80a9019e0a7c0fe8fef203202c48168755067102c6042807f0d6240aa054c54b013201d423e807f010a2364407873d0152205405893112055205603f8083010a40143ac80bd053e006c0fe8fef11c60c0445d81df2af6231223ec07f010a020c802902911b200bc00e829f04520b7c80c87551fde40b419cc74313da086448240a9813201d403f80850a96236431c8471067202a4265847f102222da19cc07f0132020c0428075200a1d6446c854b101e02f414f801b005607f47f7857111c613f4180813911763ec4077833912e102a6042807f204a02a481180b107f615c2058c07f010a409405490230106401446c80b11fde088c0fe80ad053e0b7c16b86ca816301fc04288e3205602b6310843c815301fc0418085200a1d647fe88d90152002c05880ad015e109423e8fef044607f412b829f04520b7c023937b1e3e4e1c43b447d884a3ff4042807f11c6205478f806111264dec23e86210c31224e040807f010a3f5c041900500fa1ad416f80d1037622ea40ac449117d01d646c863908e201d432e450d88de13f41f9852480eb236404c863908e21cf403f808300ea02fc473881480eb23642a580990c7211c4054800b00120004058807f010601d428688931186033c25b84c3097e401c807900311d63f9c47d8f19089201b43b787f124e210aca6b85ef201a51047fd48eb80fe020c80380811fa2402c19b8fa703263f6c2e385b111ea08644ea48c38132020c03f88d90c7211c42a580750a1a1cf440ac46f005e00741f983f9045240048018fe7102a4c44806481580fe020c47590068a1b) (ReplayFast.packedGroup 6 0xaf409c84a11f223e9255ac2b10846035c32d94ff0e7a2ad476b83b50e6a1c149d2845310e6215475f8e2b06ce38942b78cd6956b196c76b8e2c88470ac406b865b01522ad42118bc5145d2f2e9cc8842978b035c39e94ff0cb64e942b78c2888472f145e5842305613d8610b8ad49797035c32d80a905622ad4a7f873d274a15bc5b7836717912f1606b865b01520ac455a94ff0e7a4e942b78b7706ce2f8255ac453156a17445e28411084628a451893e71d7d108e1db8422978b1c1432d8bc51796287c33683b722c92ad639a870517c6289c5ed83b71ee10ac639a80d70cb602a42298f61156a4b84208902b056e4e4415882ad27550ade208885310ae20344099553056e1202970c65b18a228ec1dc9361189d2ad66248a41077202443828ab48adf1cac04694dd280215bc45e944525c200c27b0cf6101ad489e2bf8744815302a44b14f618cb62d745aa8b670ba210449d88b649dd305e49db85729537220442685f281af3d8406b49bd8e222ffa06bc9bd01ae27f454d4a0f954229cc1be93a7141d2f4e2eb866d1dd126f606b8bd3137a0edc38393970e0e489c4e38e58a44f1c1c9138707138d4e9e17f83dea72f271c5e849bd88a6035c39f89bd0dde5012866c65f21992f4e62f8e5b17a6393438383b71da14df60eb888aa47f1cac1ad4ef98196079a3e6c70528a50dd6382837510e9035e3e680d71df227f455d4ef993fa3be45248a2f1daf0ed476b4ef993fa2ada3e6c0d70f9a3be44fe8705157a28ac1da89c69df31f3406b89fd1df248fc1da873f0dd223bc614523f8e6a1c14439884129523b4450e4ef993fa1cfc9cb89a48f9b035c3e689fd14891f3606b89fd1df2114c3e694a914713be64fe8a4091df4efca0047cd90762104427888127220a344b193cd1495035e77c80d702420edc382837f274e3a3c5f382191d461f346894375904a23ba06bc73501ae3be409083b70e0a4df41ba93cf111e48bc406923f0432509c19d840d062633329e7c375276b0d94683538989c6171a1bac3750e6a0edc382888f101a3b4491fd4a9177d0dd639a8121076e1c1422e808d06ea1cec3ce8db929ba05a40bc89e7031648ac91f4375876e1cd4382845310e621541ba8e971d7e2d047448dc3848e370a9bec37f1df33be45b083b927693be648293cf0e0a3be4aa893889df34df41dc873f0dde114c5a994051df14f4627185c2a79f31f45ae83b926c231ea9e4c30105f203429cbd39728014efe3ac890ca74f500439f93978eb21ba44865389911e2034a548c40a6fb1c14447880d138e52a4621537b98e619b463553618e0a271a982c48128ea17aa3e8c0910fa1035e7b080d695372a8c51e8a2115362a7c3998707076a223c40685d1043217a2968c04d014d489e7688e4aa33b0d9c67050cd85c61b2a862c5e705624e9a815c4110e0a21d4447898d1026203424082af2aa51f46382821908221f44240833b10221b7c4394be987fe53225e3c121076e1c145e38bdd26f62fa27f5cbed1d7e2f927b8c87310aa3afa76bc7051da308648ea4ecd86da2d3275fc5d70cda18d2753c5d10e6a518a55ac875102612042048c3881af035c8ce4a9787720ecc5a844238822174439a870528c502a621188bd015240aa06bc423117a02a406b8a97156a3a9c8158a9e9d4f0a3422989fd14422a6c1da89ba9c330ebc1da8b9c956b0a342298c4518b231542e8939110a620349cb4a9781ae0a3470c8707076e2ad43838759051a4a6c2298a969c33114c14680d713792ad65e78e5b1c364f247234a978e6a0edc4dd8e19179a02447eb8ebf0e7621d4722865f0f7e204c30c82bd090218841098b28937b2d5c1dc89bc922f2034aa940d793fa035c3ac929b122e27365228abd14562a5c55a8733076a08642089208922f0a342298917139930a61b38a16922f1c1439f86ed0dd21bac2b98177122e26ec9c883b510a654dc8664917944e0ed47eb891724b62aca4e6c28d0e7e1bb42b981772609035e4e68423117a02a4146817f0272035c6148ea7076e1c149b047cd8e660c4c3e64ea7851a114c7534ecb89860342753c121076e1c144c6873f17c238ac0488eb49853114c4828d970e0a114caa8898d18f5035e14684531852048438280a90eb24a6c06b4dc38e56243206bc3b707a20e2c39f86ed1d4e3b447658ed71d6a15cc39d805f096201fc0b4879d03163b341b381ad01ae0b449be4c29920a30a46cbcb6107724312614cd97077230a26cbcb5d1ee22d52614c70525a1273638280a90eb20a3494d84531852365c4e68dc1271230ba4e6c7051b860ebc4e68abb1d4638d4747817703421ccc2088573022a21d427b8fe6939b26344e68917156e17342eb865f02ee3fac7444dc3a44e32226cbcc290e0a108c45e80a90eb20a3494d8453277e4f3c9e88ba71b86365c53e8db5076a1ccc0bb81a1082221d408a9398a7a31c149c4d3d1076a2e6c5d1938914354f464c689cd122e29e42e685d70cbe05dc7f58db2a79f28dc815c17720554efe61480a90eb20a341bc87052536114c482922716c229141d88177034221d42b98115104a13dc28952278e0a489c1d88b5d16aa28549c4c411272205dc0d088530ae604543c784f70a29489e48b89cd131a197c2e68a41271205dc7f5c61f0de615ca614c28d08a630a47f58d991b8230bc6dc8bab0ba2))) (q (ReplayFast.packedGroup 6 0xd9467e54bb875e0ed45d6539388f64e4c2d954ad83be0f8aa3dc6690d5151de30d861728eb131c21d5453819648caa1ec28d07414efea00872d277d50ee383888f10e648bc3dd833b057a023ca3d5419851a5002a06c219076a4822a02c7430d593afe19087271d7d11fe269809108fd4f9e01883272a5d4f662bf924aa62f109c4715305a7f64b864208881248d46760e79238932b26548ed4b7b8e1e1c5468a46df85924982158c14b0ab502c61b98b7a80eb01d438484fd0ae605e40b48eab01621cfc15886df17bb32243cbca4516c22414645870f0772490a36fc6df06fe2aea36fc6df06fe2f9a36fc0d717ba08641db87970122046c36f479786fe38d236fc707031e1e5c3ce922f0e761b7c19d509b8e024c5a811c2f9050126461da821913213ef60a18fbc9fd7064c1f04fd7876a28ba75fd3bf073939161d783b5175538b63958e258bba1bf2614c04b178703ac04f4b798e52159a5b7c37f2045092e37b86f304952ace1cf86f50c3e1d641d04a59876e0ed45134859899e16ca429d1d90e6115be19088848497092c30f40d78e124c9a058c73500ea1c2422984fd1d5615cc0b4873f0cb602c406b90cb1492313c5b2955125c1035e058807509fa3aac39a84530e0e035c5178ab7076a08642e8888f1376216414683132802297206bc0b100ea13f42b981790e121cfc158865b274a035c4298a590e121cfc32d8bc929fe114c5df8ab30ade0d945be4ab3881617449f38fea94b301d405887090e7e196c27e857302f20ac406b93cf10a526464478859a45e203419d902b0bd5215e202852490a713f42b987090e7e196ca7f8169274a114c5f08e2b10263afc744856f2769204e42c88570f3a204c429433586ca337206bc45317da38ec74b821901221744982840b1c2d02c603a84fd0ae605e4384873f05623aac05880d7142a292c4c88a4081af02c403a84fd0ae605e4384873f0562196c0b4873508a6035c2e8833514b22d547228b5294b3114c03a873509fa15cc0b487090e7e196c06b89918e02114c50748538772467219ac65b16ce0ee462885d10e021cd4447880d2942310a06bc70116ba3f5c62483b9213502c603a87090e7e196ca7f93a51d56114c06b899101620cd42b78c290e121cfca7f865b274a3aac4c880b10e021f4219ac33514b228a219ac7010cda214c19a916494b30ed410c89bb10a60a34a00836714b102c638087350e12114c51383b510e6215475f80b11565264627e857302f21c2439f82b11d561c045e140d780ea035c1db87010e121cfc32d94ff09fa15cc0b493a50e6a114c44788730e762034408879d06ce26442b78b790ba22dbc3e894a116d92dbe38087d116dd2de65bb919d19ad264639a87090e7e0d9c38083b710e6215475f873b0f3a204432d899113760a34a0087d116f12646712919d17b5035e1db870109fa15cc0bc87090e7e0ac432d94ff02d24e9439a84531c5a035c2b7870113214f5608a818e81af0edc38080d7051a50044c8c7d1132138b671692e117c5426e439873b10221e7484d539789fa4e5a429c8531d7d366e6cd8091175938ce38787111c654f3e38387d0a7571ca437e53998f2a062a9cbc51f13ee0fcc9ea52e190ea02443cd881321352fc61b98bf0a33b024484dc481031e40ae20281150a493f5e624809116b93dc6395952e9daf13f402a80510a493b463368ebf24ca50ea507ca0f138d399e31a92652a09391620593b09c6f3afc9328ab49c3708645bd4d9f928a529a6cbc40d295225164a28842952f2a5c50a83b1146d31561d783b7076a286a5eec37f1d1d2f3e208840d1ba52f1e20887cc978b10342884bc395721f445184b75870a30c255ac66d0e2e1d1254fc36716e9283e2e893cd10f620f442885e9055a4e424d2c3b50432223c4069427081a385a4c8c36716fd1f461da8ed086630cc48f0473d8122064215fc0e9013d035e4dd8fd71d1501d606b87d100e902a61b68b9c80eb01d406b865b08a602a44d2873d1cb6386c3998a9f179e02447238219076a1c1c43988750f7620443cd82bd057e11fc14682e3099624040b4818d0392171c720909b07ca367a39ec9a501ae196c05480750e7a2a844c883d1141d27362978fb68e7b1cf44d283b70e0e01d47258ed117a11cf64d2807501ae0edc38393a50cb653fc39e89cd1da22ad2429c853101a4fea55ac73d29fe196c9d289cd0ba20edc39a87071786223c40694a1176127361db87350e0e114c7268889109e3afc722856f2339269606b865b015201d45ab8905188a28f41dc809118aa1c0c32d8c4508a621cc4088481081630d245bc0f1116d01d606b80750fa33ba415844238e6a40aa158c65b29fe02343aa91db09861a2447380d080eb035c32d8453015201d44e6865b0e0a0ac42118121076e2f1c10c87d11c6e1ccc4b8c873111e210491788bd86761b8c2f447d1876e04843e84423920a365a158c7051c4e3a4463b8bdd01221ccc09083b712e221d40b4882527e24fe4733407588a61cd41588423076a2ad481580d70cb602a403a82b1084653fc39e8ab708a62ae41da87050e6a21cc42a8ebf15664e94058c56f134901d655a82b10846035c32d80a9016201d40488121076a1cd438293a508a621cc43a89710f7620443cd816908fe06442b98901034e038c1ff828d0eb222f42378fd70576) (q (ReplayFast.packedGroup 6 0x4c9c755528b8b2e52c2246c177091a15da927c3212a513f6698885ca9d570c6c19486fb062605dc9ca85770b1e11bc00e95c09ccf005c09b954a9c6f16449ca4c6f8cba1cfa5ffc58d28552f6641e8fd895671c6438d8cf2953f0f0494589e082df05bc1cf49cf881a375a47fc59b0ea91e663cc874e902b198415644e5a9ca0e72245c4e509be0342189c31312a2122c190831b0f730dcc2cfc37f17f9122e189848b18f6254419083132769122e18d957c8627254418d832109160c4c4e78c6c8627167c189848b12a20c6c19488148b3f0dfc189c48b12a20c6c63886fb06262f64188962686271ee4245895106420c4c9e78a9e86271ee4245895106360c845fd87152bd231cc2e886f90dde1bec0bb93950aee15ec2298ee7293a31bc32f831326f5122e2cf837f0b3e122c4a8832106ca344a2cfc9510636122caf48c890df6585ca29448b9d56589447f8951249e0dfc37d942b0b3e05dc2bb848b08a615eca2d959d0ba20c8418d90e31cce38dc773865f06e60c8418d890717fe2acc601524f82ee254437d857708a65894a15857b06360ca4aee924f105e2144a1e93909d5723fc4a883212a520c8418d8bf095671bbc39f8329064e1be437a812b006210dc559861503261afc1f148ffac4a1ee44a8832106360ca419386ef06221bec75581770aee56742bd859f091604acac484530af651b4b1388ff006211845df93931791589e2e8873513231c0c4c8558988a617446028c912b12313c9c98c40ac4b254437d81772a0a514a245c5250342122c28656238dee13fca3b56218e521bf4a96c5db2a59587e2ee82410c3520561b9881517f52bd61b98af4ac3b1054292561b80aa1074b0cc02f044955f6abe87b896e30dcc5b8561786e64efc60055f1870e2bb25f8c38517e1560ea949582aaf715ecad354bb843e0884018523395da0d9c57e4ab586f2310a4d2d4bb2af51ee6af495af056e3a5c5f08e4b0e0a254437d86ef0df20c6c1908c7b076a1d9c44d8d070e363a3c0bb93950aee15ec55a95b10e8a3a24749865f06274c9c94d8ab2856f57a415b89510df61bbc37a86f906422df45f385d112062fb40bb93950aee15ec2298e3717ca48cc1d082df051a1d643dc861f17d64c9c94d42b78626575caf4895106421bbc18886fb0e0656bc4d282b7076a0864211c73b0fa6047c19d42b7980a32242e88177272a15dc2bd84532b12313c20882b7084556269938c8d287a1ee24d2c7032b5e32444d28ea2aaa7196c24f543b88222f2caa954138cc60ab2932c50528250c4eaf48bd12bae3174189950919c90c4ead78313076a05dc1d0828d28752056a00875911de1cb4ac447b98cc656c493286368efb0ddc62e40db876226ec2e887031112213c31b84af111e2034a54876710ca0ba4af887b91d4e1abc10d80db102a10443be84d8abe357c441f5615881a33328ead5e32c2143165be836b17550ab638182ad0ece22248ea8865109e1aac15395f4856f0adc862863a85670dac6c642ad8566219441e885128e60ab4afa551b8586546ab09cce506d6368248bc7030e6a245ab08c73123b251caafdc83d103e51ccafd8512ac1f0e14656560d88a64e427b0c2191ec1582e344922b295a0342b04c411081a3732b03c2eb2a7a51cab02c81f27f1580e04e81a2ac031ffc42155ff901a20c2afec15b0b693d867b08b66abf704541078342a727133c2059392937f134c44542b38ba21aac15482b3137e57d2ae6d5cd2bc620faafcc7031d4d57de33195f4a8770864a1d49e393c657d62e88636abe7086415e95f1abe251caa29c177272a15dca299594abe31efc42247b987620ba43dc448d891a067aa75c4d529d557be1179146abdb1354a4d8fd8931321cc2e88988abd708bc2fa55e982ee5412af3c17728d1367e27c8d9e922f245c44755e5875e0ec45a955e3841e4832ac9c4112b2557869ae8442abbf1c0c8ea55dd833a067c0258136abb70b84a6655d9817e16b2aebc1772abd575606684ecaba7109c8d655d187062bcaae7c10d029d573614693a8ab97141489b55c98a0a1bf2ae1c78f2b85571e1ea8a7eab87570c289486985d221a2ae2c1152475570e08a8340ab8304dcad155bf8afe395a436c83510d956f6ad195bb809e0682adcc4cf26f956de17486aaab6b0b6c1ef55b383f6186aad8c6630e361d12ad7c7330e6a3a8aad6c4c108dd56aea3d9421248d3fe67fc8c2cab53132c2bd85b2ab4f197c3a755a58dea1d42ad1c19d034203a405155a180920a12acfc6d70f9956762d0942aab370ec44474e459c8a30bc1d88b6499c71c543888ce2a3d74bcc8f55599aa9231041bb8d8ca8a70304a2955978976117424b5595898216b2ac9c4f90f99564621d8618ab1f139c24d558d81120e7aac5c70f0e2a1c446875589a9ba05bc0a68354ab0f0dcc5fd55858bae198431b4bf98e2a1c4c5fc5583980a0dac61755818e2a490aabfc31b2afb04b41a0557b98620ec45b355798ace147aabbc39f0742022cab555738112022c1d0546b816e03040f7946aaadb1344241556b864e0ca4018554b8112021c0d0552f8e2a1c4c657550587420e7c04586f52a0954a61bb9528936b26d43a9552986fe0d9465c5513833a068407481eeaa1b127407684f2aa0b48cc1d094e585be1d4223ec39d08fa1bf2a71c36512b553261f9846ea983) (ReplayFast.packedGroup 6 0x53a41bf94e2ad9b037403656cb89aa41cab64c6f512a1473625981f523995b1e324846ea9db0c541d48394a26b0d2c89a5305888e46824edd4e31255275e39694ec93a71da4501475f8e6e0c543af494986221d7a48ac9db06e60dfc4a4891529da435c395820f13a64c144eb53f785c60f7a7fac6112c79089e91d822693630ecc4d84fef9fea3fba8a6c71727ed231616488c4859b06c41664c558cae453254bcc55152d523632c948c9af31ccc6bc50cb8e0e432ab62c1010b6d5b0e3819238a6db0b6c9b656b7869254eab1fc5f121da4a0c11c51cd8be24734a6b53538e061d9a820c70320812556b5b89552d59486e0299352a35f0474a2a50fd80a6486c0994955a68e5b0c4aa895319de5b1c2748cc92d8a1a1c35b86810b3a342c220842719de5adc8d691af21fa1594a999671216605640aa963f112a4192b63d6c50cbe344467784cb1a261aa4a10956ead8b16443aa56c38b3612f425b86ff8dfe1d3a34bc7230d2e1d429bbc3dd26ee1d52b60c31f06815aee07b929ead6f5aec3a996bb12aa254c2cd96b72d6632d2b5fc20f0bd95aee68996bb2d7b0e1465a56bb8b22344c0f18a5b03ba07943918d0b0de625544a987550d0e491c43d96bb2ab615c2b5dcd130e021bd41ce8ca32d731cdc9dec3ad0ecd1a1e34393bcad6f0e1468956b588ba15c2088c1110ae95ace3a8875307c20f7cb58c2db28715abe0f283e2ad5b16442e356ab83a616d244bc89727992b861bf838715c15aa605e80bf0d3d5a9e06580cd0d3d5a9632783390c3d5a8e043808d09395a86044808d0aed224e4498f98ad3f051c2ab969dacc21552b25d6412c954bf621c868325f95a6e4c28377125d5a66395824728ed039e07380a2ad2f47fc0d1516d83c64f2a875d0eb22da0f648795583a45a560ab4ac6f90de20d62773c70f1dcd183e30786fcad27078c0d156918ae215dc9ba81c301a157260298136a40b48146e3554d8a0a100a755c72d2b9139beaa68e6e95b744947cc825d2291221e755888715b55a3e1c3968d86e62bba889c1a3033e048c8894397851e0e5ab42c28f057159be1d38b4ea7a716349f84d798e6e1cd46bc514d8cf2193a7e7c7291f9d44763b3857b27a5444e0448030a0270ce4b425009811a59ba7f9cff3229a404c157911c9fe73fcc15382b520113fce7f982ab22255a2e1e083bf16d15a261df8394ad0f12ec2d656858c3242a4901558982ea5622b41c2d7054152ae28194aaab2342a4ac85681a5ca15d2b3cc0cf2cf159fe16b829cabab02ecaea567d83820532b3dc37319514abe06592aea677590c99d5679817e0c12b3bc1fd054559d61b7967386f630123bcc77902c6055c79f5671838204240a5566f87e600c2af8c37f2be159b61da83a9171559ae1d583a916cd59a6067829caccf593c5b256658a4a598e37d83409dcf55347734adb86fe0e1c56d5595ab2a15dab30c4c508795936b268beca40b35f41dd8d1aa2e748141aa517187060db457e4f739ee645c42239172acbf4d449a586caacbb56b42bb565b82e215ca698c3ab076234c2b1dc72b2c821bf2b15d62b2c7559661df8c94acaf213c31b565587e25912b29c35b2ca3043437e564f98360a3c644564d9d460a3c6be564b8e5a3f3ab24c6530cfe0a72b23c1230061591618e831f006159061919640ac8702f405f86a2ac830c94018563f9e8214bc7c7563d85c2093ab1dcd2f078a32e2b1cc4ed0d9158de6bb866d1ae158a63968507064a1bf28b0d1cb006204942904c31a2c21cb4616c6fb06ad2dd66188b75185930c66e3837f18612dd61bc8b74a0a34144b148746a1d70f4c1ea90eaac6b0efc1d38392ac671cbc37e4eab9d56221c1bd8b12ac6358c41b5838115f558c665c836f162558be69083c5195958b61c28cbaac570f04b14c3bf1949589e0b8857693e305244f85625820a041c37e4ab38e1e2acab0bc32506ad57a6603837115d957760fc88f4ab830efc4f05529899e54a2ac4c50b0ae555f62cc81490ab539be3888e6eaa5310248cf5395a72a23c4a7fc50908dd2ad655a8d8ea8271cd4a094e67804a399aa72c4870e7d52762068ea6a1531ca430b50a590fa4f3206dc96b01b52fc68548f39089242924b5c839062515462ab93450aa1036e4a8896b01b60dfc1908bf0a8a70ed45cc542b86ce32f2927c5d1294136ae9e6873106f236aa68cc70f0e2a3462916c37f17e141f60bb8576a0b31974928502da0b232224b5d50912d53fe60c9839e9dcf1c5c7364ecd84520a0a755c887185d30b683e8c9092d7036cac147d18b86172c2cd93c48c6b0fc421f448d8ba218d215bc289248a0a0a06dd57f0626036c4a886fb0dde1cfc916831301b62544377873f0df6078c246865c81b70adc4a8831b064225ac4a88eab205a2544190831b056e30b41bc80db0fa250ac5b147d186f21f4206dcecd062605fc06d8ff88fa31cd43e88ff8985b254418d86fb056e0c4c71b93950af6493c6168ee7186140b615b895106360c84816496b92d60db41bc8c0092d725ac615543d86e632aaa15cb6713da0f4c9bd47d187621c0ca098ea7081a310a06dc7350e0616bc1d880db055a1f44921828d0cbe500494b8bf8a8471c4c92153b58e661cd472d5393a9760cfa9bdc66328464f324e7c411139d48b60bb857729fe51bc0f193950b26163c9164eab8dde))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc26d86311032200c22b5795868e1ef209cc0530271136e23984daa82f0b3ca0b56ef82f2557a4d5c3b3135553be33c96eea217442c1348f64953b2a7408f8a42a1cb047c08e8a4a961f41dca7790e4942328440eb81cf1419284658781cd14215e4eb2b80d0821f043c0be579184322eb2b2cc3c12cb1368e6738d5d0776368abc7c3b3074e298a794c7330e6e3512793c3b1076628723c6c78d1e4e3ca2bc6c0f104393e2e22484451f155e2e85c815b22053f4e27d93aa92130bfc14548e5825a552a46dc8e512120eac46d490f874e0c5c1dd8fd291630de448748af91620edc45748b191620ee446d57898e0248e2bc3c08d01164c7abc2c4d30b71444e43a879b031522be1da88ae91cb0ea41da88e492170e141bf890a87b70e9c1ed493b870a24ea4e4d45b029a0d6200fd46d003e021c0148025002e009c889498593ba51b44e480c1003e02dc0438029004a005c013898503de075cbc291138266444c09b5785810e02240cd9047023a2302b40c57b2949595e06280c1011a0224b4051658e064592ab1c82108354cfe37a86f90c293d56b42828f2cae1eda78dc24705113c66043808b1e2f3c647aa8f17054e3c6a7aac2ab055e3d527b3c6f52ac53d4e05b933e929b0314061808d01162532410c08b0112208278ccf191ea60ad47b349f593ea257a210c029002e51b421057838a0615e2712c7231c495e0601685092e2715dcb89857090a7214ca53445d88ba5dfe2c78570aefb03ac050577b87721d9abbcc45309195dde19b96ecaeeb0dcc66557738c3e188a8ecd1d927f55dc61b08cccaedf1034acc425d8c3e18a211bc1f504ba08da558c1e30b89127e24f8ab0aedb0954140576b8e121c2c6f38c412ed30484548576786f230dabb2caa1023e2922bb1c2f904860a2292fc0e524bd5d8618a828f073142a631690a8abd71c7caf552c983764b22bafc1bf037626d2baec39b0ad611f2badc21528e55d6629c9202aeaf589401855318aee54c42b8568587565a129e1d3df27854c2e00d930aaeab012c053564bac9600c2ba9d4a5299e0f841ef96b189925ac2ba8c46511e15d3e39285ab0ea5270e20489c2a263070c1cf461da26218747ac5131a262098412e911ea263442c133913081cf01640734c1596be30541478c7e81cf016c02f8f3a8087010c073574d90a652a2ba5d4790aba5d26029851e87270f1418b839298ab176462a52218cd21c5c910574789c6125aba2c67926fd5d0e04582df2d755d06882816120d930b63798c2cac3f1ca4b0f96f100615cfe6df8d29078a32ca0afc4b302bd5cf634c869d09921d4ab9dc2df05495ce625c8440ae6f091c14157358b8603dc2e257338e0a1d9ab98c27307b95cbe0c381852181084e109821518f55cb64f58903043224bab95c63113415ca60ad81651e7d5c9ea22829cae4b180412757238f920bb2b90c3f708395c7e07c84eeae3b0fb4255842aae371c543898cc0ae3302ec06684eea99312dca64571788a615c281bc449206d5c560be970d80325c321cac31707295c4e0e1817cae2307140a84f2782c207243c68f269fa3020c0408fd0a4bf0b2492f88c48f5f07dc15387aeae1f3ea47d187ad1f4d387e70f814319b95c36016841c865700bc016832aae1703c41f2432b86564ae289ec08305860a9c9305129a25218c489e5135869a44d2b84c0f300f12aa655481d714f55c1e10182dd0499544ea8981bd033959f6084967ca64705440a780bb26455c1625f83f908855c0e11192dd2e030c6402883408457002c008822a94eb075c0e78a74adff0fccad656fd896a12a42d94677896a19dab7dc4650aed5be62c885728cd719ac2c18744adef04040a751158b1e44542b84f439e864ea2b7ac2e30d5d136e25184daade7015411456f18bb610dc30d4ebb89f23aec28956ed8e06513c36a86d3250d5ba6096923a955b083c86b4a958df61bd42aa4a77825a27da533c4d10816289635489370bcd127e5088a77274e29dc24f96e91512289432c8a95155e2ab438784d114ce4fdc3574a67a772219a512caad154e2aac3318a2514ce5bae43293f70d55299e41e885128e657d410c828f147e483453356e9955e1c3c553820f279a584443d8aab107a19642f68a9508162a22a9ed3f72a79127e53b96ed2dd228fc508849f07bd295642985ec893f127c553820f05c609ec17f826d155a2abc52a96f12dd52956a9e8aa90e1e452c355886510c620f48e885e90e8e17341a486170e562952a9ec6692a7a4feaadad14d2a7f0d24b7148b9848e0d5224fc65f154e2894110820f0e662a24b798aa9155e4e9c55695b5117202ec06684f3013e127c17183dd2dea06f413883552dd5127ea9f84050816127c54a56f581762abc15b8373048e29524e9c3dd13a6220245cc65f117224541ef82ad05fa2aac34680d0ade74fec4208881248e2abab78c65f0cd2198c5548aab048e1cacb77c5d90c2d5bb655796e9147e435cb75c37314a95ba61bf8aaeadcf213444f56e588da15c2b71c9e125124feab70c0e5094e4982b6fd29307295b7602a9008adb716849b949898e062622b6cc737039e0eb444556d7837605f23c1c0590f055b5630291e8ada7022c16e80d0ada312ac1f6842884170a8414e820b0c995b3e2e88990a9c719ec327492ba9c624aca7489069257538c1b9892aa9c7) (q (ReplayFast.packedGroup 6 0x3e740a28fb4847703bc8fa8fa32a46095c7d596b7252a1f1413f8fa907a623147d984b90f4e20ac0de932523fa00742c5404787de3e940239522828b05140d4c15d1e2905161e982c705c606d407781a9248a47f403c8fb71f46005c00e823b0fc605141e680cd0e8610f47dd85ff0c220a0a11dc257252a54ec7d281af84ee3ee20a2c06705c60b1c1e983cd0e863eec263934b2a4e0344122828281cb0074a3a404781de47d47d182572d6e4a543e287a724221e8c93c827f1f520f4c1a482d103ea011c7dd80e51f4e022c16f8145019a06ec0de8877035e3e7a0a2c2df011603bc03097431f6606cc06840e5808e03bc8fa8fa31d663adc153829105de0bb41c680e528cd016e1c8816c801b3eec35384a901ca17bc16080cf0a5253847ce805b036a001c7d282dd1f4e510c41686750e865ec2003c1b500b60d3c00387f50f164a54006823a800f001c0048144a9c310dcbd052c1810607e47c894e11f46095c13092c11e295ec67db85391f69594608596509037016440d877ea4d749ac03657a582963e724e6c5290a5e27320d7c1af1f3947c625391f0a8231814a08843cae4b018407880d0a96f056c7ce541588923ecc2dd8fb490070b841018649053d1e06317970e8c7309ac7d484f11f71136695c941483534bd42de8f4c80f7017c251808501c6136422280771f5a3ed47db807b1f52205c0d487f50f024a544018638835306940d481a71f3a3e7c29e810902991366071805f09460214a8e8fa9102e136440d87f4a84b4ac47da540f8c5e116293ec1c50299237e35087410b11206e0d58faa89b3136490c8fa289b30b8c94a81c909b20f6413283dd160d18e690c8fa309b2535431c8fac89b3095c13b84d880ef02147dc84451f5a01ec7d488170f6a3e8407184a500be06b43c3926700ed205e16082c3058a0b247d38fa51f76080c13b972480ef11147d68fb9009201dc90c825704ee3e8c26ccfa504b35adc7d541b384b207d416284a500be039405f84c909863edc7d8808503663e840d685b10efe205c26c8445043a3eb226cc4a509b20874a1241b3810a129402f87b510361fdc94292670fea08cc0db81b3068e3e7493e8f9e9037237c7dc44dd8f6a017c7d480e504ce00dc036876f0fe249c426e8fa5058a07d4bd582331f760d1c26484c31f6e3ec4a1f96d1036e06cc2948f9d28163e7a26ec7b51f520394133803700da1dd440e87730f921dbc3f884a109ba17bc9698fbb0992130c7db8fb1010a5b44294852f1f3a59f47cf8fab0362206a969cfa904ce039416497a70d4e513417882a71f4d137625080e5257e3ec42618fbb0d4e003e00784dc939b054c7ce43ef808e3eec07782e10c0209dca07404787de011c7d443ef84fe548a023c0ef043a3eb41f4804723ce01c41f78fb2808f03bc10e8fad139a011c7d192691f4a09dc03c526984b24b4c2f887f724ce53628e6d51d1f5127360778529239a3e744e6821d07d23eb24e6c0ef037a053400c91e700e23ecc1f7827f1f51237e1f684ab2da210ac46f8fbb0be23e9413b952291bf14a446f91cd1f3a06f44e651cd8a5214bc7da8fb725ea16f49dd8560939b03bc0a6967d02a252dc00c8f9f068e0b6c16f82e123ce01c47d48fab1f4e3e947d9825701ca07e493448df8a5203342648fb70a5e3e740a6801923fd21de077806125be03447ce81bf13991f0e06f806c8f6b11242228f1525ea3eb21f7d1cd2f4a3c521e1c2df0986192446f400f889212cc43b92bf085e003c7d8858107de3eda179c6310586020c14982a70f6a49e43f487c30f02505c1e182f28f43020c3d057af84b209847dc8fa31e2a5eb497b8fb2af5b3ee4bd592191e295eae07282d304c25ea6224815ea9931214a644811890a3eb2405c56d1f6112060dc81b109023eda3bbc5ff1f7119c60ae8f9c890315b47cf43ef8ada0aa67cf81b11f55003e1f68fb107d23eb4007800b07ce0b2435380e5094a017c3c480b50f0e4af43f487930f6611c415486710ce617c47d283ef1f6e15b47cf818902da3e8c1c5829306723e9a1f7c7431f550aa61f683e907de004400580e5094a017c7598eb70902202c408884f10e618ec1548777074e546abd3cfa91f725e9616480e504ae11240af8fa50d4e09c47d1803700da1dcc3e482f507a63eaa8e6c2c90d4e095c072827704fa3e947d185f1239a536422292951f5a1f1497a82f507b23e82bd1c53d1f695e8621d973f8a823ed2969c5f107d212cc218458b8a5215340568fb709e612d43a181b90b1517f6969855a8bef17f42fb4f958e4e1d4433d88ee9f133e547c48449233d3e5622284471f295a2e19f923b240b01440994c2198420dfc1bb8d98984330841c28c4ea0f70a3c4c44ee5af320eac1d88c089ae7099c8924d0f9dca36e2650d73f1ae60eec6874bad9a1236ec1dd8d6c972f2e5c65883c51a4d2e5e1e083bf193d2dfeb9f83c1077e328229ac53f0a6a1bf234dc69b16d62e041e28bac8d375a2c5bf83bb172d094e34d82529e9f3d3c0ae90749f8758ac9024fbf9f7e0abc1538fc29f7f3efc155907a8d371a6c145579f82925e763968554af371844a1b5799875e0ed41d48b80a0e305940ae9070a0cf5e6483384771f655e6623c84731f61206e163878289b7037c40d84da9feb131c7fa8611005e110aaa0d5411d115e5e2cd934c9033) (ReplayFast.packedGroup 6 0x499c94282730a525cfc7d785f1086200443c2427382123e7c04082d5036206bc7d2805d05de1e1c4169267005a0f1c7db82730be210fc7d742738e8606bc7d2810b02120b5401586770c5e0a947d394c5068e09ca1e3c1af1f4a01740848f9f01020b540d882ef0f0e499c01693491f5e17c41a495252ab25ebc1318fa31f5247dc78a42ef8216042425a84b3095e3edc7d78fb10a8a5c12167c0af059e1ca4395815084e704247cf81af1f4a042c16a802b054a3e9c1a48272859f3eec0848f9f036206bc7d2805d0102043408582d501f600ac75a86fd0bb20a947d38391059e0b3616680b4859f042c084802d096a12a42598fb71f663ebc2a291e4859b1e4c0b642a5873e0a92139c1b100ba02041468391298a0e9465187a7252a1f943fa866f059906be0848f9f0102043408582d51d6a0bbc1a383530dfa3eac0d892791f5e017c0d782470c1217647dd860f133e12cc7d3839104e61e1c3f392f907a20f4c1ea8fa92a3e3e82139c99f1f4e00640108025015e034c06f80d100e23ecc25b8f151f6218e43188b02835f04240868021004a02bc0d780d301be03447d984b7097615e20d7c02b049e095c93c8faf00be04247cf82ef1f5606c4085810d1d6a0d4c37e834701020b540d78fbb059e3ecc25287870fce0f1c1e983d51f523e84a2482730f6a3e8c78a80370f050f1e0d882d500564be41e38fa70716191cb9d42cf82123e7c17783471f5649e47d7802b049e06bc7dd8021004a02bcb5d84bd1f42034407981651e2906be02f81b101020b540108025005602bc2598787016a1f9c3c9882b035e3ecc16780d1283a03e47d08fa907aa4e0497c838b053a3e9a167cfb3096606c416a80fb1d663adc25d8fb70e8605ac1e689ab0b1106be0d78f15059e5e9a93cc10905de042c0868eb506a61bf40a3802d0c165c1422184c50af147c630586130df90bbe086810b00560bbc12a4f9184e23e8a177ceb5015e054439486fd0bf63ee216ac02b1d6a0b047c882d51f7647c412a82ef1f3a042c0868608a3e30b547dd8f911d6a0c948f8850b0c1147c67c882c10056093c1678fa9058e3eaa16ac2d51f550bbe0ae82ee80ef112403b8f148c1f0c94084839e8c1318243074f919f4a0b461688faa8bef17dc7dc42059f223ad410282070a6a3ed27c8c02f087d092e191824b1c593d4e25484b3095e3ecc7d78fb1011a21fa47ac0f507dd237e13096cc911b17bc2f88fa504ea51323b0c0f929cd184616d929e838307042d8c1b91f550b3e13a8fb88383112406f84b300be0b3c041877f0ede07042d885f11f4a51247d180370c2201b22d8c083059e12cc0e0805f01be1e1c93387890ff21124057876124f210bc7ce85290c223e94bca81508383017c06f87890ff2112405785ef0ec249e421782571f3a14a40a6815104d23e8c91d9566834b203c7d340e181c23e940a2c2d904ea0c22070c0e11e2a17bc25280df00be02bc2f88fbb09920b6c34e862f1f56038c96680d11f4e02240fc88f51f3d038e031867081c302bc023827f1f423d4c03d8fb109824b1cb928fa505b617c47dd40af815e3edca088f15028a3ebc06680bb23fa3ed400e930e815f504478a80e11f66037c0a28faf29c23e940d280cd0176129c92291fd1f46007421e85ef015e3e44a9140af81c23ecc06f81451f5e53847d280cd010a02040578fb11f3e0fe40e08f9d1f56001c294843a81bf037c0719742828b53847d281451f3a3eac16880e11f6606f47d080e3111a3c5422484a511be17c42d88fba91bf098ca6f45b181c23ecc0a28f9d037a3e8407184a503823e7c04081a529c23e9402e8fab05a207147db85b1111a3c5422491f10d4a02d441580cd019617bc46f488da9c23e9402e80e11f6605147ce81bd1f42038c25281c11f3e02040d28fab05a21fd494a9285017622348fe834700924c8c7d6852926571114995488da9c23e9405d924500f23e8c12b953a828b22340a242ef85de3c52446c0e11f661294a708fa5008e06ec0df8f151f3e3edc7d580df0a5e2232070c0e11f71230e171828281c3504478a80471f4253847d297b31f520b1407088c2af6702ec065827f0d860c22461d4111e2a4bdc7d180471f4253847d2815b1f3a07040e297b31f563e7c7db92950102230ca93c4b12a4e3ebabd9d4e11f4a3eac1a49558aa4f12d42568fbb1f620fe4a93555b8d7613caa70d4e11f42011c0de955aa9c353840b281af1e295e8606680bb09e5037607080dd2e873e840238f14a9c35384ba157598c0a093aba1d4111e2906a67ce878b0351556e0d48f9caa4747347dc54e1817601e2a08c1651f4206f43385325896612d42578faf1f6e5d647d852798a5e10ba908d3211f5921de0388f148fc7131c221478b85de3e7233acae506fe2d02308d44904d23e8a1e4c0f525bd0e3612b827704ea09c43008f151f523e8c01b838d1f5e11243e1876f25321f841e4858b89ba0fbe0b28fa087933ea417086a10d3a1d0431782931f4e47141a38fab07a60b1c1e4838b06710e3601b86010996131c8f4838d1f5a18bc22587c30ede4a643f682931f4e556c7d8906709460fac22b438d85c2131c34e42ef808e05160ad8fa0808f3ee40a28faf008e3eaa0a2c0ef028a3e9413b9411003a01c20a2c0ef028a3eeca93823b803a47f20a2d5231f5609fc7d483490476))) (q (ReplayFast.packedGroup 6 0x17c47d780df015e3d4c1e880471e2a01640d393eb098a3ec47db80851f561d0c0dc80b50f121f943f483cb0ce6505c1c5862f2d063e9a0e0c5ef0c4e3ee20d3c067034e03420d9c5ef015e09cc7dd85f11f5e12e443f81a7805210f2070c5ef1f7209d407092d51f6503862f78fb904ea51347d380af03663eec16c94b5034e3ebc0238f1509e211240e08fb701c2130498f8fb10c62011c78a94491f4609d41348b20836709d499c41a785b2081203dc237006e49aa03cc2a705e1011e0238fb880bf03c403c40478f1602ac29480471f664bdc1398fa31f763ed42a0951d2e124b6c7d78fa904ee3eb49348fa4808f02ac0238fa100be06b40d38fb71f3e15347d7807b1015017e02f91cc8157016c057814c80bf017c7d7805b015e5cfc0a6405f808e3e8403d8fb100b602ac7d6806100924024252805f01be02bc75a83d91f6a4864a6a814d1f46095c2a18537227a51147d340ab894a017c40b80471f42037c02d80af088a0fa490c814d02963e8c294834708521fdc94292670fea0f64132955912e62324b988fa480ef3ebc7d280771f4607d40d98fbb2f56535c78a9295008e1f147d083d9118901de162805f01be128405f805b015e5eb47dd84c309923ec47db808507da01dc1c787870efe1fd4933876f250a3ee421489cd068e02ac8fa8f14871f016c05781ad036e3e847ce804703623c54b6887f70ff2499c3ba82cf015506ce16282e309863ec42648fb700ee021406f84a103663c5401b84dd0f060bbe0d68fa084073eec2618fb109923edc03b83ed010a07cc02f80df09423acc75b822d03f6080c7d18fa705860a9c2d887870fea546c3d99285052610a421586330a5a14ac437838f1f5508161028fb885ab1504338420584ea0814bac42cf868e052a166c037059203740af806d1f4a1dbc0329299015e0b24149815f1f4e5b4c7d242a98bfe188a152c2e10c0252d2139c2731f72132c152941d01e60fbc78a42a59f6a1adc25e84f31f5216ec2e08fb71f42549c0d683d905523e9415285ef0c450aa67d480dd015e01941708601296a5b4c138869d04ae1e02152c0dd015e4b040b28fa71e2a022c16f806101a109ce7dc86b7097a03e43b08f15045713cc7da85c107dd06c602d80af265106963f681b1034907460a68f9c83630fb425787f1085617c47d285ef00be0214446944d1f525e9c06e8fb30efe206c7d084cb283a1fb403280af03723edc25d96d3034906be07c861082db17c4bd7810da70e08ac218405b821a3c540238fa100b652da0b5c34d1f49043602d8670815702ac03640fb84c2237c055c003046501768f8843c80b7016c02e8fbb05b63ea41708fa504be3eac16f8fa7266a016c02e8fbb02123e7c7d582df1f4e0e440b580fb01561e8a02ec05b00ba3ea416b82d91f563e9c7d2810d0f4605b42f78349298905b608687a300b601747d482d91f4a3eac16b8fa702da3ebc1a487bc82db016c06792ea821b04247cf805b00ba3ea47d582d71f4e0e440b580fb01571e440b6405d80b6033c086810b005a00ac75a805d1f4a02ac7d781af23e2110c0a38250835f02ac7d7805d1f4a016c067802d048a10f2055c0fb02123e7c02d805d1f4a3eac16e8fa7072205ac06e808105aa02ac78a805909660b32055c1091f3e016c02e8fa51f560b747d3839102160e9405e8019266e3eac0238fa107ae037417187af1f4609bc1ee8afe80bb016c05e801900ba095c130887680bb03740558fb7096a05ac02e81091f3e020416a87f5250a1e1c93380af035e3ebc2f894d7238200441a384310a5205420d7c05b019e0434085802d1d6a22647dc40ab805a06bc25484b31f6602ac7d741af81ba3eac0b581091f3e020402d80cf005a4c547d785f12a4905ae08482a8815715348f2405b9f5606bc7d2805d02123e7c040810b05aa03ec01581b101560744139879300b6128426384c909861e247d78fb71f62202444883ed072205ac22c405b815604340858eb50bee009401080af01a209cc3c980ab03a204247cf81b1035e3e94086810b01f600b401582ef054a3ec41e3805a854b00b405583d5059e3ebc0e881091f3e020416a81b1035e3e9402e810b021a009401080af01a20bbc3c4880904e61e4c07d802b07da503c02dc2a500b63e9a1eac109021a15ca1e3c05d0c5e1924aee8fa685df0bbc7db84b11f5e4fc43f142ef815e3ad41678faf094a3ecc17784ab1f610bbe17784e709d256b4a5f867b0dfa153c2d642cf8a9a1f8a139c0ab03a204247cf81b1035e3e9402e8081021a042c16a802d1d6a02d41678fb704e612942518faf1f621534303970484e700b4085810d015604247cf81b101020b540d78fa500ba074405a8025004202bc25080d1059e3edc3e387a700563ad47d9941d25ae03cc7d08fa91e2a0f5c13082f50d4a09cc7d784ab1f620bbc2f782cb1f4e192415242ef8d3a1a84322874d0df909ce75a8272859f3ad42588faf04e7181c9a541d18042009405780d301be034425e8fb2815704247cf81b1035e3e9408582d501f60084012802b015e3eec13980d301be03447d984b9097612dc7d78fb71f6217c43a180ab10b6201c33b880f02d718bc1528fa68157037c7d984bb1f6e02ac3c9882b02d616240bf85af03a248547d042739f7604247cf81b1035e3e9402e808105aa0b3c17787870fea) (q (ReplayFast.packedGroup 6 0x3ec425b94c901c618bc9a040b580b602bc294814103a101e602d80af00db06a4994806c80ef17c401b406d80ee12ac2588fb100da3eda03bc0331f6601ec0078fa5058a03740b6803680db00cc7d984bb008e3c540368447282a2044276406d80663ecc03d800f1f4a0b140238f1504c203740af803784e63eea019c42500f6003c7d282c5008e3c5413080dd015e5eac03b8449094a3eec0198fa701160b7c06880631f3a051445280590fea1e0c98392950006050c11940339f56003c7d281f9010612940238f15089201ec162826101ba016402d80af00661fd498392950a5208cc1a781d0806712940238f15089201ec0078fa5058a098402d80af036a3e7401982330f5649c43b788df000a053429493568067003c1a48fa4801f01ec0238f15016a0b847dd80df1f6601b47d780330bde09ac0074033808e3c5403d80dd016a0b041708fbb05ba3e9c7d580df1f6601b47d78449006e3e8c17197a704063eb401c826b008e00cc78a406d81be3ecc05a8fab05ba3e9c1708fbb0582033c03d80dd008e3c547dc96d50c0a3eb49f5803908963ec411581c0806703843b983d30f922312007c2e3008e3c54bd3800f006500de0418059006e099c15381f700da1dbc3b992990f920a4c148807905da0ef4332877e81bf3ee405a82dd1f4e3eac1708fbb00f6011c78a8eb501be3ebc30292ad26a24fac1fe8fb10c62069413895651d560d4433841a59f4e03740238f151f46099c1e987ac81bf02d416e8fa701063eac1708fbb058201ec06e80471e2a016425981a501be3ec4a6483f3090a18bc20e848100aa1e1c7d187b30525037e05a8fab05ba3e9c1708fbb00f60374171863101be095c13883d32e1d037e05a82dd1f4e0b847dd8631034a07d42598fab019e01ec06e82e3008e3c5402c81b104063e8cb8782f307ae1a9406f420383f601541139564834b02d41708fbb1f560b0403d80dd008e3c547d68039088e080c7d881a50ede09ac036422b81ba011c78a825704e201b47d1877307a60a9cb914203808e3c547d68447007202d41708fbb09660b747d380831f560b0403d826b01ba011c78a84810f0507d605a82e11f7612cc16e80cf00f603740238f150bde17ec122824903ea3ec41018fad00720fa422381b12705080e0718c55299107d67dd8fa7008e3c5422986310caa06c459084471f5a07d47d182a715a107d602a82248363011c1358f14816b019403d80471e2a02bc05a8fb324f63ec40fa8faf04d606c20fac0b51f66019405784b901a200a47dc860526a106c605a8fb300ca01ec057845303623edc25d96d301a23e9c1398fbb0c6207d41398fbb1f7212ec03d80471e2a13cca0a82cd1f22232a0fac2731f723e9c06e86a50d7a4a3c3288fa304e2234a0d8c0b51f6601ec1398fb51f7616c416483ed0956021406e80471e2a016402d80af0fea1e1c94287e7036210c44e683471f560f4c95941b18592037404280471e2a01643c48809270a1f0405783ef034f0b242e0929107a20bd4352866109d611c422b40b59f7201ec17180471e2a02d47d781a70bde18047dd97a7001e09ac019c0471e2a0384019803725ba3e8a007c6a7094a011c78a844901ba1dbc3ba87f1103a003a0d3c0b51f5e01ec17180471e2a02bca208fa3006e099c07087730f924b4c0d3824f040652d20d3c0b51f5e01ec17194411f46011c78a8267006e03843b987c925a63eec06e838d0d4a01e40d38fa680f30b0c03c41a780ca01ec17180471e2a02bc2c596d280f73ea403d80b5808e3c5402d80af034d01ee7dc80471e2a01ec05a86c30455038e24284ee81bf3e8427985c11f6902d603d8faf016a02bc7d980df1f62038c7d3808b259a4b1c7d280631f3a011c78a814505a21d8a0a2c1b51f55038e14680df1f623ebc0238f151f66112403d8fb9015e038c7d2827509e20a9496386552e563eea071c0b5008e3c5495f87f724ce098c16540df9f6601ec057808d258e3e947d780471e2a037c7dd82db01c6034206fc0471e2a0b4c13180471e2a037cbd4407b816a3ebc03d80cf1f72011c78a814506121afc4bd826904463e8a0a2c0b51f5e01ec7dc933909423ebc05a80471e2a06c47d9844901be53e43ad8fbb29ae3e947dc8eb5028a06ce35f873e836302d403d8fb90d8618b203dc0cf019203147dc80471e2a02bc12b827b04ea3e8c7d2803700f63eeca6c87ab24e21fe43b780e11f664b5c25b8fb71f621e7c87681b11f39038622487c280f7011c78a803700b602bc13984c91f663edc06f83cf089227341a3807a816b3ee402380e11f4a02d413d81f51f5e17c40d9936d1f7507d67dc85ef03ea3ecc361862283eb011c78a8fb9016a09ec7d1803704ae17bc0fa84a1097e131c7d88fbb040a3eb41f8843f05aa3ed2102c4cb0896419c26d83eb0f8619843b787ed08ad07d60238f151f7202d413d8fa3006e03847d282570bde47a47d6844b03e906ce0708fa5016a0bdc0d98fb3008e3c547dc827b1f4600dc12b844903eb1f0c3b7927104b1069e7da815d29b63e7205acfb9016a069c7d986c3060d069e05a81a705ae0c120d3c0df1f7202d40d38fbb01c23e942f88faf0bde4fac7d880471e2a3e9c0e08fad2cf247a20e0c4af08960fac98c8818834f1ae416d830c816b03847d285ef1f72070435286b90d860bec7dd8fb305a6) (ReplayFast.packedGroup 6 0x3430b43d5851e1faa1e7c3bf0e910f3629e967c879713e438993da878f1ad439f43bd8a7a5c421d2c4fd08ca54c4292438fae9e1a1a1c6c7230b361a543a7438b8e3a209c423950686a30f841ef96b10ea10c361868a1b074e2862186c3b107562982182c3b9075a2e5217ac0672ca90bce38289f285e33e1c23a8f84859f3f1485342cb85960b3c59642ef80a6409420f42ed811e3efc83c82b521190b769ae843a85af006c015813285ab02f477c42d1987230cc2088c34859f2ca4165840916390b3609481232a590b2eaa18b28858b2a7408e811b18ad03a607480a4858319eca6742af8e461d4a152c3bb078a363a070c0e1094a53ca14ac28f2b090a4e44786db0bcd0a46083905684e7109c54d924684d34b2c1ce42619fc611dc87c40a181d2012c05042598e16591437e42498c3e197c8e942399b1a33341b08c40846f442c131825b1eb108d62c9965a84671964a81422b805e0a7415182df2a41089e3918628840b178401942038056006411241f989a61aa20fbc67b0ea10426084835883eb13ec27f969883a319fc33e41c18df20d0a0dac4170a4906c6b8090d683531b5c3699454834f176c21b8614834b0c6486b923b07be0d5c028944a830b1344a33416d805a0074098416b811a01941708eca8013002480a8ff7054e40320afcabf023632320a9cb3b06f631920a2c1452072058c79e414582ae0574796410da42a16b207dc6f30df60d62071cf8908963e3206ec623274e18a205ac5d90c4502ce0598b5306fe2efa059c0b317320e145df40b3a75a02cc081920d00a223a447693a903fa00c405a81332396037406fc3e125920f7a06ec3e107be03d40dd82d701a24e8c234977e816b02cc7f593ac8167557c1cf8b5306420d945b640af83a63bb44d540ab9d7a3b047f440858b9e2892041c6572e42193203dc0f923f101e6b948f4e80ef0c541db82192ec20a3c8198185067501b61dc89d880bb1014b5f405b8ace148202cc3ab1821011ea468415007300c42f0829b006500de0978ed712d900ce232934280231964189400f81da027a006c6f90de20d5a005c6610bae3d52004c009229e0abc88f4009856a0aac88b400785b61aec18540058d321a842618652800719649bf40018352000c0238f1511ea02ac0068fa900123e9416280471e2a0984055852900021dbc3f89271000a001c03b8235002210b2003c0ab0a5200043b787f1000a3ea40048fa5058a011c78a826124e2016c0578fb3094a10a400882cf04650016000876f1f5200247d282c5015614a40238f1508923ecc7da80770a7a001c7db400180b602bc0a58fa900123e940558529068e0004bd18fb680030b140238f1504c2000c2588001035a3e84a0e87b501c203ec00293570f55000600180d3008e3c5402c810d00ee3ecc224800080133ea405585290006034c0238f1500b2016c7d582c704d600247d7800b0ede50940b28fb71f4212c42d8941d0f6a0006983800101c1002e0048faf1f523ee4057805b02963eac163835101561cb42948eb5001617bc2fd80070dfa151c7db400b8fc2011c78a80af00b6052c1358fab07a60b1c1a3800301a602f402c94411f463ed49588fb7096216c489e943f079a3e9c7d8874310063eea004c0af00b6052c1a880ab0e5a000c05f8eb50a924d7402e400789621fc400180d3008e3c5402c842f08621124005941d05de1dfa001c05b015e00cc7d78009000613147db81b71f3a00e40a640038012000c0a28f9c800700e40038fb3006e00cc7d7806700f6003c7d282c5008e3c54130805b015e054c1a3806d0ede49c4967823304723e9c00185ef01165c1498180d11f623eb416f82051f7501b601c80071f6600cc7d780471e2a01ec0078fa504c201b49084039801200cc7d780391f3a06dcbd8403980660036b9f8fae8013001c7d9803700f6003c7d282c5008e3c5413080dd001a3eb401c844b00da1e0c3b7800924e208cc1a48faa801b00cc7d783f100f23e9c04580071f6600cc7d7806700f602bc041843d01a210ec7d582df0019020e7d5807b001e3e9416280dd008e3c5402c80331f5e12fc7d884c51f6e50fc3e080071f66131c7dd86a711b101e60038fb3006e00cc7d7807b001e3e9416280471e2a098406e8059010607e43d094430fea17bc3d9882d0ee201b47d683f127d64d2c7d88fbb0c621a9c92f82950ce60efc7d5406d8072112c3e1400784e600cc7d7806d000e3ec404280b300f23eaa059c07b001e3e9416280dd000e3ec404280471e2a016401b878910123eec9c287c100663ebc25c8261015e17bc21e973907ce3ed42a08f9d02b2069c7d04079806e01ec0078fa5058a011c78a826101ba016c05791c1068e0d3cbd2406d9f5612e405781b5037206ac7ce8fb71f424c742a691fb0b7e45742d6400780663ebc9f585ef1f5600cc7d79203006e01ec06e800f1f4a0b1429480072e7e3e7201bcfb5006e3e7425080331f5e019c0238f15015e4c947dd806d1f6e129c2568fb31f6249ec9f581590d0a4ba47d0406da64a3eec0198faf0a721ddca1b403780663ebc02d80af029a15347db84a7096a00dc7d9403380b602bc01980b300d900ce02d80af00660d1cbd28033001e05aa019c07900663ecc0238f1500f603740078fa5058a098403b82731f76537c2238fad04721eac3f480b52c7e)))) (q (q (ReplayFast.packedGroup 6 0x555439288a726e2156ca51868b25351eb633d936e8f570efca7647a786fe31a23d1cdb906ee31ea3d0c3a90ecd1e7e38a870f19e91e5ebb38d828a5b0edc2964793a5de0c4a3c8c719244d1e2e3848fd28f131184bc047878e4e0d620d6c0f903591e16252932a834f1ca40d3400781f2001a3c1c65b2e8d1e0639496f084b7096cb5b477f8cae538a3bbc7411dcd02860cc80a08eeb195cba2407f80fe3f423b9c4fb2e951dc6382948081b31c04507409781b2025a3b7c5032d211d8e19296528ec3195cb2442ad8e6a0ab2169c2d32c7d1d6e39a88148e930cb47b04743803223aa37fc90b2d351b963878e6e8dc71cb4abe46c38b4e3ba235dc3231c591ae632d8f568d6b0fc41fd85248d4f014491b4685826204d402993e880e70074016807302951846379956081c73e24071919a8bf704ac092952c8bef173c2fd45b1839e075c53e43db8e6e0f6a2c5c41127851626380888f2486203436a94a08b0320f438094a10db61d9a2bed29b114d034e64480d3139514ceb0091c2831b1da40fc413d884a08b461840d3987a034c64385331916322409e8c6d031a318c2bf8719243d14ce2998c888a9b1d9c26a882f28ce55ec2d945438df61bcc3a9856b073d14ce299813d18da063463187130e62220c41a85b30af61842299c13d18da034c7ea8c86831b16240c68ae684e70bf4a564231878a3ff20c6c231031a291448f892307c20f7ca6181d903be0bdc06842319896322409e8c6d01a6321c269870104e62204441887d0ed220d42d9857b046224142fb423181a6321c09e8c6d0e4a08c43a74273923e248c9238c7f0e5216c4398871506a23002118c65f03f106360c6842b191506360c68c89214a20c20c6c13d18da073c0698c871faa16e2069cc770a86322406989050a65034e644868518c604f4636858b148a150c48e8921123e248c35394a52962300463f924710f62204441884d106a1ad42be85810a9a16e45b087950b9e1c4c3529353124e26d43aa816902f2197c343818d04e617d4069809104624af22a6cc890d4e52c463f924710f620f42a646b5827a31b464486a7296231fc9238883106a21ec41e85b50a9b07245b094610a991a9e491891f0b4e169491583de8d0b1a14215c72508551a164828c890a8614ce9a985328cff15fc1e28a7e8b17150c09e8c6d0b1615ec33f8c630afe322ca5894a518fe300438f8313124e490c644467f8a86322484d858b0af64f0233ec681299d19de38892428b170f842a1813d03920c4c493813d0b1631b2339c5a52699150e09e85428bf717ec90e460fa4861cc436d94b281f713dc75680fa8b175b0c63b453390f616c2086c1bf021914c60eb85b4827b04f464441418e0a515209ec1410af619cc645870f06e6300433b85bd037e183c298813d0cfe318cb3e867d2d8a14cca6e89f7105224442c58c588cff16340a0467d98c6053427c810113ee316233bc38507c230aa298c38715ce0dcc6008673191605042bd8531190e474c3348355048e31fa339c59102811996264869e828305042988c870cca322c64493cd11021da435782e3218e30ac3d4866517b919c638291ae8cdf04749ed4627adea0f922c5c9052e6515162a293e88283132c2e38c890c1e162c62c84cb0b86189c3328c8b191215746318719120a490a09fc141027e49ba2c5c4cb0cca322c2e38c890e1e1cc443e866f0e0a24142c5466f8c1e2912332c611191118e61d9888e88af115c28f4633883241822a7c7030b9e481ca5045319912272c2a785310f2d189e52283b916c1153e298854f191514c62988611a94a0dcc60046018e02271a2a7c601187a14c40f18c772712312c4e1854e8c031c0461e85310cb631dc6258b61081618044828c8b0b6221ec43e858b107a1f6452294a1292e1b8c57389c301b6316460b9533075605a4b44916d1855183e0f189ca8c0331dc32d8c4b187a14c4a588c7f0b9e4b84a5045fba016179a2fbc543111d16c69e68c8a8b172d842bcc3b9111d153e9288c588a8b532445345318a62138c625854f18b230f464485911916270c63b45318a6215e43628c890a8a21ec41e858b0c4231dc61e8c7f0b9e179c206854f18b1162e5738589870e32222bcc65f191215ec8e985911915153e92885318af616442c68c8916c2196c6258c770a6230f22a6d3cb15cd14c66458c630e32102c52a8ec323a64ec410a88790cbe1b842e78ae7104e14cc63f85310286188421290291801151e1f994fa8a8b4f3464585972ade318a071c0e32351150e5b083ab0772305c1898a448a6f47141ce452d8242062a295c5e90f9e0cea278c4f11d3619b474f44f18cc619a474c44dd9d3a3a943308ea2835b12f4aad41ab835a06ac44b44db8b4e1bfa25ac5a32cb512ce0bb95a289631c0c3828dde895b1194a98850b0266014c025948c8953173c72b96e711c5128e3318bd9294d1286329864d05be1a82176c2ed1f7e3f02240c4fd28da1c24a3c855d0b1a4f4c9b4974b0206507c1f994c90aa61724979937122b60c847b893ea88af170c8f585c48887155c0808550886308b4461433b862a0ea419d442f82863b721a8c351294910b61a88752885716843a944298e6e0c5c43844238b42140c9eb43ef8e662a7a1f5c219107a1f2c45e43e980661bdcb7d43d78e0e047c1eb870708450f5e3729454801b) (q (ReplayFast.packedGroup 6 0x8400a802312561dac4ff8057018e26a409980790aba245427896ca8ed7231c49c892b0046275c75b82ff0192018c0308021002a015c09980c700f215742788eb306e63ad2063c0230042005449588c71272015c09984fb1d6e0bfc06380b900ce018c03081e90bfa15745ee934f0dea1ca44bd9501067e188caa38993041e268c4d7953d1331015e05c806300c20d043bc8f3325ce33d2011c02300c60054010805702620184333c5650ef1008e27e805700c6005401081311e6601843bc87090e7e02e49738525004615c2266c37f01a5015e75b88c700c6015c91d834504f613344e8895b0286305c85044cd9d6e231c02b834504f6019403383411ece083c91d84cd182e252c4a791d91d9513360308f8102c6417a02bc06500c60d5402b440f82ba056c7a841678e4604fe2c8874e80af23545b08021002a04cc46389391d6e0bfc1718373116623744ab805707720dcc031806102ce0594758924280af25ec1b989471d6e24e446382ff12ae23744518b6105c6015c49e873110f6220441e87690d5e1aac26884d7099a2504760895318ae252c75e8667080e103c108813e82cf045449e87311302220c3b581669303019c031873111021da435784cb0892322428e90b091ab008400a813300ce019403189d112b6050c4d4898112f6235461e8349210e321c8414c3d91aa018c6258c87213d2356032806300c230f479a48c799162354032806306e60d544634ee78da61b749ed4edd875a1cdc0a04ecb86e655bc4a34ec18cb225ea644c06700c60184a8c8bf1191242ba75eceb306e62d844a58a552c22102c4a9865912813ade1ef8938937324540318061028a135426789ff01ae26e24c0c0c70172018c030892b025a07a44c04eb5a9ea41ca759c37312793ab6bbd887a9d5753c474dc56901c530f61a48c3c991701940318355191539be4bb957b03f138b627c842899170dbc6454c6d98da0d0a6d7c12d18da4eca67cc12d18f24eca67ac06700c6543a674d3ed062532ee32d897a99170e1c4ad4c8780c6111c2248163190e1474a8090389913112c79d4c8780ce018c0308c310b822fc263fc20f203931e637d852098ef04b42924c6d8df614920cdc0a3033531a6096852689070e9c2414c59825a599249cc93929d23162631c705291d31661c2836b12b5312e033806500c6312a62bc94b294e254a625d135213130f6032806300c23d6c1a68f369863018c03090711e7230ae0ad8f48982f01940318c0186960d2484448ed91da44ea4c0c56700f124e6032806306aa26041b9893897bb165ca0f4bd984661bdc9eb4bad80a656ea52cc7031fc9290652c8b5d0772290203bc83b108a4a4c3df87d300ed28b651683b716c52e5eab9842c96c31c4c38a894696771694a9948bb91763e5c98291aa965b01549b24b2989ba4662590d12f04c63daa57fc6f90dea1bec30d95db267d2b9e138977295bb0eac1d68a1c95a3193432982df2e4d22ee45d8f8b1f1d2afe55f8d3309a6350255fc4cf09aa3532551cb0106e2325254fc4e109ce5e4a54ec42723612a6e8cc918f0c6245521c7c38f26dd23de0168021247623dc86b4a8995ba0e0c60f49d581122752530c0ef07c929163df9684946f47dca1883e4944b46948d68445236d155e3cb8df484df09bc95042eb8e5a155c7bb86fb14310986130910085cb0b941758bea94371c0c3828e4a8f3f1c4c3cf4a199d56592a507c7132c2127ce37e89ef8a161424018436993de0da4527837115010da61b4838314b927be5048a1306da2832167cfc5059e3f1c23c90b493b3198c8cb49cd96922b4c1748b1293971fdc25049c789d21b224e1cdc506ee32324dac7330e6e35f24d5c567272d267e1bf8c78836f06dcb70497382ba055c7954923a06a058c79b4921a56a068a48fc33906ad247626196c6822705ec2858112919f022c4674911998633e42138ce8921744447f882ab2235241691195a927ad23d6923939d2b0901d603a88a691db0d3485048eb80c20114bab48e98752286210bcaed042a085c5b348df8a06155246cc1572175234e000905b05564172464cbe117d62fb4b718be4918b177c236865491870dfc5b348bd96fa0d945b248a5837a0f8495748998ea25ac43a944f181f213ca26ec4f109b9225e37d84ff0a0252ec9d9489188222f2ca44488d8766444a43bc6f50df2185a3bdc49b0ef6125a437c5cf2941216e39393ae905b1194001482b85ba187a414c8512ef1207638196b890371354620481989a61aba40bc7010352490a40ad6591a892046345937e901f590401885e11109202e3808ea6901313544d548078b325e7a401d0e51546046c62f47eb870a1faa3fcccbb06e22c523fbc68f26fd1fd608d811d181d1fc6b9a81e70b891fb6bb2811d023631723dac55d0f6a51e23f5c37718351fa61bb8c7089070eec1ca4187ae6620bc3828409099e0bcc2dc818709051f9e087923102f91f963f28a49070a28da3f2c37f06ee2a02366c4e30d99154e28185530ae11f8e28185a12aaa1c949b885548fc30e146d947cfae1a14923e5c5b11b5e073455547c994de075c54445538a064fc49b885528f8f52fc2b847c5a94614f629e937127e11f0e5cb8bac8f8303cc14047bd9b0e30e41bc8e00897f15642aa83f9097e484a3dad3d30b1a43223d9c16913dd1ebe28185a126de) (ReplayFast.packedGroup 6 0xeac1d48b52948b2914a394df786ca33326f4c5d1055a478432f91589bb30eac5df4cf586fe2fca645c72703493226bbb945498ff25944ed8c950e2a3b0469f961118fe4f6a643cc4b1b0d315e147883e98970e147004c3d86da332a618cd43070a347260bc3ed24852916522884497bb0c5c6664b6186ce30d2580c6570cf61934551c6f103ed2a7e1d383ed248127fe08a945493fb005421649e786f230ca4edc0152ea5275e1b98cc482ab42e48358155220527461bf8c38939f0eac5db49c59a76350c64a89b98e2a162a4d7c3ab176126a61d583a71731268e00a96b293330dcc65f4987874e2962320c6410e7d258ea158c328da3105401cc4170071190e38493ec83a30054b7d817908ca195c3c1922309ce2a7c0e882990ca10fb639983ed0c8613f439a8e1113661b44701896308ca5becaf3816902f62a4c5e08047011e261a023c015008e105ca46496387da1ccc6ec86d10e6a3844321896315262f040488e030da61ce470b898702d2557cab48c42930f0fb43998e170da21b4c39c96ed0e62083c10c887b18861e549ea896c92c71c240bb95e7130e1cfa321c73307da37a4701873307da1b4439c8e170c865bb4621821917811dae26492e48c871ce4b768ee7041e04544b644ab822a4eb21f6c7350c860fb46f1876b1b161cd470786d10da61ce46fe944f1dce083c08a84aa92af379c4e78e008c87190c1f689570b42157c75793ed07da190c2af896313271c8c4c0c68b0ea1255e95b895692c7188c78649578c860bc41f686231e1a4f042af4953802a27bcb7280308c870fb43b586d10b220bc4a5286c308b2190a4a5c5910dee1bc42b88645027d190e2c889390fe1116647889fd0c86258a1f6c3ed0da200dc3b5959887db252c39a876b1b1611641f693ad0da1252e36884fd28da0fb429289f700720fcc4538591128f16842b34039802a1074b7d817b00711a1636d94b3248d12ae4b6837901a511661bb80d287db1dac1f6845909561cd49ac44ab8e121cfc2c8863f0ea911661f6895309fa1b442b3851f00a60fcc22c8177128d11664a9856707da1dac39a81eb1dda255c232939687db252c4a9946d09fa1c243b586d10e6a229c83e85770b22501c0f5817b0ace3c0c77686850a3e3c1c18d803707da12ac22c8805250a5c744ab895b0dfa1c9c3a682330caa3c3c04191ef238a17c48a4495b802a4bc24abc5b11bed252e4a9946d09fa1c243b586d10e46255c2c885670a3e252c1f992b920fa0c6c0b6494b802a014c38486d12ad64f9c37e81270bb2252a4abc76b0e6a0bc49ac49538ed61b442d0955502f2253c01b895305e2252a4a9c5a10e4a528ca52926c929f0054aaa81790b424e9445387252b3a51b427e870902620c6cb1094cb294600c493694452801252e39a8d8b01a60de47074947802a55da48ec509123a04fa4a1d7691bcd250600a9392927b10446c048b3802a087ca5d85df13e51dae3b585910ed61b442d288b3002a55cc5cb83df07c21bd4a1c8299073922ce3b5857b0e6a1b4c6fb8e0f255243523b5c6d107871d4c37486f30eaa476c2b8873f132a196c1e146d18e6e3ca44598d390b221d543698f290e6e22cc69c86d10392350c39888810ed25ab426587350ed634fa49cc5650e4a4fc4b3894a28ed7197c33d876a922b52c469e48b38e6e3ca439a8d3f122a350c1608aa30e6e24544598d1d249a1b42490c3671815245639b89151a82350c39b8f290e6a34fc490892b8ea21bc411949218da2072479487371166347439a8d3f0cbe1a2c69e89d3248d245639b8d410b5e3ca439a8d3f1a6613ac55f8d43122a3ca49b785af0ace3c2248ac65f0d1634f4923942103f11b4639b86d11a85241e32c91e327ad23560a18ede8da33ca439b87351a7e1b4446a92b68da33ca439b87351a7e1b4446e8d3711aa241c37991ef0ae215cc788920326e23c142978ee2920f1b4c39b8d411a761cc44408769109a1ce4b76820f1e521cd469f88d5294a325436d874f0cbe1a2c3558d3d0c460b8caf585f5160208b414148dd8e4a16849b787e30a7a1a2ca5148d58e6e3ca4369857b0b22435469c46d18e6e1b441bf8c0a8da31b4c39887370e6a34fc4bd8d3b0cb234cc36d86d10e7221ec43e883d20820a4ca44820f080a36bc69a48c78b221712459c737070a350a451c82f2d5521b62dc886d23911dae3548d4085e31a2ca5740c99b0a16446c740c7882a147a05cc0150252591a033c0652cf63632032c38500c70dac6664061aca2053202bc2f11e39008e223914080433d040b29076802b24e401180b9002a1c2401081e30e7e24ac0968c5912420d12010ceb7019224e446382ff09e2005402b802300ca018c030802106fe0dcc1aa890729ea04b40a2402180ae019403183551d65005602b8eb71272231c17f80c900ce01940318061002a13c42b4835529e2038c75940158046015c49c81e300c6018401080151e6601e409b856513ae53c461883731285015e011893900c6018402b892b0ed604b4063856503c601e23b5c057004624e403180610ef23ccc0f1856680af0194031805706aa276a02bc9a9004624e402b89c5018e078ca788c31081a279a063c9a91d6e24e446382ff0192019c03084f11d55015e4d480231d6e24e446382ff019250a409684f11371008e75b8939118e0bfc064806300c2))) (q (ReplayFast.packedGroup 6 0x1db43dd83d305711e5e3cb878f87da508a3b8c67b154608ca168c35106660b446ef8a831bc626bc3b88de707da34f2339c6731b011dc69b789872db519ce1c28de685a30d4433982d10dcf1684a5887c485a31dc433982d106a20ccc2588add0f5a1b9c645915d0f1e255c4dd8bbe8f1f0fb4447887d0f1e491c3f147ad95ba12c41f68dcf151637b46fe8bb709f20a3ca2a806d022a23e4aa247718ce610641a88333096219ec32b82c10f5a24e42af877115ba262c42e8dd712ae2efc5488091203d262eaae80a501d61b223b8c7ad05820fb47008a8b1bda33141d684f906ce515461c81151d6a0d02339c42b002a0d441688a83066612c45ee87710dce1c9ca5294cf191619cc2d38e672c151b9e1f6885d1bea383c4c58ccd09f2174441283170e421b9a3b8c3ed07563aac5df8baf17762ecc64584110ba213e43898b6d062e1dc25eec3ed132e37b427c8bb70756223c21695c3176b0dd461c442d802a1bd42164b618e7e1ba44fe4a839d664fb2360c591211e2a0c39f86c10f512a7e1d383ad14dd274e1f6888f0f9a1e3c27c87971317375c9af8df48fc737449af8dee8f8b1c943e287e285a310ac1688333135212c464383ed111e1e3c4c58a9f13a60a3c8008988953f2ebc9af8bb295070054a3885910dda1ba411a879893a70fb444788890f1e4a4c4e98d7f26be360a4e9c98b051e471c65e935f1981262e6e9935f1be10b4620c8351066612c43d689390abe262c4c782d11dfe4fb24ddc3ed111e1f34179880d09f2143c10c8c3685a3255c20882d106f235fa4c7c70b27d9262e7008d871bda1c4c54f49398b224ada490c65908ca54349114627843214aa1a8c33309620fb4490862706a2379c7098dd9127215ec2c885a11bf237d427c87670f9a20bc20285b30996488c7078bbf051e262432f94cf17ba37a249cce13294a333418b8dd91bce0fb45df89391bea13e43908fc91c1237a41788e0e9273140c21185711c1e114c14789ba91eb16449db93d688535294666435186660d4447a85a11be61c4c2148c1691eb0d4419983ed294a332c38a924308530eac5de43518c4e248419984b112722a0c214857b0b420d4463f898b1bb61c4c398887b10a223d44ed8cbe91eb2d8438592ef1762378c14796112bea083c19f865f2b490d4600a83ab135e2ed447a8727299e197c4e98713131e0d4247ad71b07561cc443d888327be20d420285b30996488c5b68bbb176617447164429a94a10a469b8cbf16c21c2c9778bb11bc60a3c47a82af1bc134de1f6924318fe1c54281842326de15c466489878cbe261a214c3ab135e10a438a8b6c88530eac398887b1d5621443858b6d25de2eec2e8842909ee13e42b88bb308a64dbc32f848c9507248419984b107da2a0c2d089a91a6e34f6a118dda9a6f168463fc3ed2dda490c10786d70e2a1c4ca2a8cc1022a5ddc4db8c3695070ccc4d48a83182d24e62c882af127231fc3a988670e1a4ee249cc591294a24e42e14c7f8996522c3544a838e1a1d4a4c3c45322c9189e19984b10c4e37946e48de7130e377426983ed135e490ca3387150cbe533c65f49878c4e379c19983ed0b22529465f8715135e490a313c4190c4e13ac4c38dd71c26255c6fc84d30ad2467a4c3c921066612c41f6898710ba490c44794a50daa1c4c40685a12912372a4c3c3ab138a2eba313c5910c4e384ca5297748c4f1644a5289210962189c42e8dd712ae0fb43e6888f0dc22034a44485d87da223c921880d0daa1c54a448cbc8c4f2174490833307560eb45df8591294a271465e8a830e2a078c8478731099622043b4862690bb0ccc25883ed10ba37946e48d81074e261c6ee84d311160f649f149879bca379c1d383ed06da32fc393813f0cbe21a45d8485d9242261c507885d1baa2714709485d86660e9c25883ed111e1e3c63f8dd712ae37e442e935f08a65b6c6fa4c7f87da12c4447880d06da0de49218c7f0daa0b442f34c7f87da223c40696ed2486083c36a86d7291251547658cbc941f35fc4dcc9c51b19261e4908333096226a44c389b90b220fb45078d7f08223a9c7f28d8b05e23622507c3ed111e20341bc8c33291227fe36a9242930f164419984b107da255c6c68987111e382440682f1294e383a4dcc3ed13fe283c6bf89b9195127fe18c96ed2486083c36b89ff0685283e1f6836d0b2232f42088987055e331a490c3331242321a4e7c715182d2486700899713b6331438a83ed139e490a199cd351a7612c41f68d43124231fc32d897b18160d9c64a82c1294a34fc8ae85a10ba234f469b8711248e13e4507924310f60ccc4384ee98b2252c4a52893927a131fe69d8d431a6a27146994c318e160c6416e49c58822162c36a86d7128a179a490cd431a76350461889c512423254a5294cf0af616442d0865f1a7234dc38989d3a1aa1cc40e489d29243248469a870b25de2e0c69f82ad18fe197c27c936f1a6d27166a08d351a7610646998411138a52942c885a109d634e42af8ee389a6467a76fc20f1d9704544db4ebd802a262c4bd873f186a1ba41b38351197d3ade1bf8c349d6b1bd40fb4e0586fe0dcc5f94bb9924232523a7c3ed29621d3c5dc8e050cbe41ea3a7d4b10e9e1c9c6634eb38dd207da758c88f0af621f4a5892471b113abe2ec96a4922b0fb4447923910fa15ec92389149d57) (q (ReplayFast.packedGroup 6 0x25dc8db857b23de1d4a47fc09f09310bbe168806305de5d7c1f042ef85a2018c17788ff0f5a55cc1ef83e1242a116249cc2d7068523fe168806311fe0bba1e5c303079523feab983df07c20c0c17d81dd0d0e23fc06847ad90720c4c2a1c1f716024adc37a856d073d0f2e22c868711fd0bbe168806313de0bbc168806313761eb40b7957313fa47bc4e9434f8a8626542b842ef93760b4403187ad02de15a4ab989db2752557c4f996710c5a5c1c85d919522920d3c6668a51198204741e5416f8f26004438586ef0dd20e740b787530ea200540ef94ad01f2026c92482ef03451eb6168806313de26ec2b4893900c60b444dc87ad12c61c9c4a147ad937615a449c89b913ce0b44031957313b6557cb3e89f30c5a27143d690bb141f050c65e49f387be0f84b7782fd03d127be392894293cf26ec2b4893905a226e44f3950912c727144b149e7abae0b424dcc2d100c655cc4ed89b893ab0edc1dc8b5293a7159409a89d3023a41b24e9ca9106fe28e24ddc2d1078716441e149b993ae3802467c0eb014908e60488fe080c708e40318d811bce233c43d84b107da1d9c1d88bb0919f491c8ae8de08473566411c8d8d1b0e018c38589c5264e35fa00ac015119d26be00a89d485d70054175498b802a27ca4c3c01513dd250e00a8b969203005450c480f802a203a353c0150d4d225e00a88969133005444c45fb802a17ea47ec01527910a4600a829091f30054a9648f1802a5882166c0150599096600a8258871f00541c748a3802a49ea26cc01509b11f8e00a96dc835f00540d747d1802a58ea3e4c0152c3d1ef600a8f428d0f0054343476f802a1dba3ccc015201119ce00a91608c730054b22448b802a122a2fbc015297516d600a90d08aaf00548874531802a4b32297c015287114b600a93c489cb00549124459802a48aa068c01501a100c600a8030875f00548e54379802a473a11cc42b0a5a0b4425883af0aae08e42728df9152231044a193f90ce6207c2bd88a28473542411c837911f90ebe1d78cbb00c50ebe2588c4b08b214bc6e58c3708220ebc4e9452f89f214bc4f38dd68a5f0fb45e383af138a310222ccc4b0a5a10642af82d108b207ac2978deb14ea372c20890f68a5f13e429783851bad14be0f583ed08221f3487b83b30f911166a848459070a37d222cc31b02de05442978dcd197a23e40eb8143106216d483a857b29a211649ca452f88224d7c855881f105e14bc2bd83850a6237e2297d1a30a5e466c90188f08a5b018c168852d1b0e363431c8a6f0bee32ec60f836710b632a22fbcd7f0822047428b8823108217dc6c1928b29ee36222fbc5f722ba362231cc9750c7119cea52977089cb13941f6876710f60de4544924711fa370c61d452d8a5a566231cc0150b225b2436187988a5b018c168870b264e312c2968f2709620fb443a879b104a0e144ab8a91023a073428a818b09ee05a4b7c452d931e036a031c0630ce513961d783b314710d862ef95ca86a3537415cd67d06b1018e16884b107da0d840318d8d09ca5bb4921820f0dae48346448c1e80c70d4403182b905a212c431c8e131bf20fb454883b310ea1e6c39d81d30f7a310429681692aa91ef63df95cd177d18e61b082d109ca5bb4107920d2a9113961a8885c86c3361c700835115160de461c83b31bfe0b4425883ed0e761efcae68bb680c70d4415c83ed0b2e52940318d8d19521c5442e924280c70ae42cb94a5252e0d4442e80630cbe52942588c3d07da21a41b68b6c86a30b44ace82b989620ae41b084e51bea0d446c144e585720b4425883ed09f213946c68a910766515408a8943275a3102272c4b105a20ae41b083ed12021f421b0c2b905a212c41f68d871bda2a2c3de84f90c710d4654383b318fd0ae627282d109620d444c38011057237d46c18c7f075e25ec61b42b989ca261c168801106a212c43f18e131b1a0ae44bd8c4085730fb41d7873b0f7e2efc10c82e906c20ae4a0c8ccc8fc71f8c63f86e7abca1b9c60f498786a2157c49c8385141d24e62758419123b384c6eb89571dc637e23f1c7130f1f13e4255c4ab27b5139616884b106a213943c787e3123a360c5438df10766577caf18556923b13e41f6891d0fa23fbc620894328a924761f689018636217444788f989f2570a42ecf2714de0ee45cc47e38cb21cfc385855709f21c2c1f687d12ed63fbca2a47d18e261f445378c1f076e31fa3e8c3ed06f228e41d992428f1f0d443c787ad9bea27146e5478f89ca0d4425884f90f1e375c6bf8f2718fd1e3e1f684110f9a3c9c4dc44e5802a0d44168878f0f2e1bbc374958d02de13942458565002a1f423cbd2ef01b51e3e16885912d9205dc71b88f1123a2402373c3af28a50d467008d8706a237b231cc31b2b8618e21a8c2d109f212c41f6837918720c6cae1888f07622eda199c5912df253fc2ba42d186660d441688de70cb625ec61a83791d7a3602199c3510f1e1b9c199478f802a1e5c1a882d10cb6478cb5083330b425b6c1c794b108c24fac27381df01364924aab930103450cce16883510cb61cfc541897b1dd20ccc2af87ad0f1e383c6208bbf051e086477d96771de51e3e755878f1be230dc9e78bb28f5b3aac1f68bb51bd91e5e19982d106a226a432d84b112f61dc43de842b0f2e36345df8e0f18820a3c18a95710432) (ReplayFast.packedGroup 6 0xee40e7891482b30024244806302b20dcc1f68c9517e62db454184fd062a5b3c66441598ad60dcc0ac461d8012533c0318709078e0f7a0acc0650012018c1f181588ad712242b5861d0d82216c70246c180c61c24004806519164c9c9f686c106e6056465e8cc9051e13f42c896f9114e05a4229881327211b061b98b6c8c3b1f14032456b80121b04032416fa94a05bca67448989120192214c055075d0ace3848ce883e7159c4fb40c9880a2952032c06301920acc0bf81f300ca15ac7008df907da36340e6870324720dac2bd84288ad71c04159817f03e6019400483ed070a36140e78eb124711256b0688a68193032424a8d8c81930e142b540658192363442d8064819316bc3a083730c3a0e1439380c90ea522d634494ce8e9f15ec3a743e38e12263c39f865b14310ace1f1837305650f8eacc80630c3a5ba41f1461d80ca32a225bc219067510b617e82f701a1056645a8158871b1c8c1c642ef82d20bba0acc9db14a100260048e13134e05644ed9774801312dc381815907da1874004873b0fa610b44b28c4102360d94666872712861eb419d8d4292cb0fb438188730ed20dcc4b28cf4885b0fb425b8703001221cc420815912ea26b421689ef8e4627f2216c159135a12dc70493fb041e10b419f497582b212dc1f68703001221cc3b489650c3a25d41b983ed0e061d9c43d8b6d2ade33049a38cc3039e490c91c86d70db215ec6f482f1199125d60ac8009096e1c0c1f688730ed225943b3887b06e6491c663481d86e620724b2d4cf07be197c501481d870e2bc2004c61d13aa18741d68159001220746a189ad0d2e276c4a7cb2510d30dbc666481d8c3a0eb41dc815901661f164b2837313b63252361d73d0ea11a5e1e189f28c3b002445a8a9102b2276c2d4c37314a116763918942896f38040ac8489932e276c4eb4159891236340ac856b00c5122625b815885a31b0c2c887f082b356641688d870e060024537897503e61224031870907da36340ac81eb1b0a073cb769243220a0dcc10787130c4632a44db8d83063204bc09384e589f623c20acd34702b10b46031848918961c0c00482d100ca56643938319070a350c54881cd07022c945df82e909ca07ac1ed835906ae4dc419c82470c4643a41c890c089cb13f44fb96f90b224322244c063091213946c6856b92ea1c24aa48373070e0c6c90693ad19522c1c02881270aaf1c9c45988ee89cb122425bc063092b5664032831b241a4eb439394dd00a20d644a7967c89271c8c47c86fc8913124c00481f30ace1224acc84951b0e36341b98ca9155a5bb224ac72507da0b446258703070a350c6fc81cd247220742bd8865177e569cadb4493801207cc9a38c870e06019c2498d8d02b3360cab7815910f5124e168870307da0e145df900110d101860308354891300241f1ca91070a29ba177c4fd2df10a162d087c482b30fb40ac41f3af1e2a7c68e415994de4ef468e40fd82ba055c79840d5837a054204ac0bf019a079a004c2ef0012018c04a83e10e12078c3c989ba814316a4068409585de0f84177800903c627bc2b3408192b6195202bc2cf02ba015c790847308f23c7a004c06309fa0bbc1f083e300c60bbc0508159024a124c095870908e21cfc0bf936724ee002439387250e4647bc20d96f70ace55e431a90bb21b23e648d6902f082a1224073808101fa035401a8031236a02540f992ba8013018c17780a102b249dc0ec81df07c6049409690cb02561c2439f865925fe125425b851f080a105427285a90ea2477c00489971342236c753400980c61c2401880d11132495434b8623050a0022272d4a525e6155225bc06305de02840ac849507c614749e085a923f6126404689a28013002430e8aca892b018c38482ef014205649b384930e7e55e4244857687c7018c17780a102b2124c04383e30de627f21f1c7090e7e12543eb81972af21c949e085ab0b5213943a882db07c5124e384873f03c60cae2c896ad090e229a0cec59d0ea50566384873f02b213f4292805b09125b6a0acc1e32d26067424a84930a4a15ac84740a180c61c2439f865d02b2018c27e84b700c61c2439f865d141e159c095812d09d655e498584210aae2a1cb7b832b23de46dc05090ba950f276c1774a0f93ee159c384873f02b35b6c31f936e814346d4050902f08ea283c6e540a1814249cc88281591f3129d67cc815d217528660968a770ace5b6c9b784c30a1912de177806303c61644b5688a7096e13bc07c87a893cf0ea41da8b82871b0e344d149bba72e579a4a3c45b09e10cae38485210a3e04ac195841c916357fca5342ef80c60bbc4ba89ad11ca22c2177d59900c604b44dd82ef06821bec4a385208f5b1eb4620475786160b6c3ab49bb93765662141c287265a0a0a4e9c2872f1a0a0a4ddc2ef00c604b462c923b06820d1402a86fb0dea0bd429089950ab6159a4d4c9a91a3a0ec45c149b981762cda4cad6712a25258e096966285df0bbcacc41f58dee07d2415c6f70df620aa3d6c219177d0f2e97a927303450bbe2c88063025a4fcc3a942d1870a384a0b7c59d07965abc343406385de379c168806302de1eb44dd8995070e2c620b7c2d100c627bc1778ddb1bce018c16884b107da1594ab7887b110620d44dd896302de2a14bbd8bb0932b27cc75b49639bba37946e484eb09a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c2d64c398c7230de48a834095af0dfc56b4c3589f615c42bb8a190b46043a5d1cba31b6a0a3c6934ba987722e8a5c9c11d000128e651c83a707622e4a51ccba9075634b2516c7370e6a35d250ec135000127564ea8a1d076a28e2196ca2d065a0ee452345118dba1442564c3b907662b22619c6c52a56186260fc3b9076a28d260bc3ad07562812605c3a707622e325f9c3b925b12f7605e8245056d2ef68908d6897770ea41da8b8c97731a0c21c8618976f1cdc39a8b90827f164409f8987271a15c23e3c6f70b221f1c09f4bb5817e0c2a5d9c2db05112ec6b128132809b013402881a2975f1cdc39a8d2a97331684a514b97875e147a196c32d076a28b21eac16907a92e2e1dc82f297071ccc39a8ea096db15ecb8b4b3b819602ec1844ae986fe2ba258bc057162d2c1e1bf8b069623164c2e34b0f84860342403c4fb0aba201a583c38518452aa6396969e89cf073455444e189ce13840684b01a45258920cec72703392bc61d883b3144d2b765d183ab1a4d2b665d283ab1a512b2e18c968b154748a4b144a9f82d20ee40c549e7870a36fa46fc38711bd0c3618689e7075a0ee45c04a8f805e00741124a8dacfa0d52545c37f19092a2617082b690ab1cdc42a4a8789f6156a260d53309822a0a0b8c1d902e2526225ac5030969082e105865094c7298c1da83a9158d2a169dd97152a652a0e27e953094df0ebc37e49f18a06168c4f84a6395b20eac5614a518176576233ac3870ce9286638484fd0df9283e38483af0fa1280e9ee889a93e70ec45c5450b8a12142c23796d70ae90d7e18c835f2cfa557a48ac12f122917ee37b85fb0a4127b6190835093cf0ecc18649d7824e23e24d6c7731359273eba48520935b10749a7499980aa56824bad2ed2795259630b86190bb64c6a430c4fd10c12486a5284c9299d150e39b854285d75a2c16b814705d524560938030801b1cac16d800c91bf0e14588486b8b1e15c422e908f08ce11ac9c548618e123b5c97f485f8e661cd474848558e6a359a40ac23f043e0a1a409c5f721ad0e0e1c18ca906e22c1a1c1c36d07062bc2255c3ed1952294465f83b32e650b369d6831b067e087c110870b052212ac47882cd024e1eda3edc45d0fb512ae14893aa816702cc70244898e9e0e7a059c23109121c3c25580b30e6116a63ee85f681671c041f6887d016615e42d444ab89121c3c3988231275a04b44cc920d041e275c244870f10f620f42f486e109551f7628288f08fb70c6c1cf81790f7a1f160f287bb85fa0f923dbc31b0f5f0cfc11087ad873e4eb43a7c1030265151e1d780c6891300242a3423184620bbc6668d430012385c7008489062e1c0c1e2898f1c1e1db45df46c78cf21b1a366c65b0d99115e27d84568c3b15749a74457a8f2157422b456b8b1a237a2a3c373199d150e1d59352897f4fc4281937308ef15a4b3884be846300241f6823105de385c7008ccd1a861c0c23b8a91075a0d8c44444b1851e278a23bc2ef199a11dc2444363878a4744949885f0af60d8c1ca4477846204b41778d431bb238041f68c59068a1014a42436382d254ca177c37306c60bba1f1c28f2bed0d8e1b98c9507562db2118c363046237dc620423188ee0d8c00483e30752310c61a8c39187e2fcc38783c50b1608c443089ed186630ec32f8495905a034a1f1cbb906c712c4004836307c6385c7008e13199a350c6f385430fbe12522a1c3ed0e7512561e2871b10d60e4c0b4828d07da29fc44488750af6474441293f10ae64fbc6fa86f71c1e4d7c0198dd687c711dc1b1c49506c6350c1d68a9086c7002424a83e306c6150c1d683ab150a2a3c54583c50e36162c4f685471519150e53183b91705125624a8dd91a85125624a83ab0a862edc5d883ab16da2ef41e2870f0b160eac4f68bbb0a8f1c2c9778bae8a8700245e04495801234ec69a8c950e2a35146a093cd0b1621ec4418d3327be20d420289a9107234e424a8d3f28262e0a24ad223120a248437b84bd046511de4e782ee87c735141d68a9286c732541d68a5085df00243008cce854b1a3434780d0845f08bc654822f054a3472117c81507765964667416fa88a0a8a0acc9e71d56302a055c0910155018e381946280130024031870900ca05640b785432a0a08bc62082ef199a4e9c1b18b2485df1c9ca52856b299d08be0b780650012018c1e185432a0a05645df80d71bae0acc54880911bf245747048c8b27521a5cb388ccd238a2c9431481cf045e2c3c0748ffe82df05641f18a91177e350c700800900c6035c6eb816f18821eb417786431c1d0bbe18a80910756174414782bd05de1edc1cc884f02d218ec229946882df0f8c0b787af00c50f8e0ac8bbf02de350c70080650012018c384925101ae4fb46eb8e0f07c631043d684770c3a333223bc28f05de0eac18b839902d213f4aaa8b3b0aee151cabc42ef8ba21f6c3ee880d0f7621542f592ab08ee18ea0b7c1591a8638044d680650012018c0b78ccd177e0c5c17783ab0e124fb4707828f07321f742c88855092912261b28c4082b3018c384815909121b0639394a5299e53742b5d75d280112260328009274e20720acc0650c3a12242b581590012018c36083730e9d1ebe27e87af0ace27dc9cb81272e251d3e1d6870907da330c9a993ed105e21ec92592470e9d1b063808d391706) (ReplayFast.packedGroup 6 0x288e2d88a7d14f60d7c64d952f23a912ce1af8ca11446036c539952f0e6221ec40f8d7f022a25b411084b294e716c41af8ca114460ec406d9252944716c41af8a7d14f629c4511952f0b162e741dc8a7294470ec41d98a232a6e367c510435f8e56091c1af4ca1aafe16c45388a7b0b6229f4650952f10a6102c42e4ca18b62326e1d883b306da285a538cc9b14e20ee45cd4c9b87620ecc50f4a7d99362e9c1dc8a7c99370ec41d98a2a986f1c4c38a952f074e326a60bc56924012dee39486f916f618e25dbc6f90dea1bec2018fed0c3d1306541846f019a04ec2604b83a40622ea537c0cd150927e639189f88d2b1a544d145b196e616c2516c6fb0a0213fc2fb834290af225cb0e8cf48b6316c49d3885693ff103466849fd881a102c6a348f18e1613eca3c8773024e23c22eec5dd186d215e2d8915d06e61804b16405d80ba31622d8cb730b62215c68c8b832485215e4fe85b113fe215c65f8563182e28b41898bb690af16c44ff8ca10e6221ec41e8857182d27e647c8a6e90af1c8c3858735145a3a344fc84fd0636215c37e49ff8b6227fc9a38569196e329a4ffc5b113fe48345168ca693ff16c4107822113fe3356410831b275a049c2724cb79a8a2eda653d2430e2a32da4ffca2d13fe1c045169287218516c65b985b096f710dc30f4b7386322af63958a53848e0d5a42fd45b0a0623c23edc3190e56091c1ad870b028e49942fb46718e7e19be3ed865c8b6316c4337867106361e7c19f820f10bd202e09389408ce31e7c6bc92428cdf19bc05985b1101628346bc867090171ca4a14855d09f651e43b9851f024e110c21b880b14a602dc060945903ce47f403c4a538e160bd4478480baac60bd44a046718c02490c36b871516f6339c6cb8d088cdf16c440585690e5219bc1898d791b963734ab18cd48cdf180433886d30dba1cd49da866f1579283641082cc901716c440580b290af17342ed85dd0bce245442b480b9016208418d878b0bb61774506480b8c021c046bc92430e2a2dec6538d0919fe202c26a84052db2316452f45b18b620c6436cc2470e460d5a2d8ca532ac60f442d885ef06e634dc38092430dae1b643898b7319d637a46774a538b62294c65f83130ace305c5dbc1eb0e6a1f2c7764baf8df6587467d4aab91ca33d420a8c5894a716c45d78c168b6316c44fec7232ac627f2436c9150bee0d122d8ca5310da4d1c18d8569062616c223bc5032aaa168423b96da8b6307ac6e686d30dba1cd477685b1155619bc720486d94a64d1c39180090ad221b45db8baf870a2eba5dbcbb724861b5c38a8d8b19ab33d452dc4371a3921b6380886d111e490c40687151b92583ca548a5a94a71c2c27d8a5310420c6c3c58e250bb62832529c00914a613ec096852511ca33d41f996da94a74d1c380886d14a6560452d4a53a68e21b45298bb7a4861c5449d4a53a68e21b49a384fb0e02490c38a8dd10b12577c1078dd314a61e2467d4a5394a632ac4048cd490db1cdc39a8bb7175e29ac6b181cd09aa21b267dc31d122a06d431c4a5b99f6296c4048cb49ba713ec385878b1c4a0d0c2ed89149ba333dc52b88091961373e33196ea8ce31c043b3887b279a490c36b871519ce19c452f4dcda4861b5c38a8d8a9b971c046bc876710f64f345dd4c178e021d9c43d8c170e61372638a86d719c219c452b4d8b867e0d0410781152dda0504670485fadda217c92149d78e463624385833f06821bf411089d69b131bec2808d8589fe25026a5c7370e6a2edc7628a6b0122352a60bc3852a5d2b1e1d583b51831282e60b8a0b07722b1a611ce1916ae0ec46114d83954e0ee45eb4a27944e29a41dc8b8c944f0eac1d68a269b030c4c51c4d7f9b4a4fe46ce4ca98e6a25546544d758e6e1cd46514d6f832617220b8c0bb02e1359e18582529a8b56745164d418cba25ea69fc8f9143134f60a796f70a02148269dc02d08dd34e62c888a6997f1c8c9d74a15997e28541d58a349a6f32a439a8d0b13de32d2678ca4307722d7a64acc95169933660e9978499431c4c38a8cf0990f198c74548778df61bd4a66887698171c543888d00971f05e45bf85750df644c25bfc1790aed2bfe5bf8ca08ddf1bbc57f425384a60a2256ccad907620e9c5c74ba987be0f840ec845896071cdc39a8b0295bb302c56e4ba58dae1c543888ce3174a33624dec71513792e965e38d0095e31c446434a7b95e22ea453c4a0d922a4eb2502cac9141a0ec45024a29974a28a41d88a7a974b0ecc1dc8ba49a6b34d41db83b51409044e19481129a6b281c1dc8ac29a6704ec1a04d2d87563492694d66b27fd33d66098221043e33d2106c24104190ac625a85032b120ac268ec6fb063e1542609c33f068a04a431c4bbb86e658b25aecbbb18260eac5ae4cf58c7202e41a04c9399260ec41d38b689927324c1d58b6a99db5e64772966f16a12c460ee8b108ff345c43fc4ce986e60e145274cc9863633249064ccf8822495a664d3a30739331e19f83411983080c9024939863a24e21bcd5b306f132fe1dc83ad169d32a639987351a2932561da83b91465322639b87351add321e389871519d92e4e0488b928f8f1bc43e349f7950627da4d6d47902da26b263fc373196d300e1b9837f180516662cc845689cb1c242724c4b8af601d261ec3852d192b5e1b98ad69877)) (q (ReplayFast.packedGroup 6 0x8c8a14cb3a58632ca6d2c345008a4cba6cfc15d1b3a2fc2615cc2b17e136762258447215d362e2de8d83adae15ca6bfc16302ba40da6b7c05300aa0d126b1c16302ba40dc0a24d459f263dac3188f9a9053384c0048e010cba385c24c86631052373a69bc8510919170e2e19547098a4c821bcc6f70de60de2699c0f926c52f0e32e8bc3093134b692291fd025e0d12695c51d170b10545c24d2389d6515c68acd890a3e148420a81271a2329ac4a04d0ba53a4a841a24d09819e02fc90a94929a03485c953833f298e0d12649c70b10420c6c9d685dd192533fe37c84028bbb1be42ed85dc99f7050c6834cef9c7e050c6724ceb851e1b3a5e6cd55051e2f3266dc40d179652a265bcaa11c86356c0e783ad1dd63f7a65ace83039e2b02659ce071c290c1673181cf154905061828140970f13e47348e73081a2e1c6e74caf851e2f42656c4cf1c71329e2788ffb07c9328e381949c83e30cfc1a0805103e1182e305835a99430b6c34e4c9b80a64c040168132992f48547fd4c938a321bf2338c671068930de3828873108210342f386e10f99307e26a96d897ef38347084891823a173c4484481a8f218749b493d30b1a1204a648d6e96ef13f45bb83f30aed2e9e38887131b4d2e960048c4292cb1c9c12394b10d0218844b2447388e611e481343d387a61aaa5d0c2e10ea1288e5d2924286bf0d7c5114b9f9932327c4e28c96973b2fdc4e28bf4973721ec43e883d05252e1e41e881f0bce1b8428a4b09a6d634ca4f9c371161124f6205893c93632e1c1d389f28f675aac3d989b097231c8c40386fc97131cd4bbd4b879a5a2e825c2ca6b06812dde27e965d2a652bbe5d7834080bb01749cf40a9870a0dcc054838715dd2dc6303855a96d310dc5a8c5690aa12c0637a8aa78ad2347253ed39f025a2cb462c40a986e65af41b980a90e6a48b40b9838514462a9a054c373015248b45808385285232b40b98cb30e2232c4ba68a7c960348b40b9873506e60c4c6498385154f19dc6594a739d1a3a14a888e9090e32c0409945ab86fe2d42255c3a707622e12166cb9b0756347a050c5ab014102a605483732d7902a6438922d01522bc4398887b107a21f453982cd0e6a1c04255960f2952566c5bb44ab895629f617780db198929e616c825494e70db4438d52f059a1cc443d883d2a5e1cd4380922d01520dcc6568caf196613e42eb887106220cfc10793fb1961066e0a8940b2dee02ec0de819a86bf0ecc1d88a16859b019c916837314e60d7c578873110f620f43848701112e04b42928521080a159c6548a79059a529c6588b7707621d9a166c881109a21ec41e8d03059a21bc9938cda94f33404a538d0a94e70d7c578873110f61c041b98385196a288c92c4955837623f2166cd0b1a22255467785cf262e345204bc2cd039a43746d6403b8076025a535c6fb19f528ae32d958e801b0b64006475f8e0e1d7a1f5c3b507d5201e37a93ae8b33201c2cc4a1b8756307a4c4c4e32aa5225e472889692d71cd4069478786321e1a4b1c0091c0525263808a1a91e313fcb0e46cf8e6a4cf2149c703052506a636781a890bb0c64b45409784ca025a070c44901c116c639a8988808f51b40234513876a57ca203c4070ba6179a1afc0b124590b3653c81d7154d02c65b982cd06be16c4058885d0a260dcc5bb83ab193d21765b883ab06e63262058c0b107560dcc651435f86be05cc09688e510ae1b5e9d390588ce3014c99745138a260bba337d6f72d82053a1afcb730b620b341af45b58b6a0ee41d58a6a86bf19bc1dc83ab06bd19be1b98b69075a285a2dacb91075a28aa166c17312d616c40b98dc310420b3434b879f0e62220c41a887b107a1edc9d6831b241a0e7c6c481031282088410f820f0cde188405986710ace147c2da8405082a229c2f6857b1b06216490f8e288ce31c2c338466f8b6205cc6e18821059a1a5c3cf8731110620d443d883d0f6e4eb418d920d073e3624b7b8221043e083c33785672176147c2da8405114e17b42bd95fd1b0519be385873f274e19ba289d74d0dae365a0b9c1730b62144c18984b310ba16a447890d724762b74107811528e6584442186d728b923c62d881730a260c4c64987150b6205cc2898313096621742d489a92e9a2b7242ed6e9025a258c64985250e2a10144298adc8a2702a42d8830d11e2293a0b9c0a90b6205cc18684b3285216a442e820f15ba51ccb0888430dae1c5441285132b8a324a42ec5b102e602a418694290b52435c64987150e6221ec56e90d7129116a62d48b9d075634822d4c3b1074e2e1a0b9c0a90e16208418d88f110ba4834110839f02e616a2478c8210fb6435a42ec5b114fa02a4410831b11e22174906820f14f6584436b87151b2e583a527cc9b06e6288e52783b916d52526a4d82ee8f1f04b40f9435f86e62932054c5b106be12cc5b980a88e730c6452940a995ba30dc398887910f6324c18687390e02214cb0885d1080a083c6d7894901520eac690878f1a4502a638080a9173e38b45c04949861a30dc42984052c22083c6d785d10e6221e443d8c930e721c041d883a701522e243c7c4f9129257ea259c4b3174e0eac69544b387620e9c5c8435f8b620d7c2598a2301b629cca978d9d0f1e3692539c3b124a512ce259831b1042288c4b193b3025a58741cf81730bed) (q (ReplayFast.packedGroup 6 0x2bf22e1c8bb28ea1b2a21dca8f03f610ec90188bb0d7e494221dc1fb24a21afc45d843b098a229a2dbc03d00e216dc06b93a72c3516de01e93a700e202c401e923b199e26240d88a8f2a6a50042604479914a05320fdd3331b9500f623c956300e202c401e81fb0b6e34546a045b780aa07ec3858e052c364d94112851b040218b44bd81ff091e170c00480b30e5e2c94593942e88f301c401e923b0a36049c2db821f08f21f8ca0097128b6f01c4058803d03f62fdc91d8c8b2c365c0c6e786350d3225ec24785cb2a8e5b1436290bd02ba3e6a0fdc51d2476558c6958d40807b01c401e93e881cf147c3799665067a049c097820f0e16322c1ab822d03f60ebc54c944b17ee089478d8893132e269c4d9914d133900f60738071007a348cb328ccf036d129640e886888f30a7c15180bd0196033c3de41b792f6197424c9203117602cc4148e0e81cf00f43378d23016201fe2e08020807b348c03880b12cca333c6e89665024e376401e92030932350201ec257191616bc45d807f1b9e1a6436291b92362469c8188f9b08f2129401e88fa80ff095c1e8826d0eb2091c1f294010d321b142de85b726ce46e4818916922f646f407390bd00fe0b0c15581b69bb3322c2d78a8f2e06373c4bd843f0d32197445d84710d8a46e48d891a72062452c7cd84a5007a098c47d4dd18162369e2e083e09a4701c45fb96650a320cf4093812f0e1618b4311821f2ac630e42ee8d450e7e100c230865c999f4a049514bf78c5a188c1388dce816301c405890d7067e48341a2831d083604bc61c8bf707e62a0a615c05715e52fce7a58bf3185532ce5e192a297e7056c5c1d5171e7506262758ca7090e12e420140b181624e9c058807101ae2a3c0c48bf6816301c405885671706348c31193e91f3224e431a950a9707159c03880b127d218d431582031272551cbd0814d14e9275e5c18bc2821b49443c4865c816301c42b38ccf0442087c0588d2319662fdc0868f1b2ac619bc61c83f12a8e0fb40048e01152237d45df8df91c2e5ca43818bf2821b333c1388dcf0ace19bc3bc80710ace333c5fb821f044209c46e7956318720fcc337833d13ae229c0868078996709b413d8cb2999f159c5fb80550c5a4b74659cdcf0cde29d25fbc56727d201c2593c62d044a4b740178de31ba12c8e011825f1b4e3dbc7b984451ed92c7e6f583dc963b2c745938b1f2a7a2c8a49cc0090d3246ec362ccb317ed19c62b393e88ca7598c29140718e1601c47088de100e10b4e1a682d285bf106420f83f30cb2548401685df0ca60b7c14e8133275901c603883de835f38045488de7177e333c6eb40718d8a01c417f82f71bb2435c49c8671067e48341a286f50df259fc997801d1bb606bc12a8623050d06beab182ff0aca08c444980e304ea06bc76097189bb7480ca3a86549bb31b1413d8df09b5b480c2ff8654986710643cc9342810313bc25e88a3018a020256ac4ef2e3221fc25e8618959b50dc32a41ad89d606b4a9049ff88da100a362cd0b0d8925d67118e391cba54a474046c59bde263c0384005800a193a133c9ff19ad094616f829c81d3193c328808d12b5039645d823080e301c44ba80e501d24f2c126d277068903a668580e580e24e9c4ba920d07be01c44ba90d7127236b436280e5054615949538251049a45746f586cd01d23fcc1338a0b15a62b349b08ad48d8b15946ec40e592ea36b486b8071060615941188adb1bb6551c072841907e218d432d947518650396aa39203234a0b2c32d84990d8a039404f4ddb8e164cca6eccdd900f136b60388da587be2c6e38581b280a7014c20f497580e22c6c4ba92a0998310640714b1b87be01c417f8dd90aca33043bc4b1980a24c2251bcb1b16322c9c75d8b24927f44a41a5893f0c6242020a0c141069a0d2484f4141a7fa44e2038c14100e237642b28e0d1b4901c60a08071146e0502207ce59081238d20a0c1411be1008620780208047008c6d64b8b95e2490a0a0cdef0282376c3db8e190c463a3c55d8e5913f6383c1c6840d023a2e2a70cc14112923a7c55d8e0f1cfe307c6bb42679f32449456d8267254e45e26f7c5650c5a37ba597c057165d3856b0c841e97172aec72c8be72b5e2e2a702d21707bd05063858565028238146ec8e0d1c230cfc1a286f50df201145d84e0d84fa4bb4703d10502b642ea702cd0b0281380e1f895469bfb00b400e81329be7112c8f291b6828305046f8c5651bdf376453a4deb817a032c0f44de9869a42ea0a0cddb0281379638588210636262a6edc623016218b20a0c1411bb60d1499785651bb2011453a4de3819e0b6cac84ddb9bb63786976945e9bb737642b2814114e93766337831903e1375654c861a9ba30894184802f040202fca3b95910e465aa25c3c4b909e105066ea8345265e012c0228053003a435c33785650c5a0454ab1833f0df21bd4906823100f237440ee83df00f2188c39a8275113206bc071920300ae126470e8e39170e05020d7c1af23ca187a6e8d215192e37426eac62d1ba709ec1ef4dd18876038a6e7c3191b9b1cac1ab4071868a011493b970b00e135163018a99a6ba482c16e41419c3a050454c4b219a8a098c590914b0c624512699cd331b9717041f24dad9b5a3d8a6e4d0a328e536b67ae84451ebd369e13180238046112c224913e8047) (ReplayFast.packedGroup 6 0x26c2794199816611e20c4c02310720794011897b0cb2013438587930312066416582311272435c5b9825c8333062401181e50e161e4c4bd8659009a066412e8ca70972224c1188b73127109760c4802303ca1c2c3c9897b0cb201345478379046224e4b818dce833301340f2802303121c2c3c990d70462224c25c8ca68313008c0f2870b0f2625ec026862d0c462dcc3379563046233d40c480e3240612643bc819900f1062631185db0c5a329c0c484b9097a1bcc37d8ae7067d0796011804d03ca078c55892350976458c27741e58e16008c634873f009a13ac12e82cb001211e4059923b0362048cb2b826319ea2dcc40a865d0a12256c0f2426384c6435a23cc4eb1239097602684eb0e161cfc316862316e6374c02686230c5a008cab18cf50bb600bc906823101c6480c2ff8605050259fc12e42cba34a46dc2258f9882d7384c6eb84d31bf10136026816b004615942b382cb11ca34aa165c12d2d26013c1658b3682d70134011816b025a33e423c852082d7013465d8418809b05ac01185650ace04b46d781e32d26013406b80a305970c3ca56416b9b4a0b2c0b5849d094a16d417f8b73286e1b2a2dad703151e373c21f44a5ae7212e43958c30893b0b2c0118da50e164fb441c831304624e9c547837882d73694011883918b21c2c9f683130596224c00482312476127413193cb05fe2dccbb1828903b2077c0c986cb02d61a8c264857484c748ec08a80092e063e648a48263146d127699983de8597008c6d28c5912f6196c38593ed1072435c19f849d063a224c2da91a512120b2c11b84a5254e1b2a2dad3330516196cb9c93130d6602f443b44a59fea2b6a24ec23112da036c08a8ddf1c0237b475d896288f313fc02a80d7083910ee2da9611144d0f1e33c8eae86f346944498df31f31097632a865c840b170445d40b5a172112c856407195ee102c579403d9ef611147be402380e2008c6968d0b05fa2982011c0710046190c01e802300e202d41028d6f04ba442486b833f241a0d141459563063a0bd431c82312cfe147417b82fd082a0f1caa3425d807a01c4102821f06f209741ef406d87da02cc5df8e011bae2a44381806c86f335bc04683f31871097601e82fd05ee09b410f82051ade02d401180710e160974ab18c39005a0fc420a837908760c6c34b872f09b110ee01e8071040a0974ab1821f1ade30e40168d892e250f1eb8c808086f31c2c7b3861915aa0d0428e9547046219049d4425d807a09b4038923b04ba2a0a102c03d016a008c038820521ae0cfc906834505160a1cab186fb063a08c409782f705fa30e412a8379240611a423184ef1175081610283de86f31764385840323e2184cbcd831b2e4e1952102c023040a01c401e821f044202342368c38840b00f417e82f704da4a0410f8221016a008c038870b040a0de4ab18d891872177c20183c7016259fc18d86972c650f1e2ef840315aa10d4068851f1622159a1bcd23b1916373c12e943506f25b141f0437986320d6c30886f1129a02c42018c3884bb2a34a6e42058cb212720f2c46d0806501c4a940b580e202d46b781e522120cfc9068345063a1e6454141e59ba600f205ac03d004601c405a81e50c460cfc18e8345025e435cab18c390dea1bec906897b040a0a04b3f8dad0806089e31f861e840b09d41ef41fb83ba0f920f2c03d00e22fdcab18d890a3e01c401e821f0442558c61c802d04f6008c2b387c507ca4b9c4a940b1a4062b3201ec0230e164fb4038803d068a435c337862d016206de28e8a74816300f419f86fb00e2147c01e90d72ac64834011862d04620cfc18e86f90dea159c7608d3303f622ec90180b1286e1104b3486548163185c1f081dd03ca0a9201ec0710046190c011803d00aa02c201ec62d00e200f433780230e16558c1018a8f0ce23b04b32897b025e2454667953512b6376c0db93e91a66146445d81ff00121cba0dbce050c320de431f851f1a6622ec2528b1681cf134c661403d804600f40d880b1ac360894a9a8204807b01c4011862d2476049c18c81b1151e5c0ca9a8dcf280210fc1ab870d0ce23b040738d3311760fb401e942f1416490c592403d88f20d52011c0710046435c19f83452ac60c74097897b187200f420a865d274e008c86b834500e2558c19f803d0a3a25ec097831d1872105432e83f10df21bd433781fb14ea1ac412e403d80460cfc4bd86f521ae558c11380b1050e0a0435f82f7007a06dc26189a31fd906de011833f0162089c140803d240625ec14386bf0df21bd4bb9403d807a02c41138023050201c44bd82870d7e0d140978bc2816301c40588023067e1bec28f8345241a06dc1f293670b7a54ca0dbc22700e202c4011833f0df6147c4bd8345025e0c7490682a321ae19bc3858da7036e4c9c1e386bf014e08c411b88bb24062cbc6158a9b210a0d2449f41b78162008c86b8071067e1bec28f8da7068a0f843eb862d036d089e038802312f60d14097920d21ae00f40fd83df05fe09d44eb823083f734041ef403d80e202c4011833f0df6369c28f4023807a4e9c01e80710046035cb0d402380e24fa401e80b100e259942db866f0e16008c06cc81d129d008e70281fb0a3210ec1f285bd16322a3c2e18629044e180c0118b23114e114c06c834d17e236745c140d995ee2b1457c8afb01b2)))) (q (q (ReplayFast.packedGroup 6 0x15c0708341067e014416b80b481c3008c3948aa6816b1ca414885690885015e01a80231976015c05a956301c24fac073802301c232ec5478d090879039eab18023068a0cfc097864114d610cc65384970932196465940e1886e1774535878a816b015c01a8cbb004613ec38595631a2a34ac29f8f4d024e02d407086a7067a4d72070c62307be0bdc11b40b5886e02d202bc0352ac62bbcab180351976015c07080d9024e18ac07397a10296325c315802081cf551c69588ba81c332ec01184fb0e161ca407081ff0c5a1bbc1a0812f04490386358833e80af00d465d80232ac634546958f4d024e015c07085f707be0bdc17e928101ce5e848fc814b11462a1c378954c81cf118424c40e1aac63454695802309f6483419f86f914d608c4311840307be251c45d4057806a558c0118a0d0f1202d201ac02300ae1cb418c81b12476435c07084eb0e1600d49ae80e7035e093cb308569176207c4900424f80460384275805721ae48ec0d8803501ce06bc39683190e162ec40f8860a835f0c64396870b26ba13ec09381ff0d4e534c045808d084218b425c91f10c0e48fc2a082cb11962c844d040e78632008c396870b26ba06c491d90d7043e039ca699661024e141c3a185692f3900d602b81b12476008c0d780e109d6015c01a90d700460bac91d862b05ea1cb418c870b09f60d640ff81490c56435c107800906ba37ac0f4824f01ea50bc58e435da1ae008c396831906ae51241ee42eb8046015c0d8923b035e0c64385926519aa12e4260403580ae03840738623036248ec0118035035f04cc01282ea806b0384275805724760bd486b92d119160c640118885024e06bc90a8deb0d4200d405b80c103d100d664582570362008c294881312b60f9c3629031236246e401a8f9a835f015c86b81af04da0f920d7c05706320d7401140e7a1ae0c6491d8023048e370c3ed923f011a2a0c0f840719996039c65e405781c20f7c02b82f700e206bc13a827b0ad206621a6c569265e0074b30843d093a15520d7c1af00ae558c011870b09f60d3410f822118720fc41fe8429063614d428f442987be015cab181af00460d3410f822118720ff41f880e104f613ac3858231059614d42a0833d0cdd0d3603883df00ae0bdc07082758c4608da0d7c0e109d609d41a68949083222ec1f680b302d606ba1a6c07101c2188a13ac07107be015c17b80e109d6188c11b820f242e09d41a082f5001202cc0b58e131c1233347008e172a7e451a17ac8bb0b6e551a13ac05707be0bdc03880e10c4608dc10f9563044230e4016802309d61bd437c831b0f7608c2126cf6b1eca3d143d28f80846f0cfc143831d04a901c602b83df00e2008cab18437016a0bdc17e843901a22834072c5690b46154a05ac5dd0f160c7c18e886c80e3015c0118a0d07be03842758071016a106407240b580461ca413d8aa7067d01c602b956307be008c2ee878b063e0c74436801d00e2485c13d87c880e3015cab180230bba1e2c18f831d10da00743948d1d141a1c2c1ef82f701c213ac1a2851d2a9a08c445d82750a5e1a549cd8bb680af1844011805700e24eb41a086f50df202d49f58c34816b01c402b834501c219c2038c0e100ae18ac1ef8d0109d6008c17a86f506360c7419e841b0462245411b824d07e210a416591471f2e46842a080b5069a01c217ac0e107be015c19f82f50d2f112c34b42f581c219c402bc0e10046015c1a0862d0dde0d049d684eb04621e4c6b7842105e91e4e4ef85410cdd015e1ef802301c204bc0938057067a139405b80c128b218b40f4802080af04bcbbe8d0109d6008c19f831d0c5a1e4c11b8915083a2334046945900ad184e30982308c2303842b486108f7722ec3f18c348f2710dc37746bf82ba16d2126c12709f6154428e824c8d6318b43774697951e10f2338d5652c360932070c02307be0bfc07090d724760c643388cc685d70c64385856905d519c6396870b09f62c62070c3df0606038406694908a5f1ca447c861e81c30f7c17f82fb0606558c06888a501c2008c1f085690a5e2a5466340e181c248541f0466f81fa16d2320cd6f05e903861ef82fb0606558c06883e1037614bca994035806a038231fd2f32d82052a30bce03083d170e2e186138ad20b2a308c62d033115f64c783128a7314e42be45c389f631da2dbc51d21f90b6616c94cc8897033c05f8308888f551c98682ca807b16dc01e8447089646222dbd1811ef211248be45b5816a3d0225dc5d9097506662758419033112ee7e787dd0061093631484eb117602cc1268ccd02d657bc70444b98bb21e2a24ec0cd24d910a621484cf09aa2cc2214cb3d09a22caa0ccc2cb033109360598b24809b4bb41264023804601346f0834480470134011812924ee4a74187c7bb23f9064e4728d2b18b1013602680230ace078ca3787a90aca04b462c81a31ade34ac1874055a16e506c79f404d809a015491d81899f32059453a96c5220901563378779093a06240118429094a19bc02a841f07e60fd40c98078894b23940968b84893b06246b7802319f2013486b920d0852107c11883f12a8e123c4bd44298312098c011437994f20a2a131c41908424c2c0968cf908521482026c04d0c5a008c0c4862316e619bcab18cf507ea0fcc03c87790327064c2bb425d9eea45dc224917483cb) (q (ReplayFast.packedGroup 6 0x4cc08381032df5116e18d86390456116a282d24500f1108684f815b21e50b7e381928681b310f49a593eb019e082a011c1050442029c10f819905be00442b480230cae0364282863900620d0408180670ad207ac1cf84210c4231542ec87750cf2404a282c1eb005a04cc0ab4421884222fc03c442180f247dc13e965f144906be01685df02660d049d686f50aaa0fe468e40d98e1607c43a186fb0dea1be418d8639029e34741fc8ad080470044033801103d604140cc8221014e087c16f84eb004612ec0998103067a15a4317870b0a0a17642108bb1035e036430180e2835f087c12b80e504fa09bc05e81af073e0a7225dc56902af0d0437a86fb275a1c2c3c680e523ee09bc05e90eb02825c9c0ab8b6a88431c2c2108639097514163118e06884315a401685050266039c3118420804715a40f887430df61bd431c814f00ce008c03982ca8333190c0cc45558cae1d8432640838f321d840414199820a087c1108c39005a0ebc008819905d64eb42aa80e514a2254a2aac02d029e177c1d781eb08da2dfc4a985ad098a132420195210b6e01e20d7c567035d0bae016843283330044082821f044230e401683af041e07ac12b85290aaa0c6c9d68cd5022a14dc311860b0c2e039493980f3017a02fc1cf86a1073a05a4023846d051a0bac28f806d080a0fc40cc85950c8a212c2688a708c8b19140e68ef11dde2232322c64124121ccc6cd8ec48c8336dc2688d948c2f0044082821f0442155418d860b19aa184e31181eb0041184606580bb0615182eb38839e8aab30e42aa83410dea177c2368c348bfb30e401685c3ace24d14a994181830216566748a5d06d62a022aac507187104162aa8345265e011400881eb020a5bdc2b08078820b15541a2932f008a004419f810503d616542b480788b470c2cbb64595ace24d149f84555867e0d14906831d0a0e24522a9d0a102b643d2058c4412cd202c21bcc62306f20a0a29fd47327f63a62283c46d1505127638585a126de261cbc1846d0c8a18e489b4463a7f639da22dc6f9061e18e222cce7f0afe39c222bce9f2bbe3a4a21dc7892cae00c2002c29d000910ce236971288530f7c1f082f703ba03420abc8d302ae3f2c84a82ab2121108646c906c87cf3a8c71d8e6128763a5a1aec94d12010d362ef80e924161a82187c46326850c262ef865485eb198464342eb8442087c38588b30a76254a169d5950ae509ee2359374849f2b0465a8e3b077202aa126c7371ad9080e22d8402835f45248b390bb21b21ec48ca41ad97d63a7c6bd8d171cba448475240e5a48a47f40228344806b01141874011806a00448fb804d07c900d6008834524ee0f940089355068900460728035107200420ccd1b92172451c8d982d32355039e016872916d1036630b82ca80472d4421b862280230f7cab1803500460934127801105fe039c1a081291c2a03640cc857d0461066638593330b85039e01a95630022093417f8a8f1752033437c86f50df6080c12780230296036497e85692d3a2d4206ccb1b0023558c126824f006a008c0d783410252004470a80e70c5a170c06c4011806a0d040948123242e083c01183d10e16095c67a82f704f61f742b48011229202cc0048e011c12333470b953f1c25004690b856903320baca1a93a30022118c0d69521092e483caa342eba29229d48b3967121b21e948ca41af849a0c6c19e9563049e06bc0738b2d006a008c17585c304610baeab1824f035e18b216cd6091bb90a4667b8d611cea2f5ca018e78846f2f7c11b8d04835f0c6c18f8035004606bc67a424f806a008c62c8a7d1ade129420e83f305ee0bf43b7424daac600d4011939f068a0cfc60981230df61bd412782fb060609345a842759c8e1024713424f806a0cfc1a281232ac6304c906939f035e008a126c3f90edd08de74a8e49177a3a320d7c6f50df608c42b48b51170e190421b86230595015e97985fc806b008c02b83df006a06bc01182ff2ac60f840ee84590b2a115c663936b27a5081658493d28363367c5f941af87be558c0d8820506821be437a86fb035e00d4011921707c203d40ee83090c7e0b6c2fe90a90d2d0816011803506821f1417b81af063e17dc37a86fb07c20774068863f086617f20d8c1b1089600d401183e101ea07743de936727a506c6ab181b1035d07fe08193d2836309ec17b80350f8a095c028921700460f441f092f303ba03442ca8457026600b4081841f2abe50d411881b1040a15620d8c87f0d7e09320d7c3df068a0cfc38581af0dea1bec16c844b2ac61be401a802307c24bcc07a85fd0612190416d861d17620074854843c835f0f7c17b8345067e00d43e295630dea1bec01183e125e607742fe80d1087209d20d2c1f106b100d601a80e58046015e39681a4806b00d465d805707bd02d614586050501015e05a8057006a2e1c11b80e5068a4eb41a09281063e190424c83f90bee06c2072c03500ae02d45c3823701ca4fac0d7928100a207fa11bc017010e02340ffd2c5093106be011833f0df61bd41a640e5816a015c011843909e203940d7920d067e19040d8c62d0c25039605a802308720bdc17e80d10046283405a843700ae039205ac035197602d20d7c33d198d039e22584f0816b015cab180b501ce188c2b481f114e9039e580802281c310ec92140b58046) (ReplayFast.packedGroup 6 0x208410f89150c161c2c05685bb0362501c9ae8603004102b69d6851d024e2084906821f122a088438580ad03621cfc453846712a6121c47384ee815b4eb4410920d043e24541fc88a6803f004405680b70182079c00f40ad802202b41a28341044218e410f8105021a1c2c07893270ef20d149688341063e59c420a814f035e02a47e1818081e31de418f80110296053c065861101e217f207bc0670596038c3118437029e1de2056c10d1bfa014c0088067021a37f4082870b015a066404a841503da03dc39f820323ca224c35e84ef25de1316054853484071c2c10143bba31a454c3189196833304140cc807884072a54900855912823f3c9a84199804659c49e996f6815b0044033810d1bfa041416580e30406025420a80ad0331080e082801100ce038c165810d1bfa008c2e484c5015a080a0ccc0110fae0b54385862323e617e4301819904422ec2082c023020a16f41dd83410df60c7c6c14415837a18fa02bc43d00ad0eee011810526ce04349e98564820b041408680230aca10543c6417d8b9e179c437840d13fa33441dd8d90820b043464d8011021a15940be853d1d8204120bec011021a14e4082810d0a721594011870b27da004416b93d30b1a040c0be895324ba1844b8c8221033114e62b28023082b59c49e9410581520412086c10d082a31e41a04415821a049c20a851f05a6055a29acfc30887427c0ae8f7e882b1bec6c242d3882a3442086c10d068a0d04b32821f04421bec18f87992e2505164b981451afe3cda086c023024e14646c5810c8333019c14582810c460ce4302803d0d36367c78b410d8046157408680110e164fb405496f7020b3f0c082410d824e0b4c2fb810d024e0b4c0cc85f688771bf41fc860d23e2351432a943505110b4e097870b067e18e4169878918dd0b4e0978639033314641754081ae3213bc067829d0101008e00881eb004602dc072801f803e51643c64157a72e2a0a078c6f514b5008e0cc87b70332004401181eb05a603c41a28341063e10ec07292730176052c0ab40f1802202a40f5843b01ca0114a9c80f1265e09bc8758141197110ee00880a903d63f0c7bf816521e5080e03c82d7002207c4b7b926d0dea0cf468e80bb04050b4e0cc85688407032c30880b50b450666008802303d6080c0cc831b1992182c05e8d2d00f200449d6831b1992483411080bd013e34b417c860b03d61c2c169851d0a6e0a2498885672aa614e4127c1b100cd066600881eb0332093c1a283410ca6088437d86f5063e18e41f880c70aa2029c0a78156849f066400881eb024e093c3b2925d029601e2127c12f024e04540088199004602a40f5843b043e17dc1d780c70b86093c03c827d0aa510ee0978199067e10ec31c80e501762c242218a512a65110e37a862f1a3910ee093801103d6170c03c41998022080c01181eb0886087c1108c39005a0664478843b2baa052c3c684f381e6039221dc0110ace10ec07291f704fa09bc36587812c8510ee0f5878d005a59c495895328333110c10f8221187200b40cc843b014d0666221833d043e088461c8203002207ac3858199117e4c449998021005a053c0a587dd0196094a0ccc443067a087c1108c39005a0044101802301521c2c0cc80e523ee09f413786cb2c8617745bc87811ba9066628e833d005a00440f5870b09e606640d883fd0a6a159a279c51d2aa604540a7854100ce093c01e44438022080c01180a903d60d1488481150a3a019c2b3844301ca49cc07980bb2aa6052c584824f08ae14e4222c59509e61114869901689e743bc0ad909888af42740ad90f088870cfc1a2851d063a04bc08a80110e16110c22b8c29013e0a2c14080bd290d115e2b380a903d6554c127853d0209110e98893330515080e0118203241a4eb4664821f0442245405e80cf075e027c2798443018e4162221c51d0886118482c444389324162169cb791925080e01180110406083c10f8221075e30e4016844301ca09f407980bb02960b4c063830d03d6115a169c44301ca02ec5848203043e088461c802d0296008c079827d075e083c008830d03d60b4c47884578152019cbc58e2308ad0b4e05d870b067a148c169853b2a65148e5f48a828887080c10f8221187200b41d7801103d6110c30983410a461bd41f8878d0aa2053a309c221002207ac19e8079005a0044385814f0296032c30887dd0bfb188c12944438406087c110801103d617f43c680110406087c11085fd08862de4309444384060cf4008821f044217f41d78023041e0c346bc81eb088604143e18aff09e3173c16f44438e16177437e42038022008c05481eb0e160d1419f91090df61bd418e886d02de080c22180e501e249cc0088ff321d62eaa221c0792dee49b422180cb017610dc2d14203867e008c18e910910da0d14097820309e20392127c1eb0d3658ac12744f1ad520c7427880bd04aa185e311828289e3159c5bd8277034d080e19f831d221221b41a280110c2e080c0cc4379817a09520ccc1eb0331080e0088345067e185c28e831d025e07ac1018379067e1be437d870b016a100c0d894e509d5080e00886fb0c2e147437c864509d62e1c10184f08c8b14740f581b10c5f0fe454146178a7a5bda0ccc22f020b04140b2815b1e6d0416837815d1e8d008e0cc81050442008c22d83410b6f))) (q (ReplayFast.packedGroup 6 0x20e37d8cfe80e7350403785df08da0c2419c802f053a007c05e967f00e6188c15b4073803a00b401480730a5e159c131407398b2020c0398614810713ac62c801100ce01cc30f82771d3501ce37a8729067e157c041406f8022007c03781ef00e651ac67a83f1082a32ec1fd8699086e0662039c01f002201cc051d46b19e901ce00f806f03de00bc1f883fd18b201cc2aa801101523f0c017973b07f60fc400e84c700ce079c8bf9151033210dcb2186a32626028c16d9181202e45ac23a82ab179101ce154801f00de0fc462c802f0a960fec00e8011098e1c2c27580670ad20a0c223804300e6013422284bb067a181a154c2a900dd07be04683f919e901be0378cbb03dd06be6b58e971a0e2f840d78e4a884321cc17987cd1082143a20ac6592d460d3667a830f8bbe09fe115830e83df004413f806f0e164bbc05486992d525a9c7e181ef003e01bc252827f002251ac67a83f501ce06620f7c01f18b20044a3581ef19ea00b42ed954d0296158c210427f80de007c046846119e906662b88577099230ea071c0bd017e1a8205dc69912b6191c31e80c30699020e00884eb04c60ffa037c011003e020c03780bb01c503f62ef855481c729dc0338419112613cc51240bb802229dc38586b70832019c07183ff01ca0d1419f80bd017602fc09186fb0dea5c9c0a5827e80df01bc07e414585b60c2a07ec011003e020c53b84eb00ce1064512406f8022007c0418a77033213ac0338cc104fa03941a2833f016e02f403796a902461bec37c831d19ea0a7461984028107004400f946b19ea051407e801d005a00bc00f80110ad2159c0968c59112e0d040cd83f70106568c37a855b2c86070c59b81ef0345051607e801d0332176c3ba86830289066e20a814b1372068a0a2c011003e02a47e186210ad22de4096939f0c36019c4ca826f028a4f8493f81a281fb03f40cd424984920b845d942498d422ed4129419b803e00442b48567025a225c3118341132a1bd42ad84c923da1a8405e8a8881fb176c008801d005a00a432f801f0ad22de42b384eb025a31649cf889709ca019c20289950ab615ec0cd8f6704de358c07e8f408337083c90c8271028a1f0c7e18a5504921b5468c871514ce337a0ccc01f011a33d41f98c5908a60044385819b067e0d0408a8be909121584386820f0cbe1cbc1ff81990cf213aa255c5a9096650ec166425d8e060972166c4ab05991226385801f011a33d40cd8be9067e0fcc62c80110e5215a424493c707ff019c1f3c0e304fa28920ccc949015235e41f38fc30e8e42fc0cc889b1a6e12ca0cdc01f011a33d400e86f507fe34740cd802f09de0fcc261801100ce09fe13f84eb09da1adc079889289df1924151427f8022038c5129273009a09fc13b827d21d605047f98b6a87ff007c0468cf507e631642b186f5003e023467a83f318b20ffc0168b50891311b434c44739cbe395472d44578e664a32228d6ed1c99001e30c80070511111e223971f051101a6034924287670ecc51743ef9bf637fc4b18cc507de361a222c419144a46dc8d2914927d611cc6f48266881f188c59441e78362079c72543c181523f0c0cc42f9975602446cc424f911e439c12742cf9ad63a4c6dc8e972b823a22130cda32c5e0efc1e08c9884bb1c1477b8bcd1c8d05f611787c315fe1c0c903817c84a30a2c53c8286849f396471a95931ce106666b58d071d1e0c5c0cc41ffa30607fc8a942058362080e9fd94271d3107fe20781b103ce2f320f6c6592686094432641e78812103471541b18816103470e41afa2423a3a0cccd6b0eda2f820b5ce2302d50606a3682eb10d901a6399944f00d104363a1814e820b0ee41d88a80815b073c0e68db080db345c1b58dc480d33b9c72640479dce205a011d15522de0aac80d401f8046007c02680e501e6172c00f80e5017601bc023802300d208142b2406986361eb2023c01f01ca03cc008927300de02f405b804d00d2008c385855d264602b418d920d275a0e74107821f04fa245409385190a3a0a3414f80470bbe4fb4459846d12a601b438684030af610942a98105021a0b3c0ad8260821b33741b58d98820b1cc443d888110f220f43fe882708a2113c08283850c8104162f4840b288e388466983c11b2502b600f80e5004615749918011016e013438580ad067e0d0410f827d122a049c28c810527da02a47e18552815b007c07280bb1612008c2ae932301e60044939804d0e161bec18f810d264e4fb403380a91f862ddcb89929b0159043600f80e50df61c2c05b806f0c720c7c082c7890e7e10cc32e40ad888a115a00fc01f06364eb49068221015a1222078c103073d02b6056801f0636008c008870b01e24fb466482d505f23f6408240f1803e48341108821043e0ebc05693ad122a031c18d8011024e1c2c28f84d907e21014305811500f20254931806700f20b548f997290e1a083caa38271073e05a4078825d02822df465c82e91a2d03c63988a55028221ec53d939914ad02b600f93ad241a088401180ad026607fc2b240ad803e4eb428e80230636182c9068221043e004438580ad27da332407882f9020a4c4431085c72812093a082c28917ba14da056c01f241a088410f8023002203c4056806681e34eb4093882105aa16f44a98cc8815b007c18d839d275a1474011855d241a) (q (ReplayFast.packedGroup 6 0x1be44a68cf5003a01e422d833d0c4601c44628043286a0ce41444079803e001c37c894d19ea0074039c31d0c460944141837901c901c6003801100e5001e00f81a7000e0c6cabf920d275a5bdc7fc8071199202f42b2850480e3001c00f88210047039c67a40078022069c00f8083068204b403c800719ea022c04380b7018601c4a3f830b016a3f0c0118902816b021c04580b50046238205ac79f12c209843e1858b12cd001e008801f000e02a47e1808300f20d0409681a7009902061d583b11a5d01362b29194800f176c03c801f01060d040968123034e0cfc0868221043e1c2c00383fb0876159402640078bb601e400f8083068204b409181a7067e088410f8011000e09bc30c868f053a019c2b28c33117e2892003c5db00f2007c0418341025a048c19f8221043e004404080070672019c6198892800f0a24003943518660ffa040c01f01060d0409681a70ac901e600f8083068204b40d3833f021a004413e82710aca050429a80a900f224ec67a40798052007c01e80110106069c19f810d04fa0d04096856500f207840ed870b0442048c10f8d4500ce0a94a9080811981020e37d801f010602d2038c0c5018602a434f807081070c7c0d3814f010603dc0a286b50aca1de4026c04d1c0d051607b80830df600f40d3801f267e3d9c17081450cca3fb42b84145868a3d9c137933f05c200a418f814f0d1a06b207bc01d00520c7c0d3814f010600f400f812d067a03dc21a8565050609142968e0681ef020c99f80f72d520cf407280112d52051414540f781064cfc7b382e1003e04b400e8029063e069c18e86f9002200f4346852d029e019c2b2807901ca03cc19c8c331449020e37d801f010602d6b508cf48107007418f831d0022069c00f814f010607bc1f886050bfe31642b28141035e548418480b528660cf413e80bd010203da0d7c0a91f86344c68b89d91a3502d618e8309053a59fc05e80e50169020e18f81a7029e00a437c86f5007a007c041834504fa2b9c0d78d4110ae199a0d7c31f029e00a4346868f035b14b43c64083863e069c0a780110df21bd400f812d0aca06b430f8277098a548420c846d010506b60d3801f025a159418f814f002206b405496a91f86039422141ad803e04b400e831f063a1be4347846d01060a7461941a7803e1c2c0d3833f06820884091885e834f007c01e872902fb1becb5093690b1a33d41fc82b0807b007c01e882119ea0c4c073c1770a1211b42bb40a382b642f2039c0e301ca0922038c08d011627ec7e18a9a807b007c008803d014501be5ca83a7175501766cc8cdd1792545471a403d8022007c038806f007a039c0548fc31af200a4039840507e20fd41fb81a700ba25240d7817d23310176202812d0a4234ac1a095bd062205a402e91988087010cb4b41a7805a069c30c933f0c2a0cfc5bc826f029e110a039c02f054600440548c5900ce3f0c0d7825d00e6069c154826280e7157c8c1823722a500f6038806f0022007c385862100ce01cc07380a91af206b432d803d080a12941f983f1129206bc988849b013608740d8817d845e098c0be94f70456481a0becbe51d323a748908d0c807b01c40d6865b003e00bc008806f01ce0a8c054807300ce18843858c59035e0974131840d2622125c1fc917d007a05f42f882772265098e72c8e530cda398212ed18722ae08de2068274835b00bc00f8071002201bc07382a3015201cc03386210e1606b420283f1083204b49cf9311068256f413e831102d206c402ec05d1d2e3a243368e8e80bb08bc02e817d107608acb6f422fac6e35f2115c4b30cda34c45f641b1a316464c2248f82835b02a46bc8c59129206bc0d8918722a259340be94f70cda2104259887282fb2b64afc8e9881cf0074016802f2a42195c07e80e908d20a74b3f80bd2c7101ce00880670c423f0c57f87c30152195c2ef864d07e631641308f69248d01c60378011003e01c4a9080a900e605f420280e7081d05f60378071003e05f4039822f0022548462c822b04ba35e40d68add046e0a441f7876709aa219444d888b04c6455c35683d9174506b662c952123321b140d682a9881a4612117c01f18b201bc038952102fa01cc008822f0f861c0c1308aff1af210348d394f705b6481a13ace59195e356a131c2f51b6a29cc68141ad88e63944727417d80e6188a073c7c30e062bfc6bc869b29ee2104073870310e61d6c25940e79af23604439407380e2007c008806f2a4202a40338fc300e607bc1f8843718b2157c11581af0776460c2068e5880e7004400f806f00e254840548fc300ce01cc25283f307ea25ec247822b035a039c2af83bb2322135473f40738bb60074014802f08c2261c201407184c601cc1f882a9003e316400881ef07f600bc03783fd02fa35e427582a304ba09d436289a90e76461c8c983ef0aee1f7c16c807102d20e5455f4275a30a466454d8275179e393c239417d802205f21fec26300e60aa400f81ef005e01bc184829d2cfe471405e82b684c701cc1f8801f18b207bc03782628553007c03983f118b201bc0f782a90c4505f611782610f8635e40be8571147226c42bd94ea85b728e4259866115b10aa61f88263802210dc21a84eb0abe019c13180a91f8625d48c84263803a00b4014802f06120a7406585ad12a5066637986f10805) (ReplayFast.packedGroup 6 0xc6446e885b00d2049c0f9427784ee490a117d0d7004507c6393895b0dfa0d5c11f83ae80d351b4117400f80460c6455e80230632003c4a8806881e31c9c75f94dd06c20ae2034c01101e2008c18c833f041e48ec08a806883630c6438588b301822722034c1b115ba01a20d8c1b10daa1b4c3888ad905bd06c6398944f10f620f40f840f180461c9c18c800f067e083c91d81290246004407881b0853f52ac20096da84ef0e145d3413fa8e204fa0d8c1b110f6491c39887e115b2322436a82de836320f40d881f195ba4fec56c40f1867e0044385801d28d622ca007c0230632003c12381f1247d02ee18c84ad08ca0d0c10f81ed0dee5bec9b89694801f008c18c800f275a03c442e40698c0201a2007c0bb0046004400742638b9a07b2007c30d001e180438889e68177008c18c872714a6008c05d94dd02f621720e0c5cf0be902ee01183190e16070405d94ab208a178486b923b04421d3c24e40bb83820044011885b017506a626484a080d301a40d4845084c329ec9fd8a2884bb483441083190e16155a007c73110f61c04300876703621cdc6b68d5d001e162c6a841c180220c340118701036221ec923873119121b54447873b101a1efc86b820f0bd235946d98e8717b6315c74241b18e0220f43b386db0e6e1cd442a85e91aae083c7658ee681770c3438080bb248e1cc436a86d30e26223c7328e3d101a17a476f81a881770c34380887b1102220c3b38769106a1cdc36980bb001e0a7c6938d69171a15ec0d895b681771c0443d87670e6e070405d8d1f1a4e271469041c18da61cdc12e8d6881771c0443d87670e6e220c41a831901763b9c08a8343041e41046a48d6119b229a205dcd5314ca33646a340238176001c906821f002202a401188210442092205dc0070046004405480bb003b1644a38958919ea00bc00e89528177004400380a900461c2c05d810d91ea09da05dc011000e02a40118993061a02ec0868c0b248504360118011000e02a44c980bb061a490c6718c3700cd02ee00880a9000e1cdc47a80670c46106478089fd1aaa10246a44023802202a401180bb03820984131810d04cf264c0034261802251ac1a641c1817600440548023000e0c340e0868b00ce098405485d90466490c38a826719ae295c67b818719c1099e92187150daa1c04447880d0b12099c2f342618382001c00880a90d16176401180bb0db61cdc369873110f620f41198b9f06da349c68f893d0bcd070600880a90046001c15481c10152108c1868b8a83830c3405487370da60984007c73108ca513c5cd820f080a488ca46800f0036012c0e081ec855300440548023061a02ec086ca230e6e1b4c5cf836d1a42347c2c58d26817700440548023000e51b427e80bb0cb2108c23293d7102215ec578829d10ae04345d7830d2e2610141a1802b041e07b439885cd10f6220c41e88350bd6520c14fcd6114d25aac693429d89fa04b4a9840bba8da00440548007017633d453b846d2db6159a05dc0110152008c00388dd002202a401180bb052713f400387230bb2286418e831f030102ee00880a900460c3427e946d0e022bc463f8ce90e6221ec441887d107a1e544008835053a5ae4149840501760454a988453053e349468f847f17010a7e1b687b319390a76380887b0ece1cdc13042918ace1c945cc42778b22252c27e82eb0ae62e44311827704fb04ec9b397192d5909de9dd8a8526161074065861104aa2662131cadd0b52271416642619a4e0db464f425d9a9a162c6ac42498b224e944a940239042008c12442518cb249420e6c1cd031509260088a4f070a0044906820f06e65bb4658424583ae07345574237a72e27da115d643138d0416082822b175508d69f588a72cc250b4a03422f92b62862115c105076507fe0568a8083df032c14f839c83c3530c23284a083b737043ad8baa8363197c5ec41af8822403ca4441ad823a2f420d3c23501a103de28e80f682fb102cab641458e7e16ec2438570828314844e086f32c4502064ba81e7233d01be040806e81b34fac06c802f01f90436b5180ba81ef37f402940e585e609d2014c5e1005103160978b96817b59c41de9532817728b429240b5ae32055c09d85bb2a65028e369860e810f341c1b58db881070dac66e4071957629b45408a2f072e2b0202ecd6b051e2f8202bc1eb186e32da014c95b0176022c074401fadfe29bc2864007803e575c3858007264e00a2026c05d1a9d00f69ae920b2bc100a602b801f000e00f4086870b27da59dc00880a91f8601c40968c59079600a201ec70b000e4c9c008803d00ae019c00f870b000e4fb40548fc3285259dc107841903ce454413a804d0682045404181e712920f045e58204810718848c240578022007c385800727da02a419f939f0df61bd4993816f1f86015c038c41900ce15940ff4057803e00f419f804d8dea05f2003c0070636254400f40438146441a014c9731245001e00380290d3200440548fc3081d00a600f8043068204b4008800700ae00a467a947f00e20132014c1230e5e0cfc110870b005222ca026c6230099015e00f80430682048c19f8221043e001c01e808319ea482c0448087129a067c37b86f100ad020e01e801f00860cfc10f82210682048c01480798b1a254a038cfc304c21f0cac5858b070a50f2021c01f000e))))) (q (q (q (ReplayFast.packedGroup 6 0xc2201ec03d00e31edc011403d80464834110821f063620843858c39007a1c94a6596da807b008c9d6831b241a0884093825d0c164b4400780110e1600f41b08245012e07ac2b38235135641d487f8fe121f616541b58e1f08ea02bc488403d80464834110821f10421c2c124873f0b22197466486890ea9008e01e800700e2008c158803d000e01c40f88115001e008c28189b500220c34055841903ce195c0b980d927a61b8c09d4023807a001c39683190e1607c4093812f00460252038c03d001e26d4008830d00e2159420c81e7063a04546fe843f23360bcc71f8e53084e379a038c011007a001c18c800f0e1608d418e9755024e04bc541845302ae26ac28e8023012a13040178467054609f4107818f038a090c1a9826f04da09c435180710d9622ec26e8dc91c1d01c60ab8a8308a60454a4f80b509d201c4451418f9c562adc5f08e691d1201747008091084e400a038c5bb038e05a403887031d1e3a2474b82391da101c64da830d10ea22243cd929300e2063c0e682f8835b47f48114023a8da001c01190d6803f007cb86971282e706b40b940ab801e001c0088aad0155079e0f38956815725243b388731136210416780ab27f6550218ec03d03e10c0638192fa84fb00f410242399a1e3a5a102d0d7000d001611f8243000907c691d8006835b07ac2b4824521ed061e4a480090303481c1024173950236646d88da1030e363201ec285007901364a480a705b20132055c87510e6209442085eb0dc2173c28a8e5281533a3c7498e8900ba5612053cdb91d1e35ac683890f17c1017602e8e8e8107341c7478d6b2a2a2f82040c00f083200242af84eb010100f6041870b015600f418c8727012a21c400c8180812b148c2604083a47600f601e800f00220254053856303d60454baa80a9069a0c0404182450471029e01e8095015613f42608127025e2a0c01787992af1025601e80ab00220254463856500221644385953304fa0ccc39f403d8022003c0b981eb03e6158c0d68765014e006401e41738156004404a88c702e615920c0c72706b249f43a940e9868631b437a831d04aa188c4e940ab830202ac0078eb501d10606055831f063a1bec0c04073863201ca055c0ab131e003c074c62306f102ae00780110e1613f4175946d07660454baa8127025e17dc0f8895b01561dfc8e280e881570c3408681eb01520d3418080ab01050ece27e82eb06864eec110841c860b0c140ff842709cd0e5e27d87ce872b075c2318e7a86f315941bc4255974209521bcc0090832079c8d2436183d62eac5408cb91b3236a40ff80911f790d361b58b7c8667164404a85c70d661d52055c245015506b61a68083060209147f09047012206b204ac591012a142c19985711a765b5a1a6cbab150236645c98da0815307ac08280a8867b33ec734430186d629720b9d3bb0b2205ca089c96d022617da17acdbd06d63432026c7030e7621cc3ef8841009a528443785d11d310b6639b87351aed076e6e28db903b636f214bcbe72bf22f820b9c01f114d00f60a7803c815302a45d5409783d61c0c7348097085e341a054ca811b3207fc055403d8ac6553a007c011001e00f4310817322ba001c395824729dd00f60548297007a4efc007870b264e02a4007803d1f2a1b9414b8319241a4eb41cf8169022a083c00882f52dd20c0453d82d886031cc443d883d0bda58449fd8e2e85eb02a418c803d12a202a401e83190f5d0ac63858aca84ef04bc2a38914807b00f465d800e8457067434340e1860208aa01ec2970152004401e96e9061a038413b87b51af20044380860124861c447198dbf1c1656e473e427781c21b9414b8d79002202a401e96e9061a490a070c0a9007a5ba414280a906320a5c8028011007a5ba418680e125a209c46a5827681c30a5c0548319007a26dcb7482b0807b0a5c054801105ea083c01e923b022a35e407084ab15b90c46a55840126d1038692186d50e220b7c3f0403d807a0bd410f829701520c64385829e807b02a439382f50442087c18c870b0622038491d8123200a486c01e826f0012159444940e186220bd414b801125a2352c107830d01c21b54389871105be3992188c2f501520c64138900484ff098413f430b951a0e7a184c98713fd07168b98355038a4dc4a99427f92b609fc01842f5a1ae02a600880a9052f263c00740e98cae19ec7ee812f024e256c32680e9241a141c95b846b122a169c14b88fd01a21f043644261818225340a69694818b049c097870b00624ae4062422f84e209bc01041b18e4e4a92034c1230361008e10f8987086617da007c02306322af411793ad001e483408a820f00d2008cb74831900220e7c0b4826085b70c64906821f03de3324121917284c3098436a86d30e221c3c51482df1d150986398887b107a098416cc73110f61e54300944f157207346dd422f845e087c011800f2dd20044186806906321c2c16c8d79059a1c3492142d9801e13f4a36822f0442087c01196e905d630e215cc9b7025e09fc15c4069801e008c18c870b00d220849d680f1101501a60118727001e5ba418c870b00d208bc10f82cd89fa286416684012a610b36a368a19277648a426c42b9922a08fc30b42b18e4e28645419005047e1002154d6e909fa237447a84652a6207ca034c22f0442008c393800f2dd2) (q (ReplayFast.packedGroup 6 0xc6436c800a803b003c008800b04ce0b64037801d2c26021c61b8230803b010c3c7804303e61c2c27e800b0e46016c0b7946d0086049c097829d003a18e43c489aa80b70a4c005404d96e6001a021c04316e6002a021c00b197e001a00ec00b11f21c8c38589f90dfa087c106400b8e16002c410831b009a435c10f822100861cb4480801d11ee256c477401d8016013486b821f0e160c6c021801d001e004402d806929860c44134873f0cb613740ed81eb048a188c883404380e6002c026923b022a0c6c410801d001e004438580432dd233d407892ef2b5e036c6dc8be11cd2392c1d88c6280870074005804d21ae087c91d831b00d208844108987073e040c4a084610ae207bc02d800f09ba1a646fe967d05a609dc0218a512d0e23fa021c5bd0c46010a034c04d21ae088491d801d04a216da02dd0d704420c6c39394dd02120972026c01d0e164c9c003804d0e4a002c18d839f2ce22e62026c00b009a003c055801101b6021a026c04d00160c6c410806d1bfa0e7c0bd8940809b004400781050156001c005831b003a016c0268069022a182c04b807103b60cfc107839f02d221d4447879b101a0e540c5859480e307ac39a8e711a261f2c46a405b800e002c410801d00b6087c036891508c234e202dc70b000e002c00e873f063600444b680090c460b4427e8235065614740a2805a80db4eb40054069904225b447885250a0217da011c70519de3b82005c0730022003c04080ab0016001c86b820f129201bc053400b8156002c38580230632435c10f829e80b749dc45d402381022524008801d197602ac007806f05b2076c444884f00e20dac5be8d0d1a2e0a54689400b803a008c007801100b6001c91d90d70252048c107821f04fe32ec26e800b1d4a37146bd8beb1d263a7c3bb83bf0961002e0058bab1b72371c6de8d2f1b824fec14793e52bed002e26e800b00d201b40418e9d1d321ddc1df89e281074fec41d884523a21efcae0883f17d901b626e800b00d259341df88c92dc60a3c74c4069972a01a449b95b680b7008c02d923b0e4e0c6409490d7043e02ac802826f04e206c400e8cbb010204fc2b18188801735ac7448be11d1e0ba4005405b801e02ac00e8cbb010200440419613022a01bc036805b2189020e007801d004632ec055801100de0b64040954b12920d041a28cf50df6083c230857702d2020c4478889101a4a4c03493fb1a1a120c0ed40839b72020ca3280a881573b0400e4081803a2aac011c073015e083c011800f0102137434c8011061a188c78980a7936a223c444880d23a214fc16740818046001c18c801d0cb202040f880a7015e088405540af80460812055c72d026604041ac40a786322214093812f0051020600e8023010212b400e8659000e049c0978261005209fc10f82b8810307c4011c02300e71c2c993801c80e334bc1b58ca480d335c49fd8d6a807b2a849fc8aa480470074011803d00d2108c158403d80461c9c18c8011003a003c385803d043e088403480bb0f12216c2f18563130a262a034c03d043e008c3938319003a1c2c15482cc809b18d4034403da1ae008e142800f00220c34011806d010e00f42b1804c807b008c00e803d043e1e24a36891503e501a60f580090c46159c02b8305235900f601183452dee00440f586230ace381a011c011007a1594011403d803a00443858069043e188c0388789021a164427e8915114e11742928485007a5ab2038c0b7018649146b3406981d204bc039833e80b70b643828889109e318c7368d5f052a39c202bc6230ace4412026c0090c463c3402b403d85aa1a743aa4023a75e164446386f30fe206ec2b9401d803a0c6c4a88022803b007401e80070046435cb3b821f041e48ec08a96e90632003c008870b00de35e40f3841900e20c442b480e522bd00f6011804d21ae083c01e800f2dd248ec00e83190e4e247c385921b05b2004403781e70ad2457c0c3805c809b0044007801d009a083c02d80091292029c16c806f0301016e034803d004604b462c938f072e016a034c04d007a083c007801d05b2004403780870e06008c007856714ee079c127404d803a008c0078011273e01bc0268008807b008c00e800f007a01a40969347022a59dc10780718832079c2b2915f04ea01745e5820280d3201c1a0403d900e0cfa00ec02300221c2c01e801d00d2001c18c923b21ae04a4091821f06ba51ac4ad4069885600f202dc19b0521007601e8023003a001c91d90d70e5a04a4034403d8046003c01e805b00e2001c91d90d70252048c10f826112b633d4040846d01f9020620c84eb0ac202c41f3847880e31c2c9f6805b007a020202dc03d00461c2c00e8007063248ec86b81290246087c13080af19e9007600e8022807b008cb74812d000e0d044038023112e04b402d402380460c6c90693ad04420e7c3a78023007a001c038872d0e160c6c90682211042087c48080ab073e100418893ad0022031445383cd03d608bc1ad40ab80460c6c01e8007241a08843858821043e01c4480872d116605ec1d1864b25c501c6038802306360e7c0bd803d05b6001a038c0ab00e102be23688b312a61064a0381988157008c90682211042087c9d6812712a649f418d803d000e0c2c13782710046483410f8221275a049c4108c390636256c3858235036e) (ReplayFast.packedGroup 6 0x73c10e41ab988e28fc6358b5b0356024433b87090e6e1a14608840527d24eec360834f077a5d545fd85a11d72050c6304231947a271451d41ab988e28fc629889118d5062600387b88197032c0c4800706fe31f20c4c0cb000e290430040e381c60edc1da8a3081970dfc0658189000e038e52583b916cd032e0c4825700860f4406583b7076a127c9d393cd110620d443c91d111021da4387800704ae0cb445588ad143e19acbc2881903f207540d586de8197062400380cb0312010c1e893cd110620d444087fd10f6200441e800704ae038c0d289d4843f195c10f418986fe0622110c6d30e62088443d422f84325bb2110c58107d9028e2c4840b0145087e31086c68313001c380860118a2087c369873110f621f42c08188843f001c2c48c42843b1c044df97850da613d2102c203190907be090804681d3001c07441278c021d24b7640438086435c093885b06fe57c43998675040a07bc38083871586281c7568ec2840b2b841c389c515bd049e021885b06fe081410e804321ae049c09f87c50642055ca6e83e1073a0a640c9c193135d049e02190d7043a049c3008c5118ce1c4cab792431736102c1f641998bb20662103c5cf262d081610e804321ae0dfc103821e81d30814074421f9d86049c3008b9b18be1044628421d8086435c10e820d9482083210ec04321ae07bc10f80e9138a087210fc04321ae07bc1bf86011006011c62f421d86fe032a106c37f024f180463e40618e4e529410494cf0d26090c09380608413091c45c961724f9080e17f86212e6d07be2ae89ac8207040c56f40438086076e00881cc8087010c06cc00703e1010e10180d90e12010c00381ee81b30dfc10181db0e46250c06c41db800e25a40ed42038022080a103c0e9148208164e280ca840702cc3dc81f104064d1c578837306fe2fd4398840b1735080e0f781f186e60dfc64a41ef8c0203120edc7b9018a1804074837306fe162c5fa41d3a3fa087402293ba839b0e1c56b4059acda01620e3c4fd05d507160038d0a8377157424040c789fe031a0dbc7190cfd038e071849e831b21ec440818d034d06c60d88c4c834f28ecb5c8c0c81fb51bc43581a6803f13f407e801f028906c64e28c5a834b21bc42c84cf0816493c2bf847b0fe611320cdcae5076a2b3a0ccd46d09fa1f420c9c58f08d6229a0c7c2850b425b6c2b794bf2031062e14285a100e906265e08a9307da15e2058c701016221ec39886d32b3d02c640f80b0830f490c40b8711058906063618ca1163d05ce19088ef02ae1bc44424157864250043ac830a829b0e1c531414581fa4eea09fca1514360edc474413b8e561d6415182a123ba05bc10480cf049648fc2a4882a825313ec4e089cf025104cea3c877309f61574094c16d155204c2093c6f10df206c43614123a79a491c54541138c0257c2086c3dd06aa0774b6b93d30299016602c8b5a815702ac15e4109876e0ea45264107876e0ed450b410386e22fd207ec16d098103c60718a3e81d303a41db83b5144103a65ab83b91479032e0658a3a81c70ee407140e58af60d3a071c3b716b5036620d838c81970ee41db8b54818b0dfc87140c3a88a59fc1ee40b588ca08cc25080e3097a1dea058c5110ecd02be02b8007070a0e1c58a405b8022016a055c265057502a632b83c6812f0e1c1b98afc80d31c9c4f64057817602a402b812900d21c9c18c8007012d029e0948097a5ba0d5a025c04b139902562d094a480af01a418c8097014e015c03487270632221427d820701561d4202bc0690e4e015c18c835080af02a403487270632015c0d2872706321c2c06b898f0129015e05480690e4e015c05d80510266041c05840a780d21c9c18c835680af13f402b8069015204bc09383190e1651b4249405780d2322c05a81eb015e001c18380a9025e1c9c31280a70162147ca6a805722f23e646b98a10814f001c27f851b253a029a05dd0d700d102d6057800700d2322c05481270e4e0c64385819d0fe205342cd929d05ba002431695470b7e0082057c0af0acd02c6003870b261102be054812700d206740a68786815b1c9c06586c28157001c38586092c7902a691d8068814f18ac004889326a20b2c0044097800e331a043d63101070e14b47404b85ca3714172804a81030a6406840738d261a440684071a8fa1b3a037c82f10ca39ba034c01100d100de01b838715ed00de1b8803680db064c53b4069800e58c402dc387000e30f2026c65728a1012e1738baa808713f43e38b90807b0a3c2d8403786e62bda011c4111fc900760e981fe801f003c679871d1a19003e38f87211cd9002e1c38af4800f002c00e831b157a001c00785a127e2001c007870b003a0c6c28191370b42002c39188212ce205ec0218023009a305a011c723252e165c5b8400f803a0c6c4a88011001e041400580070e46016c01b80690ac65bdc0118115003a0c6c0258071073e05a439d88750f3a209401e80ad0315012e008800f020a002c003872300b600dc034856303d60b5cb7b801d06361c2c2ec868b1bca1bf4119804b09ee0d841228eed20ea33bc19e8bc71c3d01a665f800a806f007418d8821001600dc0938d3e80b74eb400e4043803a25b4110821f1042002c6f285db02250076005801d0e521ce4021404d825e1392021c00708560076005804d003a))) (q (ReplayFast.packedGroup 6 0xfaca7e8115080a3d344e04065831a019454b81eb0fca0e142d596ed0432063c0e785671dd901960fc806919da019458380b1aede02c2032c385110e07e4393825d0e8213f4a84806504d23082032cced00c909a68678567031107e6134887b16ea1ccc38195090521041e0fc8c23134a041c37341f98c025bb4bc8860118be07e455a429199da1d9a126c24d01b50a1e398887b107a214ca7e80d285071884a7740fd8e7e1bb407e404593a60a1c14180450a490a164128bc484ff0dfc49a427d86fe3b0a13bc72b0bb2283c138c3570df6273a11bc567046d09a66d58ec284c7577c06942618fd63022105d5bf041506361c2818c84bb0c8c11f835680a7107c02996028137196424d864d2686026c00a425b81ce0c3a0fec1fd045106a60d4864c849b098c37b8260848319648f182628133090404c41ab8022061a0cac65916c106260638672830f020c41c81950106096c38481ab27da13341bf81890ba20acc0c390e32762102c1774187832a020c12d870903564fb41bf81890566106c0e68273071e2fe40c3825c8357065412680c503564f3443d8881110620f440087fd106a0dfc0c481a50165093660183e1039206ac0ca837f03125e14417883110fa1cc438687151286093212dc37f06e62e720cac19501ae0654128825b018a300c12484cc84bb1cc443d883d10a617b406983671c35096e0ca870901061e5c20d81cd04d20f820cac1cd274e020c1f081df03b209dc0ca825c84174f344408769109a21ec41e870f0b9e4feca7b947b1ffa19a42fa85f304b64a0c3c240cf8cb2033c22f8271041509de60184cd04ee0924062427781060f8473381cd04d307641ef8899085a1bcc13442718cb2117c25e849684df12d4a61842c83c319640f042698b4a5ad2133c65b0fdd098e232907c84c31194119975102ee2e3c3b541958dee196423293d72df606548fd849a84bb08cc0198015120d093e0f1908f055e4dda126cb4d0a862fba0f7c7370f41044e27e80fc821330440d28c0c81eb1da4040408381ea020c5dd8057245903d600883730212044c0f780d7049e0f7c4a183e101ea1bd4baf839d049a14c2127c083018907be084811303de0f7c4a183e101ea1bd4374975f073a14c4993824d8b4a0d3a0f7c083180e297c67383b703dd0426126811304ba020c062810904c235d4921842b049d09862328423150607ca12ec083018a042412e8d75248611dc127425d826a020c06281090226108c2b1824f24861cdc76a87f514990936041824d07860312127c37f17f10936041824d195204240628591055e10ac5c5424d822623d406241b183623f22083cf692799020e08380430105076e3e2845d0851041e08381da8497097c8a64249a7ee4dea083c3730e06001c3878733279a490c43d810714665dec5a6424588ca2e3c32c947f0e7e1f1437580b5054a08ca11cc7030432475a040c4650cb2488ca4696a3099603b4354865f17b2136c32885a5010100e601c81d0846313f43689222844313f423283a52e26101401582630bcd08762b381310a41085ea7b8c8483e3197c001410982120872089c113000e07c4008822083e3044c0038009041e07c410b800700ae1fe4399920908160e0a110c22106da27ca110d5d11955085e1b4835f06e22b220f8c011022501de03b947283130dcc5fa411383e2002410796ec8013044c004405b8e660932004c00916de016c86b8009152e044c0c441f9881a02c20c4c009031230820d8c32f05bd069e30080a31749019605180651b1d063ea118c24831b0dfc61341898c02002405780a32b31059e0ce8073299d044e86b805a81cb153cacc40df831e168417840d98bb21f4202dc00900b6020a065c68b02cd016e0048043800e560a004c0cb0012016c86b86748013016c86b8009008604fc05dc0df29b900261c380cb001202ec46689db0c022cd205dc043019602ec00490d701b20394300872b0e0257c4a6789430cbe1a2c581876710ca07e457440d9819602ec00490d70cfa18040938aec8013004406580d90c02028c00481128207173c406883720224fea072c37f15c50366081837d06ce2bca05dc04301b202ec0c4837f299e197c3938943031a0b04072418d81a6249c2d892430e2230520c4c0cb03120df41b3822f1589062605d80cb137a040c1109242823b180410b96ec822748cc1be95e881b3032c02d90d70225016e065805b0399032e06580d90e460474a5280950411036606c80cb000e06240d887b88313032c08e94cf0cbe52942bd87271286010c06c800703121e9c1bf8c49031a069a0c4c0cb294a15ec39389430086036400382ff05820f7442a81c92f121e9a08ec18901b3032c08e81b101b108765f783ad146506c600388af13b5036606c811c83570dfcac341878816002208ec37f0196001c02193a701ca1c8c08e80430196001c0c3870124861d9c38a882f035628ec5fa96812495061e0038c47030e06ae2c48008830f1c8c08ec98112d5039638081ab023a1c2407294a5299e1b042bd865f030e46740c6c7010e6e1b4c60c818d0e61069e3809243292a1c4464041878e02291c521818d248d039638089bd0e62490c43d88830e6e20d40c38a3b034e03949254187830e492c0e7857b2f0a0d3c60c4187948e28d40728976823b06c4118821d188a04747738186843b) (q (ReplayFast.packedGroup 6 0x72c0b0812724c103c63f48db08173370c078814102b2002416c800712ca1c0c44491d1036202e20a0c0f10ace18840fa872b04ba091c0a082710a3e01641ab803107e23d9a0d8c3771b420dd46d4418996ca0ddc5d540f1848e1cac48680f0827f1df46d040f1800e566400480f1021304243f583770e6e30dc62e41099b4234bc39b8c3681e3001c00489c30ace1cac12e82470e0609c41d7851f0a420164078813080b30c94080805881e306242fd867309d600cc1f88f0924b6519a03bc21900ed03a641d883d23a2219407440a38e0603c46208c911906103405140f181e210341f68e171bea38243bb84f9027d03c638180f10e6604245f6414d985e32440a68c82834f20f440f85ed066e14520d2c1a516ca0eac60d41a5876a0ea45ca41979882350c5df8a910432048419d412589aa0492071c4eb0832157c071416b94061e42084c219021103ee206870301f605ac7f2418f8c423c6a0b5c73319210566395824705050536103884d106e227c43380e8819f523406781e5244504fe2e781b0826f13e41988c62824b1c0c091c7330cd2519a074c66901d1044e94494f682231c642bf87332b8e4b62084c4210db61b744a285ea81ff173c38185e71fca210c36e8fe681f703c4a7b86dd050a210a078c70305e60cdc21040e987a62782071c1e70066467a064c65b09c2034435c877a81831a64275862309ba46e4019c16b1d0232b47094015a7ae08cc01996fb14a2070c00a403babf200ec14b402f80f200bc3818873108201e49fd80c11792102c5df40798e0601e47f28be4818308642f28c4f2942310205ccc9118e230bc63283cf183502be395870909fa494432e85d90dfa0c84b899203044d025622c8ea2811b19649eb8465035101e6381940d1fca320a01dc2d9007500be704840b1c6100260048027002e01e411290d7005e002203cc009000e00be04494dd11b6009400b8079026e552c300802f012a09fa03cd46d001101961718a44808f1ccc093402f81120304046802f122607e4479402fa9ba1c4c3988879104e15dc088857b01f5002601780110011004e41c872d0b1a4f4c281856b0b8a5cd488a937125be090c4864009805e004c004883910b60e1c057400980ca0024009802f00f2140c1bf80470c02076c074404790b6011a03cc02f0026216c032800906fe011c30093a7027e03a4122815680cb00bc41c80128013004c0178387001220e469a860110b657c2004c37f00261c24017807901620194004813f0c02319c0fe8c1c81631ea413982f702250026384832102e60c2c1ef92ef04da002203cd347299e24840ce87c5045601840684013805e004401789db002600bc03c837f01620e1c0578047279a180443c813f274e47446e1832d041633c2023c80318be038c023407986fe542403c93cd10f6004c05c8b5729362d4a05cd3cd10f618041d580b9181d01e6a84837f002634a460e873700f102c6078860118e502be69a80ae802700bc4ed801280b3091c91f403ba81a034a009c013044600ec00480c9027e02ba01dc0132be254240a686008027016400980c9027e1804009802f00b2032409f88c3007607e43968c7314962e9460e886101610326128817281631c0c39b8c1f0cee0814647403b84fa21ec27e87030162292c5c4825101a5004e02c84fd0e1200bca8480c90e5a063c137886102de00ec06b801306fe034c1248b628027035c9e6887b08e213f405880d3049221449d084fd01622b1c60c8925002630fa01dc8c3005e5424694870909fa0164064818f0e5a05bc430826f219e11c41bf89331262307463980d3174a0a3c009886510f6048c12382030502323c93991e709aa242c89686af0076401a009c28f0ba220f43ec88510bd2529c20386372722086c108840508a612bc9f493bb114e4b8c22a8125256205a40cb880505da0e6407f8012819300bc02c80c9279a21e48e8810906fe2d645ad87910cbe4e9c5b195bf049212545af4109a79a21ec41e870f09fa433c38485672af20624202823f0d7617b4143820f27da185a064c27d10f6230c41e84fd016213f486787090ace55e40c484050d76085a02cc0590012083c4308ed70e1a08a4015813101924eea02cd509034e4f3443d8881110620f440087fd106a180402c810906fe2d545a781a51d5504269e68883106a22043fe887b100220f41da83ab021205620d3d5091a52230c0fc81a718a107f63899482828f272c24541278432041a08eced703f9041e38189708173526c0ac40af824e047203ccc5f186e2e92017c02f000e0e1c03c8a050c0202ba03cc02f015e0c64003870b2dd20cfc91d8a8f022a02e4100838529564f3443d83871616581458640658e5a1dcca3c8131064a051c1ad8247026500be0178065152e180442d8b74805f00bc117838500ca4d1c083402f80ca08bc9a38b750e1e18742029479024a1dcc1c285ab050e203c0178078845f0e142d581f9184a55bc43d85432a120982058c83d07d640aca7e40a38e663f92032c06501462a5c30096ed16ea083c00485a12db6108c22984cd22ca197c80c40a380ca028c58389c5184202c4676959d049907e61da822e81470e142d580650e0607e4aa480a30c025bb46108b750432063ca8496db18121334229828f131907e6a848cec831f13ec86796fb04b605d4407418d907a) (ReplayFast.packedGroup 6 0x1cac12e82470ace031c13883af0062016429040c1a99e24840c040a18e12001c27e814516ee4dc445c80a10e4e03243f340a1800e05145bb937111720302040c009004600744ed8081014102b65f68ea31d4a1d6c74e40a180461b5c00e402384a2008c05680a102f25372050c0cd0142071c11b843d13e103262d394a4815b007401180a1000e0024056827b085a0f740f480ef0192500406e811d0515032600380df001226d401740ad81424e9c03440a387be0f8490a842c814313f4384872b048e370c2ec86bb038e1d8c13b97131356027629e88b8804700740048022807b04ac5d68524804713f438493ed13b600f423290cf2c4e0274011403d82e21c249f6809d007a01a204ec03d0119024e13783de811b091c39588b9041230b4b3e85728073001c01c94790ee60164098401f8162001c0dd8157003e276c046809305fe196c07081fb0192090c086802b003208a40d64093801202c40dd8157000e007c4ed84dd0c46276c34c84fd08ba1f1404981fb161e0ada049c4fd08ba10b40ee910703a605947cd408d83760282030c6c3015a0182040c0d7010209bc39680d72a1205fc27e870907a2001c12b816f10c2023434c84dd0c4645ec145912722d20b0c93980932061023613784fd219e091c14091ff07b9020627e87090ace042435d869909ba188c8dd40538cb202fc22f84df0ef500a6311906c8047196401480230029006ea84830f0036107c9d380ce80370c3c32c8465003602740f6948d09361bdc133805323f64f5a03ac4fd2df60234b3e969480d3188c2b384eb006646da026c4b5007b09ec21683de807320e409940298cb20784011d6fb02ea00a200ec01d007a4d1c01e8009000e008c09f801d16ea00e4816804d028219b49b484532b321034895404d8012001c01c801d004604fc01e804d048e18843c08bb927a64da42c6846f271225543664039803a00240038023027e00f40268159007101360038b750e6601340048007205a1c0c447880d29525662026c009000e270c39995990e0610349b4891b08a649d4610403d8012001c011813f003a063c03a803d0e4e067445a979711fa0344274804d00d240b201ec009000e008c09f803d014501d60048007138600f40a08075205a1984156818880eb0024003818f007a0504011801d00ea059c05f8080817321240e04081ab32159431184412ba501d60048007007a270c0118b75028204fc0c784f92b321034103814d034e2122034c4f91b2e566201ec009000e370c0eb87370012001c011813f186e5662011c01d004606ec38493ed003a008c30e8405000e4d1c5ba855d0012270c01e81410b9e1c5c33494f7107647444238e5711c607042bd813c807b002400389c3004600749a38b750e661dcc27d855d0e121c0c12380d90bb2566406384372232308432f8184804700f4034803d0012001c0c7801d1b8605040118081205a001c5ba866d0e32001c03a857b0e8a227441b8bd32b31020604084e3046102060038b750e6600ba011c03d000e370c004818f0102002400389c30046050201ec009003a028442d8007028202e4003902d16ea19b40eb803d031102e6003818f000e1c249f68b7502821c0c4e180b902463084268959881030024003902d16ea1a64004800713860504336818f003a13f40408c2108ba566431184411539020633685cf0101008e0038b750cd2173c05c8023184102e627e8b7527ae56642bd842709510286123872b09fa585c1aa967d24fa15ca040c0070047299cacc401d8012001c0508141003a02e4078813f0072008c072902c80471cb40048007027e05042e781f71386008c36e950908461fb40d78c20804704fc381876714b2008c432840501023082078c009000e063c09f80690e3a173c004800701e21c0c5ba8733026e044461740e59946566205cc009000e007405c4039800e0504003813f01f6566200ec0a1000e03cc0d8801d0e4e0acc0fb818b00d100760d880f30012001c05081410e062dd438b801d0ade03946108039205a19b46258456807313ec2ef803881cb002400380a102822dd439980e4803b001c5ba80090142050439981b12b3200742a7801b0056097461086f3049a08720d8c0f30012001c05081412b32001c0eb87370361075e3f58d2e8363153c06b8c20803b063c0a080f12b320074610840b0a6621ba00ec18f02825664213856701e2042406381eb0fca10fc00e90fa831f31941bb8da881e702840c780f2828305046de418f8012001c4e180f10e06566431184d5031e2dd40d894670cbe447480c41b1938603c4acc84d50e6a3c2c816842309d5063e26a873302464df46de414186ee320a079c009000e270c05080f10e065664311856709aa3c348db97a109d603cc393825d021207ac3f29105101207fa084c0c70ce6105c095852681e75a1c27e93d70a8902866e180a1000e002405cc1092b3102866e180b90282028400480070c42056427d81b08143091c3108bb92e9e52c434088b511fa028436580f3031d06c681685d10e6a03c43818b75036209846178b65077e075c9be964f07b6132c86686ce8363174439a83771a5e2eac18a89908283370c00395990012270c078800704ae002438184d502820984617873726f9050626a870306ee25fc4c18d2f0e6e07bca3393e31fbe20bcb7e82c903aa)))) (q (q (ReplayFast.packedGroup 6 0x1ea409a87ed209a0ce48254041800a221c32b80410f520bec18180fc8083002462e800515d62d9410a8223026a1fb482a86290e5602a40268425081a01aca4d87fb089d00ee0048005004e2bac5b28215005e0034443805f183600ec020805901a5017e38493ed02e501060048027149200bc5b28005110e006c575800d0076034cb2785d12eb620ec422884f0f7e18ec0558453011e0244627865b09c628ac3bd403b8e124fb4006402f804e002400288870076317402089db192200bc3998c37188101060138009007600145758b65042a15a4020403b801200140138aeb16ca0854006870900760acc0d293ed04c500ee0028887017600245249551000a2bac5b2821504c6002460d873714925544384800515d62d9410a8c71110e0b04648935305be20bc2e793d91906054c3958c5509f6030c6f59726804f00ec006837b004d016603287a8804f002400288870446009c41c8b39023e2b4c10c801b044604d47648126804f00140048ad304321c2402c8a13004e017a02ccad30c8600a402c403b80c60014443800906f600ea03bc28f076a4fdc11c4063801a0014443800906f61c24569821900c6284c15993ed160a2d1c2e8828f0a2651cc295808f107604540d0929307a9018e08d804716961c9c160894300b32d1c03b8b04808f0ed4023404195d6010452481350fda073c82390531bd64854a188f2f0ef209ac1e4905c805f54240d2400d805e00240028aeb16ca0854006402f86f600140048ad304320036111800d000a18b4892400d800a221c4ed8009005e01640318b6505ce0854002822319220094641862d009a447c006806b1676112cb928f5880c70dec017403b9672276c5a58733164a00ec61b402f800a00bc3168005110e00241118aeb15a6086402f801b00f1017e3d481e300be018c870407984462bac56982191dea284c08d812680c705947ac402f805e15a201fc219076a0f5a017c009005e00fc026405986f63232026c37b188100fe00480050c5a00bc01f804186f631c201fc22306f632345b2806b09aa08547ac9709224500be0028009005d00ee1db83a914265424582402f96922cfc59284d515d6159c316822315a608648919709031a3d64417908a804f06cc3d440258e2e19a408188670d560994125401f81d24fea00ec31921ae029c91d401782da1ad2002c009000e00140448017004a24bc37f94dd12de0074a3788c10262046c00b808b004e0224b968229209a40fc1c8904e803b001c0048005011253744b789dd003a27ec2e8892f2e5a240c2958077022a552c460401d800e1bfc49780b7002e009cb9689030452007450082ff2f0e173429591fd02c63c6200ec3a90e6e22a403e870307ae50340f7810705be0104417811902c2174c2ea97851fbe104a00dd55110723f5c5244005800a001c0049551034a006ca848a48803700241da9509145d001600293a70039001600e801b107200744ed800700121c0c00295af005222244278093003e057c08d8ac114da2aec1f18a2e803f0024003801d13b60014014801f2b5e1c0c447922f0102025401d401f803a006c002801e805323bc3968156800b002400e801b13b60f4400382570e060d1c02681150fda01644da8005111e1cac123880d06ae1bec29284050052018c19b803f0ba617544968929071229243ea81170eb9001600387ed022a26d4002840500f100164da80070a4a00bc37986f70df619640028356809b002400e89db009a028c6e189b50012001c381888f245e028404040a3800e013409a80090c463b6476d92ef005d0136004801d0036276c38187090072013439582471b8617644da8763111e203411080ae809b007400d89db001200e4003804d00b35004a6e829907c21f140c9404d936a01d401740298e56091c2ec83570df61c243b1803904ba370c00385ed080a14940b686a711d60a0417e967f1bb6187c152802383ba0f8200dc01d274e007401489db0036008c00380090e060c4c6bc8889109e013402c811f0127034c6468c9118360f8c5b2405984ea398472e95f71cb101364ed83131af21c0c447922f10ea2094003808127f200cc28b840d012637d2014c023000e002402687ed026a0164014408198ba356c25b8bd080b3001c3f681350ad23b4c993404d8036008c004804d1b86001c2b482d90fda04d40508ed304ea04ec82d404d8012016200dc01d274e006a014c5690101006e00d801d009a00a2019c56903ce106401984eb233d00a600d80230012001c3f681350146370c01440a3800e1fb428181350e5a028cb7d93d726e2070c0878358814715a401984eb20d10286381888f05e648bc04ac40d032d016600387ed026a00a62b48028803700749d380090046038c00e80230036008c2b18007026a00243f68ed327da0162040c1e70c6501660118563000e04d400487ed1da64bbc0714023803a002401180592802370c9d3828d13b613742d88e7f1d463a7c74c81251c1d016600e93a700b101860b688f080b3008c00e800901020164030872d0182016438484dd0c461a6455182d90e061d9c44d8007025213ec396853d2e2602b40b794a308a615b48b4857b22ca436c3a583911aed01863848009012a1c9c030409585b21c0c26e8875106a13f40f9953108a6459473f809524962aea02cc0a100b222e40a480a280b3) (q (ReplayFast.packedGroup 6 0x19644af80571022301468683b71256197c3a680652686341c52c80850e6e132c652849b02f6013c4ad406580c610140328ca50e6e2964683406580c610149eb96fb05362df4bae96f31a0e01647548a5880c75bec9eb81c30af605a4232865912be565c911948d099603b406887f71a1a488468d80570d263014328828d053225f4652406189fa140c6728cf30afe1e440b588a1080a20d44cd92228083018423287750082345a030c17f11ea343402f80630dee01849eb40638cb202d2030c17f1a1a017c47a84650cb21fbc0d4405f923633cc232865909c61e0c24d877b16fa013c15f80eb0b8e271c2bd8ccd0cbe109c1c5883b1a0e01649fd404196fa0ee402f804105ce2bec0038c051a0e016408d810680830ee432c805f0bb225ec602870710e61da46838041051a193c32f86aa80bf1ccc0658d1a80bb0f44021c0432c61016e6898b7d062632941d58cea80b3086410a8c05000e2bea028c219266101061da82388077012c65c80511a2e00ec689865927ae25ec3798c05275e010468d40518cb625ecac1403b8076346c02b804b2b0500ee0258cb9194a0e9c01c803b113621441f18b7c8097007467281e3211e241c9c484cb1a26093c68b8ccd1a36341c20684a2808332941d4803907a2010444d803b20a2344c48d8ab280830c543ec88510f5658d40b4828d0aea0fa42298d13091a341a01dccb900763294b1590510e962acc2bd94bc80772ffc55987450af655d201cc65f0cc619a4689882d1a19007600e81e300da560a00ec0390076067c00e84990ada171a00ec039034604b401d851d003900ee01d870926b500ee01c92510cb2341c68980db16fa174465280410b8200ec45f81a28083149c63481150c4e301201dc7090b8200ec08a812d180a086429585d125de344a01dc61d0a4a573c3c6403996fa023c92886591a0e344c06d8ca5051e144c0368c04803b48d4ac1401ba8f2124429285272b9e17043c64017800a5302009c441087e02fc11d400d802e10fa004c4bd0d4100160048005002600344bc401386ee0e0448c800711a100360088005001224641bf89ea801300240068007000a237c5a083811b7100360088009801a00145b789db001a00145b7800910720034002820c801b0034002801c801b00143d18009001a432c00d93a7107200149a38e970e6600e4725973310ca226c01d8dc3013a004a01dc005268e3a5c7498e0113ca27a429485af1d1219a44f08e5702461aac16381b9094e135c2c3400da74e003200fd2d105150036004801b000a31ec0048839000a003409a94b90aca39a47258ed506e9003600489db000a006c8658c7b17c20034399873b0f3a02c455b801f023638ac04892a90321007e01d800518f6432c00d8061003d00ee384873f0cb2055a00fc005001a007c025808d1d11007e38483a500ea105c0cc401d80762d02004c0050012274400480051c010026020801d0082002400f404d88ca5c4a004d3a700820024002899e8083001401d800518f600140208b408097017474785d70cda1b3a020c00521be002400293a71d250026020800904ae0072020c0051cee002400284d504ae1a943168223219631ec5f0821305ce0ed477a93e280770dec63d4009801200ec00287a6807700240028e76803b001433a40098012221c4ed8005001200740cd860116850076004800516810026004801d003f00145b7401d8012135400e87271c8a00148658db917c20ba400f8dc31ad61cdc9f1401f8d4a188c9f18f0b1dfa03e403d8756803b00240028e4509aa432c6dc8be11d2e0ba439993e28013276c26a8005001231ec63e95ab18ea370c5ae86008013002486583d1000a00746e18b5d00b61354006860110ea21cc39d89e51ad620d43b487d30fbe16cc2dc857b0b0a160c0b081d506764fc40b4897d29da44f4a02401d800a003426a801d076a18040918e8880130014004401d97c62f6cad58be08013432c26a801f0012370c5ae805b0075002600f84d50d4a188c00e80090abe0ed4786803ba47a508c2bf8e96803f2f547358e69076a180200ec4d500120ed400e8e890c023a2a00ec7090d4a188c26a842702463a5ca11805b1e0a0c8411a400997c600245ed400d86fe3a5a004c57f0b664fd472b400580121cac0068005003a003418c8005198e00240068319000a48ec86b8dcd025e4b72004c00d00ae1c2c002800900760104b7490d72476083c08a807d003e4c9c032804b00b201e4a1d83811b41012e5898b4716722ccc1d88916808300ec026807d0081007e03184dd003e0164b03805f1b8d0106004800d00ae56bc3858005020a010486b820f00a22a3c94e92dd2a6a4c9c03580590c5250bcb3c933b08de2c82020c62500960c1c020407d809a00ec00680570e16001400490d7041e4fb4031807d003f2c4c5a5801f168901f638593ed060e189402892dd038a50ba03cc3811b3101960328ad280d713c45a2406587022eaa031cdc507022d22020c6990081017e0128dbc80b30e046e0404da4760032020c4dd22f500ee008800d800a002400688d706f624ba017c703111100a6aa88fd6804f1ccc083400d805e0024002802715d6221c006870316ca006c10a803b008200a4a0082c1051a0f7c64882e30e66475a020c009000a2bac5b282150446221c60d804101a6593c52282e304be) (ReplayFast.packedGroup 6 0x1468380130002301400a8d17003a2df438183b500060584023401d800a344c33185d10e06016c00e4003800a1ccc4df800319b90076002806d180a046c02388bc802b0014602800d1a0e1c0c00780130e66000410f88bd1a260ed401f873b19ca1e749e580770392329406b82b3003a046c0364013802a003c00993a70019004e0028015001e007c6838c050036432c0008d17008200e402f8023002601a44378725107a01ba01cc0050b3a1c8c652873707521532011c00516fa1d6c0018d12803f00140d587b8803700140628d1a802b001c0028057012e346a009c00517ea0dfc66e400180e6001400989f5000201cc0098041001e00343e2806b000a007c44a91fd28f201243f6805d003600e4767840d0029006e00080730026003c00687c5112a51e40359273003601b4002802d012222f200fc00100e6004c007800d0f8a01ac00f800100e6003c00683df2986008c21640418096310201cc00525de010401c836501a6336c63d40399a26336c683401f800a22f403680a5005a024400f402d800a0cd4627401f800a006ca3c855d0b3249b4791815d1f95006e3f68a1c801b00140e69675000a073401c4001801e0044009802d06ca2d94016801306ca31940a1806b000a00043f6813500ca159481d4001805a004c1b28c6502860dbc575800d00d601b400f801b008a00040028bdd00ea425c03382ab212609449d140458eca0a2404c828a803701ac007802d06ca004c632814306de2bac00282fd008a30a43b2809f0036006420b8c41029e16d2022c02d06ca004c6328143000a00040228d3d2175011601683650026003c1b78aeb05fa31940a1806b00da0014620807500f240f40b18f4104f222dc27e804480f301ac07b889500fe16d203ad67101aa5bdcb97904303064122000c02d00260d946328143000a3f3499196f71e4a058c000401f805a004c1b28c65028601ac0368005189e024400f88cf00e9007e0168365002601ac036836f15d631940a1806b003e313c048800500eb31046278c7b08163f34810970d029d007e9bc801e805b004c006806b00da003c0028c050236341c002895f071a001460288bd000a346c39983b7024d004e039837306fe01ac002808317f900360358005005a01d4003800d0106167a006c075000e00b4035806d000a301408d800d026a0014679805f199a1594213801320c50036035806d00ea001c002802d180a046c679805f199a0034213906500be00b40028cf3199a109c0358075000e0034b7b80790a3a01ec03f88ba80f701d400787c5112901e6858815d02b63e3493b90fa80eb00b40028073039a59cc57d40738022003a016c00f06ca0dcc1b7802d00222baa016c37306ca001c620836506e6001c632814300be01ac0028427005a003403a807302c642cc9918f8e80eb01ac002800700be3194213802d001a5bdc859407380be001c632842720c900b62b287ed026a00b4831406d80da0d941b9836f1492001c509406d800a29741bf83871466001c5044013800a18d40099739088203340a8866e80d720e400740159a0e0d9463d400f802a003a033d07f056a425a01bc007006d0196b3897112b9e15ca02ac10100a9018e120831280c308f412a405f80be001417a405f8022320c00283651a1900de002803680bb3174002836519c90056003801480130024170804e80ab1474ae4402d802618d421f9739005a053c02a4051a6de4d1cba782e103d21c949b781df03b20e3c03986c2809f3004476404d9a2e061c68240298052554452440418082012e1bf80051bed01060208011000a02cc6204041800a019a01dc6690e36474442389e10692070201ccafb06ca2baa00eca5d16fa1cf466e4015800a021a007c0052b05000e4af84650006345c3ba8d0d001e29743b88d1b0e662df41dc80151a0e173c02c801d0602339420284fd03a1005600a8ce51a0e00760078a5d16fa0ee40018d170ee2346c39984650eea34342e780592c2a0c0200ac00f14ba2df41dc80031a2e1dc468d873308ca1dd468683a5080a341c2e780590601003e0018d170ee219644bd8c0516fa003c67e8241194a0ea418a84650006345c3ba8d0d1a0e173c68d87170e6e01642a18fc9060220bc27b84051209003e23280031a2e1dd4686865912361e0c02f8cf3001e25ec5be8405003a09046028ce5194a13e468380510b9e1d7c41d40038d4a341c0018a5d002a090401c8591007500e6352800314ba0054232865912be017465c873f00961bac2c9858f028e026a00ac0151a3600e467e8d0704a23394af68ccc802b1a940018a5d0482329439b8015080a341c38184650cb2015c4088c051a1a0ea47f240158d4a000c52e80150482033a00acd0708ca1a940018a5d16fa016491184cb123600746798ce5199a10342f68843107a1ffc43291bf0d5207c468640039a2e119432c8d070006346c02b88110846013c6028d0d19e613dc27e83b719ca048407f93f91dba101441180f51949000e683804119fa11940bf87330e8200e4030806b2df64f5c031857b080a0194a7b828d1a1a176400180150e52013414d839b02f611f45be878b0e1601646728139180a5bcc763404dadf605a44af8ca50f1201344be801904b23012035c703101a15e45be4065a686341c2ec8d0d0226395a027cd1700c610149eb96fb08ca))) (q (ReplayFast.packedGroup 5 0x197c4164021800e306c0028009192230140d2871b078a1ccc38190be80330f1433495b513c200ec44d88630fb21aac1538392802700140038c050012324460d8317117a1c0c88680d28013003c0098009002b4e9c3114009800e31ec00480d30ba2432c007859d0e460694b3380708013001c865800f125e006402f821f001216741788c8d034a15ec1c68c71292a005200cc007001e006400ed3a71919006600985ef0d4a188a009c00100174e9c00740098e661cdc648859d18350006003800306e60d9463d800900be00040028013005a0064010801d0392002c001836506e63234000800509f6010426a802325e606f4292814b080a042c25c80d3116216e2011c4fb004a008c8ff9277036900963948ffb23f610e42ad4023a17205747cb4021800e000c1b9801906ca3234007800b004613ec02084d5004a008401a80210a4a4b6c0aa402580060d941b98007191a002c00280190082135405e8001000a46dcba097a124d9008e00080050ace008a00cc00700060dcc009802d06ca31ec646800b10360062011ce072dee5d0200cc00306e6001c1b2805d001600640e485b9105e526c62040198002000c1b9800706ca3234004805f0032000c1b9800b00da1fb409a8fda80330dcc0038365125e003c00283e505c61abc45e89ef10ca150c1268c1a8027001c00183730026002c1b28c8d09a611c463d80010032000c1b28373000e323400584d302b605842388001008213ac20591b7217241ac02a91a0803313ac88140138016000c1b28373191a134c0e4978510661da435782e307be003a004c00306ca0dcc00380091922003c00983e0802b06540164013800e000c1b28373001e17bc0098c1b18f6432c38f8015037e06f40ec8755009e01b432f822d2d7202e200ac5ef000e000c1b9800f000a0d944978001002a006400ecc6501aa050c2b390ba803300143928051113201840778252802b001c0018005009e05440a587250056006444c8ecc8027000c00283e112865d7c37a872502a20e748e2804e801317bc001836506e6001c64686690012278444e889f106e1da463d86690e3e56d40e0820f08621aaa004c00306e6001c1b28c4100060d941b983c518360d241a58741191a002c000800509aa0024b3883a1238a452405e8568801342f400490b88017000c000836506e60dbc6388007167d000e0008005000633f4002837f0016001c5fd4003800a003c00181ab006e007a001c00516fa001400a8c051a0e000c02f85cf00261ccc02c83b505bd00560028d070006017c2e780130e6600040038afb004a345c5be805905be0ee41d5806d0afa3292001c00f0022) (q (ReplayFast.packedGroup 4 0x46c00780051a0e257c0038027071a346a009c3b50025007e025800a802b00242f7800f002a000a005c00b0001007612b80088027002c009400d801a00dc005400d800a003200cc0050085005e00b80008027001445e4007800e2df2006c1ab001d002e00f800e800f01646834001801e00040034009801e001e008800c8003001c63d8005000e22f40048c910e661c0c0098019005a002c646801d18e2134c02080330816495c03680010ace26ea000c00500260064005801d0066001c64680410002188c0048c91005a31c4269840b0946034c3818733117a495c036892f02ee12e4193832909f600f40738030803b001c0058c8d003200b400288bd001232443998c41001e1c0c20584d124ae20e40364019801e4e9c003801918e2004c00288bd0e0600246488733180a3234031806d0052073cbbd873b105e226c3ce93d918ca140c00e80d30cc645945b695b0803b094423292e30fda2a7a00cc00f000a001c45e8009192224bc9d38c8d1072003c3e2800707be0f8417b81dd01a2014ca0980d28027003c003801d000a001c60280091922306c1e281a5117a1c0c38d8733002600b400c8c71005e29fc0db83630af612fc63240198e06001c007883900da0104048817c802700140038c050012324445e8c1b034a006402f80130042) (ReplayFast.packedGroup 2 0x1a000400880188003000c1b283730001000e00a800b06fe003c02f8003002620e4003400380160dfc00280090006005402f8d07001e1884026895d12b2007c383801d002e135401c801b00261ccc1bb8707111648f4a3393e303aa072c0b085830592011c930400780da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39439 : (runProg 6 (evenMask 217) (s39439,get4 s39439 0) p39439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h52 h54 h64 h76 h86 h94 h95 h100 h109 h110 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z6974,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4724 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5323,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R (R (R Z5696 u100 100) u114 114) u124 124),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,Z7215,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1017 u92 92),(R Z4989 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5409,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2856,(R Z5850 u124 124),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4247 u86 86) u124 124),(R Z7477 u52 52),(R u65 Z415 65)⟩,⟨Z1227,(R Z5103 u100 100),Z1227,Z1227⟩,⟨(R u121 Z2119 121),(R Z5494 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6623 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z653,(R Z4462 u124 124),(R Z7771 u95 95),Z653⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5222 u86 86),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2408,(R Z5588 u100 100),Z2408,Z2408⟩,⟨Z3384,(R (R Z6854 u52 52) u95 95),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7014 u52 52),(R u65 Z25 65)⟩,⟨Z904,(R Z4927 u86 86),Z904,Z904⟩,⟨(R Z1763 u114 114),Z5341,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2699,Z5724,Z2699,Z2699⟩⟩,⟨⟨Z295,Z3885,(R (R Z7263 u52 52) u95 95),Z295⟩,⟨(R Z1073 u86 86),(R Z5019 u124 124),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z1977,Z5426,Z1977,Z1977⟩,⟨Z2876,Z5870,Z2876,Z2876⟩⟩,⟨⟨Z459,Z4299,Z7541,Z459⟩,⟨(R u121 Z1274 121),(R Z5134 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u110 110),Z5511,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3034 57),Z6726,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4500 u100 100),(R Z7810 u52 52),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5240 u86 86),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u109 Z2439 109),(R Z5615 u124 124),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3498,Z6886,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R Z7059 u95 95),(R u1 Z44 1)⟩,⟨Z947,(R Z4946 u114 114),Z947,Z947⟩,⟨(R Z1816 u100 100),(R (R Z5361 u100 100) u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2749,Z5770,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z324 71),(R Z4116 u124 124),(R Z7305 u52 52),(R u71 Z324 71)⟩,⟨Z1129,(R Z5056 u124 124),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R Z5445 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2920,Z6043,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z500 12),Z4326,Z7607,(R u12 Z500 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5181 u114 114) u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2224,(R Z5529 u100 100),Z2224,Z2224⟩,⟨Z3211,(R Z6762 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z742 71),Z4571,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,(R (R Z5257 u86 86) u100 100),Z1560,Z1560⟩,⟨Z2498,(R Z5648 u124 124),Z2498,Z2498⟩,⟨Z3545,Z6905,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R Z7148 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4966,Z976,Z976⟩,⟨(R u109 Z1902 109),Z5383,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2826,(R Z5788 u124 124),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z342 7),(R Z4196 u86 86),(R Z7409 u52 52),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5078,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2059,(R Z5467 u114 114),Z2059,Z2059⟩,⟨(R u57 Z2945 57),(R Z6217 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4368,Z7666,(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1395 28),(R Z5204 u86 86),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5566 u114 114),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3322,Z6812,Z3322,Z3322⟩⟩,⟨⟨Z799,(R Z4679 u114 114),Z799,Z799⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R Z5301 u86 86) u114 114) u124 124),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2551 121),(R Z5667 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3606,(R Z6942 u44 44),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R Z6978 u44 44),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4906,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5327,Z1723,Z1723⟩,⟨Z2652,(R (R Z5700 u100 100) u124 124),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,(R Z7225 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1021 u92 92),(R Z4995 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1956,(R Z5413 u124 124),Z1956,Z1956⟩,⟨Z2860,(R (R Z5855 u114 114) u124 124),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z424 65),Z4260,Z7493,(R u65 Z424 65)⟩,⟨(R Z1231 u86 86),Z5116,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5498 u114 114),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6675 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4468,(R Z7777 u95 95),(R Z674 u46 46)⟩,⟨(R u28 Z1416 28),(R Z5226 u86 86),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2425 u45 45),(R Z5593 u100 100),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3390,(R Z6859 u44 44),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z7024,(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z4932 u86 86),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1787,(R Z5346 u114 114),Z1787,Z1787⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z5740 u114 114),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3966 u124 124),Z7267,(R u7 Z302 7)⟩,⟨Z1078,Z5037,Z1078,Z1078⟩,⟨(R u7 Z1987 7),(R Z5431 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5899,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z483,(R Z4305 u124 124),(R Z7569 u95 95),Z483⟩,⟨(R u121 Z1280 121),Z5138,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5516,Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z6733,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4506 u100 100) u124 124),(R Z7823 u44 44),(R u7 Z710 7)⟩,⟨(R u62 Z1507 62),(R Z5244 u86 86),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2444,(R Z5623 u124 124),Z2444,Z2444⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R Z7080 u52 52),(R u65 Z65 65)⟩,⟨Z956,(R Z4950 u124 124),Z956,Z956⟩,⟨Z1825,(R Z5367 u114 114),Z1825,Z1825⟩,⟨Z2761,(R Z5776 u114 114),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),(R Z4143 u100 100),Z7332,(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5060 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5450 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2928 u128 128),Z6115,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z538,Z4342,(R (R Z7628 u44 44) u52 52),Z538⟩,⟨(R u28 Z1346 28),(R Z5190 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2230,(R Z5536 u114 114),Z2230,Z2230⟩,⟨(R Z3234 u64 64),Z6785,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,(R Z4584 u124 124),Z758,Z758⟩,⟨Z1575,(R (R Z5266 u86 86) u124 124),Z1575,Z1575⟩,⟨(R Z2505 u128 128),(R Z5653 u100 100),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3550,Z6912,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R Z7163 u44 44),Z141⟩,⟨(R u28 Z984 28),(R Z4973 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1909,(R Z5397 u114 114),Z1909,Z1909⟩,⟨Z2830,(R (R Z5805 u114 114) u124 124),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4206 u86 86) u100 100),(R Z7432 u52 52),(R u71 Z362 71)⟩,⟨Z1197,Z5085,Z1197,Z1197⟩,⟨Z2076,Z5474,Z2076,Z2076⟩,⟨(R u121 Z2949 121),Z6275,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z599,Z4383,(R Z7687 u52 52),Z599⟩,⟨(R u28 Z1399 28),(R Z5208 u86 86),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5574 u114 114),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3335,Z6823,Z3335,Z3335⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4687 u114 114) u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5309 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z5671 u100 100),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3613,Z6948,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,Z6986,(R u1 Z17 1)⟩,⟨Z871,Z4914,Z871,Z871⟩,⟨Z1729,Z5333,Z1729,Z1729⟩,⟨Z2658,(R Z5704 u100 100),Z2658,Z2658⟩⟩,⟨⟨Z267,Z3877,(R Z7234 u44 44),Z267⟩,⟨Z1044,(R (R Z5000 u100 100) u124 124),Z1044,Z1044⟩,⟨Z1963,(R Z5417 u124 124),Z1963,Z1963⟩,⟨Z2865,(R Z5859 u114 114),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z431 65),Z4271,Z7507,(R u65 Z431 65)⟩,⟨Z1235,(R Z5121 u114 114),Z1235,Z1235⟩,⟨(R (R Z2157 u44 44) u46 46),Z5503,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z3020 57),(R Z6703 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4487 u100 100),(R (R Z7787 u44 44) u95 95),(R Z678 u46 46)⟩,⟨Z1461,(R Z5231 u86 86),Z1461,Z1461⟩,⟨(R u109 Z2430 109),Z5598,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3443,Z6869,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R Z7036 u52 52),(R u65 Z34 65)⟩,⟨Z935,(R Z4936 u86 86),Z935,Z935⟩,⟨Z1791,Z5351,Z1791,Z1791⟩,⟨Z2735,(R Z5745 u124 124),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),Z4060,(R Z7274 u44 44),(R u7 Z310 7)⟩,⟨Z1084,Z5041,Z1084,Z1084⟩,⟨(R u7 Z1995 7),(R Z5437 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2905,Z5963,Z2905,Z2905⟩⟩,⟨⟨(R Z487 u76 76),Z4309,(R Z7586 u52 52),(R Z487 u76 76)⟩,⟨(R u28 Z1291 28),Z5145,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2210 u44 44),Z5520,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6746 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4511 u100 100),(R Z7832 u52 52),(R u7 Z719 7)⟩,⟨(R u62 Z1515 62),(R (R Z5248 u86 86) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2463,(R Z5636 u124 124),Z2463,Z2463⟩,⟨Z3521,Z6895,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,Z7089,(R u65 Z69 65)⟩,⟨Z967,(R Z4954 u100 100),Z967,Z967⟩,⟨(R (R Z1843 u44 44) u52 52),Z5372,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2769 u125 125),Z5780,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4168 u114 114),Z7338,(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5069 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z5454,Z2042,Z2042⟩,⟨(R u57 Z2934 57),Z6142,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4351,(R Z7652 u95 95),(R Z544 u76 76)⟩,⟨Z1381,(R Z5195 u86 86),Z1381,Z1381⟩,⟨Z2236,Z5541,Z2236,Z2236⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z6791 u52 52),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z773,(R Z4614 u124 124),Z773,Z773⟩,⟨Z1606,(R (R Z5275 u86 86) u124 124),Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z5658 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z6920,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3835,Z7194,(R Z188 u76 76)⟩,⟨Z1000,Z4980,Z1000,Z1000⟩,⟨Z1924,(R Z5401 u124 124),Z1924,Z1924⟩,⟨Z2848,(R Z5812 u124 124),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R Z4215 u86 86),(R Z7456 u95 95),(R u71 Z366 71)⟩,⟨Z1205,(R Z5090 u100 100),Z1205,Z1205⟩,⟨Z2080,Z5478,Z2080,Z2080⟩,⟨(R u121 Z2955 121),(R Z6343 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u109 Z629 109),Z4419,Z7707,(R u109 Z629 109)⟩,⟨(R u28 Z1403 28),(R Z5212 u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5579 u124 124),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3353,Z6833,Z3353,Z3353⟩⟩,⟨⟨(R Z810 u76 76),Z4699,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1689 65),Z5314,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z5676 u100 100),Z2632,Z2632⟩,⟨Z3642,Z6954,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7003 u95 95),(R u65 Z21 65)⟩,⟨Z882,(R Z4923 u86 86),Z882,Z882⟩,⟨(R (R Z1759 u100 100) u114 114),Z5337,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2662,(R Z5711 u114 114),Z2662,Z2662⟩⟩,⟨⟨Z284,Z3881,(R Z7258 u95 95),Z284⟩,⟨Z1064,(R Z5010 u124 124),Z1064,Z1064⟩,⟨(R Z1972 u110 110),Z5421,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2872,(R Z5864 u124 124),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z443 12),(R Z4292 u114 114),Z7516,(R u12 Z443 12)⟩,⟨(R u121 Z1265 121),(R Z5128 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,Z5507,Z2166,Z2166⟩,⟨(R u57 Z3030 57),Z6719,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z689,(R Z4494 u100 100),(R (R Z7796 u52 52) u95 95),Z689⟩,⟨Z1472,(R (R Z5235 u86 86) u100 100),Z1472,Z1472⟩,⟨Z2434,(R Z5606 u124 124),Z2434,Z2434⟩,⟨Z3455,(R (R Z6879 u44 44) u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,Z7048,(R u1 Z39 1)⟩,⟨Z942,(R Z4940 u100 100),Z942,Z942⟩,⟨Z1808,(R (R Z5357 u100 100) u114 114),Z1808,Z1808⟩,⟨(R Z2743 u54 54),(R Z5750 u124 124),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z319 71),Z4096,(R Z7285 u52 52),(R u71 Z319 71)⟩,⟨(R Z1098 u54 54),(R Z5046 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2010 71),(R Z5441 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2911,Z6035,Z2911,Z2911⟩⟩,⟨⟨Z491,Z4318,(R (R Z7601 u44 44) u95 95),Z491⟩,⟨Z1305,(R Z5155 u124 124),Z1305,Z1305⟩,⟨Z2220,(R Z5525 u100 100),Z2220,Z2220⟩,⟨(R u62 Z3183 62),Z6756,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4546 u124 124),(R Z7848 u52 52),(R u7 Z725 7)⟩,⟨(R u62 Z1520 62),(R (R Z5253 u86 86) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5641 u114 114) u124 124),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3530,(R Z6899 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,Z7112,(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,Z4961,Z971,Z971⟩,⟨(R Z1897 u45 45),Z5378,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2806 126),(R Z5784 u124 124),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4191 u86 86),(R (R Z7393 u44 44) u52 52),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5074,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5459,Z2052,Z2052⟩,⟨(R u57 Z2941 57),(R Z6162 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4361 u124 124),Z7660,(R u12 Z551 12)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5199 u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2240,Z5548,Z2240,Z2240⟩,⟨Z3317,(R Z6804 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z787,Z4655,Z787,Z787⟩,⟨(R u28 Z1623 28),(R (R Z5296 u86 86) u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2544 121),(R Z5662 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z6931,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3858,Z7203,(R (R Z192 u76 76) u100 100)⟩,⟨Z1008,(R Z4985 u114 114),Z1008,Z1008⟩,⟨Z1937,(R Z5405 u114 114),Z1937,Z1937⟩,⟨Z2852,(R Z5842 u114 114),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z370 71),(R Z4235 u86 86),(R Z7466 u52 52),(R u71 Z370 71)⟩,⟨Z1215,Z5098,Z1215,Z1215⟩,⟨(R u57 Z2086 57),Z5489,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z6471,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4448 u114 114),(R (R Z7728 u44 44) u52 52),(R u109 Z641 109)⟩,⟨(R u28 Z1407 28),(R Z5217 u86 86),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5583,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3375,(R Z6848 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),Z4712,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,(R (R Z5691 u100 100) u124 124),Z2642,Z2642⟩,⟨Z3651,Z6958,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z6975,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4732 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5324,Z1706,Z1706⟩,⟨Z2647,(R (R Z5697 u100 100) u114 114),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,Z7220,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1018 u92 92),(R Z4991 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5410 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2857,(R Z5852 u124 124),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4248 u86 86) u124 124),(R Z7481 u52 52),(R u65 Z418 65)⟩,⟨Z1228,Z5111,Z1228,Z1228⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5495 u114 114),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6639 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z654,(R Z4463 u124 124),(R (R Z7772 u44 44) u95 95),Z654⟩,⟨(R u28 Z1412 28),(R (R Z5223 u86 86) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2409,(R Z5589 u100 100),Z2409,Z2409⟩,⟨Z3385,(R Z6855 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,Z7016,(R u65 Z27 65)⟩,⟨(R (R Z912 u86 86) u114 114),(R Z4928 u86 86),(R (R Z912 u86 86) u114 114),(R (R Z912 u86 86) u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5342,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z5736 u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R Z296 u86 86),Z3915,(R Z7264 u95 95),(R Z296 u86 86)⟩,⟨(R Z1074 u86 86),Z5020,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u7 Z1981 7),Z5427,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2877,(R Z5871 u124 124),Z2877,Z2877⟩⟩,⟨⟨Z472,Z4300,(R Z7559 u52 52),Z472⟩,⟨(R u121 Z1276 121),(R Z5135 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z5512,Z2186,Z2186⟩,⟨(R u121 Z3055 121),(R Z6727 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4502 u100 100),(R Z7812 u44 44),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5241 u86 86) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2440 109),Z5616,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R Z7066 u52 52),(R u65 Z62 65)⟩,⟨Z948,Z4947,Z948,Z948⟩,⟨Z1817,(R Z5362 u100 100),Z1817,Z1817⟩,⟨Z2755,(R Z5772 u124 124),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z325 71),Z4119,Z7308,(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5057 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z5447 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2923,Z6079,Z2923,Z2923⟩⟩,⟨⟨(R u12 Z503 12),Z4330,Z7613,(R u12 Z503 12)⟩,⟨(R Z1339 u94 94),(R Z5182 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2225,(R (R Z5530 u100 100) u124 124),Z2225,Z2225⟩,⟨Z3231,Z6767,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z746 71),Z4575,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1563,(R Z5258 u86 86),Z1563,Z1563⟩,⟨(R (R Z2501 u110 110) u128 128),Z5649,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3546,Z6906,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R Z7154 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),(R Z4967 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1903,Z5386,Z1903,Z1903⟩,⟨Z2827,(R Z5800 u124 124),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z343 7),(R Z4199 u86 86),Z7417,(R u7 Z343 7)⟩,⟨Z1182,Z5081,Z1182,Z1182⟩,⟨Z2070,Z5468,Z2070,Z2070⟩,⟨(R u57 Z2946 57),(R Z6227 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4371,Z7673,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1396 28),(R Z5205 u86 86),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5568,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3326,Z6813,Z3326,Z3326⟩⟩,⟨⟨Z800,(R Z4683 u114 114),Z800,Z800⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5302 u86 86) u114 114),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2556 u114 114),(R Z5668 u100 100),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3609,(R Z6944 u52 52),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,Z6979,(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4907,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R Z5328 u100 100),Z1724,Z1724⟩,⟨Z2655,(R Z5701 u100 100),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,Z7226,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1022 u92 92),(R (R Z4996 u100 100) u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1957,Z5414,Z1957,Z1957⟩,⟨Z2862,(R Z5856 u114 114),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z427 65),Z4264,(R Z7499 u52 52),(R u65 Z427 65)⟩,⟨(R Z1232 u86 86),Z5117,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5499,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6683 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4476 u100 100),(R Z7781 u95 95),(R Z675 u46 46)⟩,⟨Z1447,(R Z5228 u86 86),Z1447,Z1447⟩,⟨Z2426,(R Z5594 u100 100),Z2426,Z2426⟩,⟨Z3425,(R Z6861 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R Z7025 u52 52),(R u65 Z31 65)⟩,⟨(R (R Z916 u86 86) u114 114),(R Z4933 u86 86),(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,⟨Z1788,Z5348,Z1788,Z1788⟩,⟨(R (R Z2717 u100 100) u124 124),(R (R Z5741 u114 114) u124 124),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4053 u86 86),(R Z7268 u44 44),(R u7 Z306 7)⟩,⟨Z1079,Z5038,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5432,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5907,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z484,(R Z4306 u124 124),Z7570,Z484⟩,⟨Z1282,Z5141,Z1282,Z1282⟩,⟨Z2200,Z5517,Z2200,Z2200⟩,⟨(R u121 Z3059 121),(R Z6739 u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4507 u100 100) u124 124),(R Z7825 u52 52),(R u7 Z713 7)⟩,⟨(R u62 Z1509 62),(R (R Z5245 u86 86) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2446,Z5624,Z2446,Z2446⟩,⟨Z3506,(R Z6892 u95 95),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,Z7082,(R u65 Z66 65)⟩,⟨Z958,Z4951,Z958,Z958⟩,⟨Z1831,Z5369,Z1831,Z1831⟩,⟨Z2764,(R (R Z5777 u114 114) u124 124),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),(R Z4144 u100 100),Z7335,(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R Z5061 u86 86) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5451 u100 100),Z2030,Z2030⟩,⟨(R Z2929 u128 128),Z6118,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4346 u114 114),(R Z7632 u52 52),(R Z540 u76 76)⟩,⟨(R u28 Z1347 28),(R Z5192 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2232,Z5538,Z2232,Z2232⟩,⟨(R Z3235 u64 64),Z6786,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z765 12),Z4587,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1577,(R Z5267 u86 86),Z1577,Z1577⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5654 u100 100),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3564,(R Z6913 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3830,(R Z7165 u52 52),(R u12 Z161 12)⟩,⟨(R u28 Z987 28),Z4975,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1911 109),Z5398,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2833,(R Z5806 u114 114),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4207 u86 86) u100 100),(R Z7440 u44 44),(R u71 Z363 71)⟩,⟨Z1200,(R Z5086 u124 124),Z1200,Z1200⟩,⟨(R Z2077 u100 100),(R Z5475 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2951 121),(R Z6333 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4399 u114 114),(R Z7697 u95 95),(R Z621 u45 45)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5209 u86 86),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u109 Z2334 109),(R (R Z5575 u114 114) u124 124),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3337,(R Z6827 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4688 u114 114) u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z5310 u86 86) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u54 54),(R Z5673 u100 100),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3619,(R Z6950 u95 95),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z6988 u44 44),(R u1 Z18 1)⟩,⟨Z875,(R Z4919 u124 124),Z875,Z875⟩,⟨Z1734,(R Z5334 u114 114),Z1734,Z1734⟩,⟨Z2659,(R (R Z5705 u100 100) u124 124),Z2659,Z2659⟩⟩,⟨⟨Z268,Z3878,(R Z7236 u52 52),Z268⟩,⟨Z1046,(R Z5001 u100 100),Z1046,Z1046⟩,⟨Z1966,Z5418,Z1966,Z1966⟩,⟨Z2866,(R (R Z5860 u114 114) u124 124),Z2866,Z2866⟩⟩,⟨⟨Z436,Z4280,(R Z7508 u44 44),Z436⟩,⟨(R u57 Z1239 57),(R Z5125 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5504 u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z3021 57),(R Z6709 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z679,(R (R Z4490 u100 100) u114 114),(R Z7790 u95 95),Z679⟩,⟨Z1469,(R Z5232 u86 86),Z1469,Z1469⟩,⟨(R u109 Z2431 109),Z5599,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3446,(R Z6872 u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z7038,Z35⟩,⟨Z938,Z4937,Z938,Z938⟩,⟨Z1802,(R Z5352 u100 100),Z1802,Z1802⟩,⟨Z2738,Z5746,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),Z4062,(R Z7276 u52 52),(R u7 Z315 7)⟩,⟨Z1087,(R Z5042 u114 114),Z1087,Z1087⟩,⟨(R u7 Z1996 7),Z5438,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2907,Z6029,Z2907,Z2907⟩⟩,⟨⟨(R Z488 u76 76),Z4311,(R Z7597 u95 95),(R Z488 u76 76)⟩,⟨Z1293,(R Z5146 u124 124),Z1293,Z1293⟩,⟨(R Z2212 u44 44),(R Z5521 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6749,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4512 u100 100),(R Z7835 u52 52),(R u7 Z720 7)⟩,⟨(R u62 Z1516 62),(R (R Z5249 u86 86) u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5638 u114 114),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3524,Z6896,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R Z7091 u44 44),(R u65 Z70 65)⟩,⟨Z968,Z4955,Z968,Z968⟩,⟨Z1871,Z5375,Z1871,Z1871⟩,⟨(R Z2770 u125 125),(R Z5781 u124 124),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z334,Z4176,(R Z7362 u95 95),Z334⟩,⟨(R u7 Z1148 7),(R (R Z5071 u86 86) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z5455,Z2044,Z2044⟩,⟨(R u57 Z2938 57),(R Z6154 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z545,Z4354,(R (R Z7656 u44 44) u95 95),Z545⟩,⟨Z1387,(R (R Z5196 u86 86) u100 100),Z1387,Z1387⟩,⟨Z2237,Z5544,Z2237,Z2237⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z6794,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z774,(R Z4650 u114 114),Z774,Z774⟩,⟨(R u28 Z1611 28),(R Z5276 u86 86),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u57 Z2515 57),(R Z5659 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,(R Z6923 u95 95),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3839,Z7197,(R (R Z189 u76 76) u100 100)⟩,⟨Z1002,Z4981,Z1002,Z1002⟩,⟨Z1925,Z5402,Z1925,Z1925⟩,⟨Z2849,(R Z5816 u124 124),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z367 71),(R Z4220 u86 86),(R (R Z7457 u44 44) u95 95),(R u71 Z367 71)⟩,⟨Z1206,Z5091,Z1206,Z1206⟩,⟨(R Z2081 u100 100),(R Z5479 u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2956 121),(R Z6386 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,(R Z4423 u100 100),Z7713,Z631⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5213 u86 86),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5580,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3357,Z6834,Z3357,Z3357⟩⟩,⟨⟨Z811,(R Z4703 u124 124),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5315 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z5677 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3644,(R Z6955 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R (R Z7007 u52 52) u95 95),(R u65 Z22 65)⟩,⟨Z883,(R Z4924 u86 86),Z883,Z883⟩,⟨(R Z1760 u100 100),(R Z5338 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2663,Z5713,Z2663,Z2663⟩⟩,⟨⟨Z288,Z3882,(R Z7259 u95 95),Z288⟩,⟨Z1067,(R Z5015 u114 114),Z1067,Z1067⟩,⟨(R Z1974 u110 110),Z5422,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2873,(R Z5866 u124 124),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z452 12),Z4295,Z7517,(R u12 Z452 12)⟩,⟨(R u121 Z1268 121),(R Z5129 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,(R Z5508 u124 124),Z2171,Z2171⟩,⟨(R u57 Z3031 57),Z6720,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4495 u100 100),(R Z7799 u44 44),(R Z699 u94 94)⟩,⟨Z1490,(R Z5236 u86 86),Z1490,Z1490⟩,⟨Z2435,Z5607,Z2435,Z2435⟩,⟨Z3456,(R Z6883 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R Z7049 u44 44),(R u1 Z41 1)⟩,⟨Z943,Z4941,Z943,Z943⟩,⟨(R Z1813 u100 100),(R Z5358 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2744 u54 54),(R Z5752 u124 124),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4099 u114 114),(R (R Z7288 u44 44) u52 52),(R u71 Z320 71)⟩,⟨(R Z1100 u54 54),(R Z5052 u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2012 71),Z5442,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2914,Z6039,Z2914,Z2914⟩⟩,⟨⟨(R Z492 u76 76),Z4320,(R (R Z7603 u52 52) u95 95),(R Z492 u76 76)⟩,⟨Z1313,(R Z5163 u124 124),Z1313,Z1313⟩,⟨Z2221,(R (R Z5526 u100 100) u114 114),Z2221,Z2221⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6757,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4548 u124 124),(R (R Z7851 u44 44) u52 52),(R u71 Z733 71)⟩,⟨Z1554,(R (R Z5254 u86 86) u100 100),Z1554,Z1554⟩,⟨Z2485,(R Z5642 u114 114),Z2485,Z2485⟩,⟨Z3531,Z6900,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3822,(R Z7114 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z972 28),Z4962,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1898,Z5379,Z1898,Z1898⟩,⟨(R u126 Z2812 126),Z5785,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4192 u86 86),(R Z7397 u52 52),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z5075,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,Z5460,Z2053,Z2053⟩,⟨(R u57 Z2942 57),(R Z6163 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4362 u124 124),Z7661,(R u28 (R u12 Z552 12) 28)⟩,⟨(R Z1391 u92 92),(R Z5201 u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2241,(R Z5549 u124 124),Z2241,Z2241⟩,⟨Z3318,(R Z6809 u95 95),Z3318,Z3318⟩⟩,⟨⟨Z788,(R Z4666 u124 124),Z788,Z788⟩,⟨(R Z1630 u64 64),(R (R Z5298 u86 86) u114 114),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2547 121),(R Z5663 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z6934,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3859,Z7204,(R (R Z193 u76 76) u100 100)⟩,⟨Z1009,Z4986,Z1009,Z1009⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5406 u114 114) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2853,(R Z5845 u124 124),Z2853,Z2853⟩⟩,⟨⟨Z387,(R Z4239 u86 86),(R Z7470 u44 44),Z387⟩,⟨Z1217,(R Z5100 u124 124),Z1217,Z1217⟩,⟨(R u121 Z2112 121),Z5490,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),(R Z6478 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4451,(R Z7732 u52 52),(R u109 Z644 109)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5218 u86 86),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2401,(R Z5584 u124 124),Z2401,Z2401⟩,⟨Z3378,(R Z6849 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z840 65),(R Z4716 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5320,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,(R (R Z5693 u100 100) u114 114),Z2643,Z2643⟩,⟨Z3653,Z6959,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,Z6976,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4904 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5325 u124 124),Z1712,Z1712⟩,⟨Z2649,(R Z5698 u100 100),Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,Z7221,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1019,(R Z4992 u100 100),Z1019,Z1019⟩,⟨Z1951,Z5411,Z1951,Z1951⟩,⟨Z2858,(R Z5853 u114 114),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z421 65),(R Z4251 u86 86),(R (R Z7484 u44 44) u52 52),(R u65 Z421 65)⟩,⟨(R Z1229 u86 86),(R Z5113 u124 124),(R Z1229 u86 86),(R Z1229 u86 86)⟩,⟨(R u121 Z2123 121),(R Z5496 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6647 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z657,(R Z4464 u124 124),(R (R Z7774 u52 52) u95 95),Z657⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5224 u86 86),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2411,(R Z5591 u100 100),Z2411,Z2411⟩,⟨Z3386,Z6857,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,Z7022,(R u65 Z28 65)⟩,⟨(R (R Z913 u86 86) u114 114),(R Z4930 u86 86),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1765,Z5343,Z1765,Z1765⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z5738 u114 114),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R Z297 u86 86),(R Z3927 u100 100),Z7265,(R Z297 u86 86)⟩,⟨Z1075,(R Z5027 u124 124),Z1075,Z1075⟩,⟨(R u7 Z1984 7),(R Z5429 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,(R Z5872 u124 124),Z2878,Z2878⟩⟩,⟨⟨Z473,Z4301,(R (R Z7562 u44 44) u52 52),Z473⟩,⟨(R u121 Z1277 121),(R (R Z5136 u100 100) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2187 u110 110),Z5514,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3056 121),(R Z6729 u52 52),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z705,(R Z4503 u100 100),(R (R Z7813 u44 44) u52 52),Z705⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5242 u86 86),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u109 Z2441 109),(R Z5619 u114 114),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R Z7073 u95 95),(R u65 Z63 65)⟩,⟨Z950,Z4948,Z950,Z950⟩,⟨Z1819,Z5363,Z1819,Z1819⟩,⟨Z2757,(R Z5774 u114 114),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),(R Z4123 u86 86),Z7314,(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5058 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R (R Z5448 u100 100) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2925 u128 128),(R Z6095 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z519,Z4332,(R Z7621 u52 52),Z519⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5185 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2226,(R Z5531 u100 100),Z2226,Z2226⟩,⟨(R Z3232 u64 64),(R Z6777 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4582 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1566,(R Z5263 u86 86),Z1566,Z1566⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5650 u124 124),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3547,Z6909,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R Z7156 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z981 28),Z4969,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u109 Z1905 109),(R Z5388 u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,(R Z5802 u114 114),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z344 7),(R Z4200 u86 86),(R Z7421 u52 52),(R u7 Z344 7)⟩,⟨Z1193,(R Z5082 u114 114),Z1193,Z1193⟩,⟨Z2071,(R Z5471 u124 124),Z2071,Z2071⟩,⟨(R u57 Z2947 57),Z6247,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4376 u100 100),Z7675,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R Z5206 u86 86) u124 124),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5572 u114 114),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3328,(R Z6816 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z804,(R (R Z4685 u114 114) u124 124),Z804,Z804⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5305 u86 86) u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2570,(R Z5669 u100 100),Z2570,Z2570⟩,⟨Z3610,Z6946,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R Z6980 u52 52),(R u1 Z15 1)⟩,⟨Z859,Z4908,Z859,Z859⟩,⟨Z1726,Z5329,Z1726,Z1726⟩,⟨Z2656,(R Z5702 u100 100),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,Z7227,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z4998 u100 100),Z1023,Z1023⟩,⟨Z1960,(R Z5415 u124 124),Z1960,Z1960⟩,⟨Z2863,(R Z5857 u114 114),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z428 65),(R Z4267 u100 100),Z7504,(R u65 Z428 65)⟩,⟨Z1233,Z5118,Z1233,Z1233⟩,⟨Z2136,(R Z5501 u124 124),Z2136,Z2136⟩,⟨Z3018,(R (R Z6695 u44 44) u52 52),Z3018,Z3018⟩⟩,⟨⟨(R Z676 u46 46),(R Z4479 u100 100),(R (R Z7783 u44 44) u95 95),(R Z676 u46 46)⟩,⟨Z1449,(R (R Z5229 u86 86) u114 114),Z1449,Z1449⟩,⟨(R u109 Z2428 109),(R (R Z5596 u100 100) u124 124),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3427,(R Z6865 u44 44),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7026,(R u65 Z32 65)⟩,⟨Z917,(R Z4934 u86 86),Z917,Z917⟩,⟨Z1789,Z5349,Z1789,Z1789⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z5742 u114 114),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4055 u86 86),(R Z7270 u52 52),(R u7 Z308 7)⟩,⟨Z1081,Z5039,Z1081,Z1081⟩,⟨(R u7 Z1992 7),Z5433,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5931,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z485,(R Z4307 u124 124),Z7573,Z485⟩,⟨Z1288,(R Z5142 u114 114),Z1288,Z1288⟩,⟨Z2206,Z5518,Z2206,Z2206⟩,⟨(R u121 Z3060 121),Z6743,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4508 u100 100) u124 124),(R (R Z7828 u44 44) u52 52),(R u7 Z714 7)⟩,⟨(R u62 Z1510 62),(R Z5246 u86 86),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2452,(R Z5632 u114 114),Z2452,Z2452⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,Z7083,(R u65 Z67 65)⟩,⟨Z964,Z4952,Z964,Z964⟩,⟨(R (R Z1839 u44 44) u52 52),Z5370,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2766 u125 125),(R Z5778 u114 114),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4148,Z7336,(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5063 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2036,(R (R Z5452 u100 100) u124 124),Z2036,Z2036⟩,⟨(R Z2930 u128 128),(R Z6134 u95 95),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4348 u114 114),(R Z7639 u44 44),(R Z541 u76 76)⟩,⟨(R u28 Z1349 28),(R Z5193 u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2233,Z5539,Z2233,Z2233⟩,⟨Z3254,Z6788,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z770 12),(R Z4599 u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1578,(R (R Z5271 u86 86) u114 114),Z1578,Z1578⟩,⟨Z2507,(R Z5656 u100 100),Z2507,Z2507⟩,⟨Z3566,(R Z6915 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3831,(R (R Z7168 u44 44) u52 52),Z164⟩,⟨Z997,(R Z4977 u124 124),Z997,Z997⟩,⟨(R u109 Z1914 109),Z5399,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2836,(R Z5809 u124 124),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4208 u86 86) u100 100),(R Z7453 u95 95),(R u71 Z364 71)⟩,⟨Z1203,Z5087,Z1203,Z1203⟩,⟨(R Z2078 u100 100),Z5476,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2952 121),(R Z6335 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4403,(R (R Z7701 u44 44) u95 95),(R Z625 u45 45)⟩,⟨(R u28 Z1401 28),(R (R Z5210 u86 86) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u109 Z2336 109),(R Z5576 u114 114),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3341,Z6831,Z3341,Z3341⟩⟩,⟨⟨Z808,(R Z4691 u114 114),Z808,Z808⟩,⟨(R u1 Z1672 1),(R (R Z5312 u86 86) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z5674 u100 100) u114 114),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3620,Z6952,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R Z6990 u52 52),(R u65 Z19 65)⟩,⟨Z877,(R Z4921 u86 86),Z877,Z877⟩,⟨Z1743,Z5335,Z1743,Z1743⟩,⟨Z2660,(R Z5706 u100 100),Z2660,Z2660⟩⟩,⟨⟨Z269,Z3879,(R Z7244 u44 44),Z269⟩,⟨Z1049,Z5005,Z1049,Z1049⟩,⟨Z1969,(R Z5419 u100 100),Z1969,Z1969⟩,⟨Z2868,(R Z5861 u114 114),Z2868,Z2868⟩⟩,⟨⟨Z440,Z4286,Z7509,Z440⟩,⟨(R u57 Z1242 57),Z5126,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),Z5505,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3022 57),Z6713,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z680,(R (R Z4491 u100 100) u114 114),(R (R (R Z7792 u44 44) u52 52) u95 95),Z680⟩,⟨Z1470,(R (R Z5233 u86 86) u124 124),Z1470,Z1470⟩,⟨Z2432,(R Z5602 u114 114),Z2432,Z2432⟩,⟨Z3452,(R Z6874 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7044 u95 95),(R u1 Z36 1)⟩,⟨Z940,Z4938,Z940,Z940⟩,⟨Z1803,(R Z5353 u100 100),Z1803,Z1803⟩,⟨(R Z2740 u54 54),(R Z5748 u124 124),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4076 u100 100),Z7278,(R u7 Z317 7)⟩,⟨Z1088,(R Z5043 u114 114),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5439,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,Z6030,Z2908,Z2908⟩⟩,⟨⟨(R Z489 u76 76),Z4312,(R Z7598 u95 95),(R Z489 u76 76)⟩,⟨(R u28 Z1299 28),Z5147,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2217,(R Z5522 u100 100),Z2217,Z2217⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6751,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4531 u114 114),(R (R Z7838 u44 44) u52 52),(R u7 Z722 7)⟩,⟨(R u62 Z1518 62),(R (R Z5251 u86 86) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5639 u114 114),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3525,(R Z6897 u44 44),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R Z7093 u52 52),(R u65 Z71 65)⟩,⟨Z969,Z4959,Z969,Z969⟩,⟨(R Z1893 u45 45),(R Z5376 u114 114),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2771 u125 125),Z5782,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4182 u124 124),Z7377,(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5072 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z5457,Z2047,Z2047⟩,⟨(R u57 Z2939 57),(R Z6155 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4356,(R (R Z7658 u52 52) u95 95),(R u12 Z547 12)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5197 u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2238,(R Z5545 u114 114),Z2238,Z2238⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6795,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z776 12),(R Z4651 u114 114),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u28 Z1612 28),(R (R Z5279 u86 86) u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u57 Z2516 57),(R Z5660 u100 100),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3582,Z6925,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3840,(R Z7198 u44 44),(R Z190 u100 100)⟩,⟨Z1003,Z4982,Z1003,Z1003⟩,⟨Z1928,(R Z5403 u114 114),Z1928,Z1928⟩,⟨Z2850,(R Z5839 u114 114),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),(R Z4227 u86 86),(R (R Z7459 u52 52) u95 95),(R u71 Z368 71)⟩,⟨Z1207,Z5095,Z1207,Z1207⟩,⟨(R Z2082 u100 100),Z5480,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2957 121),(R Z6395 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4424 u100 100),(R Z7714 u44 44),(R u109 Z632 109)⟩,⟨(R u28 Z1405 28),(R Z5215 u86 86),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5581,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3359,(R Z6835 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R Z4704 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R (R Z5678 u100 100) u124 124),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,Z6956,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z7011,(R u65 Z23 65)⟩,⟨Z885,(R (R Z4925 u86 86) u100 100),Z885,Z885⟩,⟨(R (R Z1761 u100 100) u114 114),Z5339,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2664,(R Z5715 u124 124),Z2664,Z2664⟩⟩,⟨⟨Z291,Z3883,(R Z7260 u95 95),Z291⟩,⟨(R Z1070 u86 86),Z5016,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1975 u110 110),Z5424,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2874,(R Z5868 u124 124),Z2874,Z2874⟩⟩,⟨⟨(R u12 Z453 12),Z4297,(R Z7518 u44 44),(R u12 Z453 12)⟩,⟨(R u121 Z1270 121),(R (R Z5132 u100 100) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z5509 u100 100),Z2177,Z2177⟩,⟨(R u57 Z3032 57),Z6723,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4496 u100 100),(R Z7801 u52 52),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5237 u86 86),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2437,(R Z5611 u114 114),Z2437,Z2437⟩,⟨Z3458,Z6884,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R Z7051 u52 52),(R u1 Z42 1)⟩,⟨Z944,Z4942,Z944,Z944⟩,⟨(R Z1814 u100 100),(R Z5359 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2746,Z5756,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z321 71),Z4103,(R Z7292 u52 52),(R u71 Z321 71)⟩,⟨(R Z1101 u54 54),Z5053,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2013 71),(R Z5443 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2916,Z6041,Z2916,Z2916⟩⟩,⟨⟨Z493,(R Z4322 u100 100),(R Z7604 u95 95),Z493⟩,⟨Z1322,Z5175,Z1322,Z1322⟩,⟨Z2222,(R Z5527 u100 100),Z2222,Z2222⟩,⟨(R u126 Z3204 126),Z6759,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4563,(R Z7852 u52 52),(R u71 Z736 71)⟩,⟨Z1556,(R (R Z5255 u86 86) u100 100),Z1556,Z1556⟩,⟨Z2487,(R Z5645 u124 124),Z2487,Z2487⟩,⟨Z3533,Z6902,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R Z7124 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z4964 u124 124),Z973,Z973⟩,⟨(R u109 Z1899 109),(R Z5380 u124 124),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2821 u86 86) u114 114),(R Z5786 u124 124),(R (R Z2821 u86 86) u114 114),(R (R Z2821 u86 86) u114 114)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4194 u86 86),Z7399,(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5076 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,(R Z5462 u124 124),Z2055,Z2055⟩,⟨(R u57 Z2943 57),Z6173,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4363 u124 124),Z7662,(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5202 u86 86) u114 114),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2269,Z5550,Z2269,Z2269⟩,⟨Z3319,Z6810,Z3319,Z3319⟩⟩,⟨⟨Z794,(R Z4668 u124 124),Z794,Z794⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R Z5299 u86 86) u114 114),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u121 Z2548 121),(R Z5665 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R Z6937 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z7207,Z194⟩,⟨Z1012,Z4987,Z1012,Z1012⟩,⟨(R Z1946 u46 46),(R Z5407 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2854,Z5846,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z398 1),(R Z4243 u86 86),(R Z7472 u52 52),(R u1 Z398 1)⟩,⟨Z1225,Z5101,Z1225,Z1225⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5492 u124 124),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6527 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z646,Z4455,(R Z7769 u95 95),Z646⟩,⟨(R u28 Z1409 28),(R (R Z5220 u86 86) u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2406,(R Z5586 u124 124),Z2406,Z2406⟩,⟨Z3380,(R Z6851 u95 95),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z843 65),Z4719,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5321 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2644,(R (R Z5694 u100 100) u114 114),Z2644,Z2644⟩,⟨Z3656,Z6965,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3666,Z6977,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4905,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1715,Z5326,Z1715,Z1715⟩,⟨Z2651,(R Z5699 u100 100),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R Z7223 u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1020 u92 92),(R Z4993 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1953,Z5412,Z1953,Z1953⟩,⟨Z2859,(R Z5854 u114 114),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),Z4254,(R Z7488 u52 52),(R u65 Z422 65)⟩,⟨(R Z1230 u86 86),(R Z5115 u100 100),(R Z1230 u86 86),(R Z1230 u86 86)⟩,⟨(R u121 Z2125 121),(R (R Z5497 u114 114) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6659 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z663,Z4467,(R Z7775 u95 95),Z663⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5225 u86 86),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2423 u45 45),(R (R Z5592 u100 100) u114 114),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3388,Z6858,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7023 u44 44),(R u65 Z29 65)⟩,⟨(R Z914 u114 114),(R (R Z4931 u86 86) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1773,Z5345,Z1773,Z1773⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z5739 u114 114),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R Z298 u86 86),Z3955,Z7266,(R Z298 u86 86)⟩,⟨Z1077,(R Z5036 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5430,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z5883,Z2888,Z2888⟩⟩,⟨⟨Z476,Z4303,(R Z7566 u52 52),Z476⟩,⟨(R u121 Z1279 121),(R Z5137 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u110 110),(R Z5515 u114 114),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3057 121),Z6731,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4504 u100 100),(R Z7817 u52 52),(R u7 Z707 7)⟩,⟨(R u62 Z1504 62),(R Z5243 u86 86),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u109 Z2443 109),Z5620,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3503,Z6889,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R Z7078 u44 44),(R u65 Z64 65)⟩,⟨Z952,Z4949,Z952,Z952⟩,⟨Z1822,Z5366,Z1822,Z1822⟩,⟨Z2758,(R Z5775 u114 114),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),Z4130,Z7326,(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R Z5059 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z5449 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2926 u128 128),Z6114,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z535,Z4334,(R Z7625 u52 52),Z535⟩,⟨Z1341,(R Z5188 u124 124),Z1341,Z1341⟩,⟨Z2228,Z5532,Z2228,Z2228⟩,⟨(R Z3233 u64 64),(R Z6784 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z754 u95 95),(R Z4583 u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1574,(R Z5264 u86 86),Z1574,Z1574⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5652 u124 124),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3548,Z6911,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,Z7158,(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4972,Z982,Z982⟩,⟨(R u109 Z1908 109),Z5389,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2829,(R Z5803 u114 114),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z361 71),(R Z4203 u86 86),Z7428,(R u71 Z361 71)⟩,⟨Z1195,Z5084,Z1195,Z1195⟩,⟨Z2072,Z5472,Z2072,Z2072⟩,⟨(R u57 Z2948 57),Z6271,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u12 Z568 12) u44 44),Z4380,(R (R Z7683 u44 44) u52 52),(R (R u12 Z568 12) u44 44)⟩,⟨(R u28 Z1398 28),(R Z5207 u86 86),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5573 u114 114),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3331,Z6818,Z3331,Z3331⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4686 u114 114) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1659,(R (R Z5308 u86 86) u124 124),Z1659,Z1659⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z5670 u100 100) u124 124),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3611,Z6947,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,Z6981,(R u1 Z16 1)⟩,⟨Z864,Z4911,Z864,Z864⟩,⟨Z1728,Z5330,Z1728,Z1728⟩,⟨Z2657,(R (R Z5703 u100 100) u124 124),Z2657,Z2657⟩⟩,⟨⟨Z247,Z3876,Z7233,Z247⟩,⟨Z1032,(R Z4999 u100 100),Z1032,Z1032⟩,⟨Z1962,Z5416,Z1962,Z1962⟩,⟨Z2864,(R (R Z5858 u114 114) u124 124),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),(R Z4268 u100 100),Z7506,(R u65 Z430 65)⟩,⟨(R Z1234 u86 86),Z5120,(R Z1234 u86 86),(R Z1234 u86 86)⟩,⟨Z2145,Z5502,Z2145,Z2145⟩,⟨(R u57 Z3019 57),(R Z6699 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4480 u100 100),(R (R Z7785 u52 52) u95 95),(R Z677 u46 46)⟩,⟨Z1458,(R Z5230 u86 86),Z1458,Z1458⟩,⟨(R u109 Z2429 109),(R Z5597 u100 100),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3437,(R Z6867 u52 52),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R (R Z7032 u44 44) u52 52),(R u65 Z33 65)⟩,⟨Z926,(R (R Z4935 u86 86) u124 124),Z926,Z926⟩,⟨Z1790,(R Z5350 u124 124),Z1790,Z1790⟩,⟨Z2719,Z5743,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),(R Z4056 u86 86),Z7273,(R u7 Z309 7)⟩,⟨Z1082,(R Z5040 u124 124),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5434,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5939 u44 44),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z486,(R Z4308 u124 124),(R Z7576 u52 52),Z486⟩,⟨(R u28 Z1290 28),Z5144,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2207,(R Z5519 u124 124),Z2207,Z2207⟩,⟨(R Z3069 u124 124),(R Z6744 u44 44),(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4510 u100 100),(R Z7830 u52 52),(R u7 Z716 7)⟩,⟨(R u62 Z1513 62),(R (R Z5247 u86 86) u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2454,Z5634,Z2454,Z2454⟩,⟨Z3519,Z6894,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R Z7086 u95 95),(R u65 Z68 65)⟩,⟨Z966,Z4953,Z966,Z966⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5371 u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2767 u125 125),Z5779,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4167 u114 114),Z7337,(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R Z5067 u86 86) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z5453 u100 100),Z2041,Z2041⟩,⟨(R u57 Z2933 57),Z6138,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4350,(R Z7641 u52 52),(R Z543 u76 76)⟩,⟨Z1358,(R Z5194 u86 86),Z1358,Z1358⟩,⟨Z2234,(R Z5540 u124 124),Z2234,Z2234⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6789 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z771 12),Z4603,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1579,(R Z5273 u86 86),Z1579,Z1579⟩,⟨(R u57 Z2509 57),(R (R Z5657 u100 100) u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z6919,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z179,Z3833,(R Z7193 u95 95),Z179⟩,⟨Z999,(R Z4979 u100 100),Z999,Z999⟩,⟨Z1920,Z5400,Z1920,Z1920⟩,⟨Z2839,Z5810,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z365 71),(R Z4211 u86 86),(R Z7454 u95 95),(R u71 Z365 71)⟩,⟨Z1204,Z5089,Z1204,Z1204⟩,⟨(R Z2079 u100 100),Z5477,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2953 121),(R Z6341 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z628,(R Z4416 u124 124),(R (R Z7703 u52 52) u95 95),Z628⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5211 u86 86),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u109 Z2339 109),Z5577,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3351,Z6832,Z3351,Z3351⟩⟩,⟨⟨(R Z809 u76 76),Z4695,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1675 1),Z5313,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z5675 u100 100),Z2613,Z2613⟩,⟨Z3632,Z6953,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7001 u95 95),(R u65 Z20 65)⟩,⟨Z879,(R Z4922 u86 86),Z879,Z879⟩,⟨Z1756,Z5336,Z1756,Z1756⟩,⟨Z2661,(R (R Z5707 u100 100) u124 124),Z2661,Z2661⟩⟩,⟨⟨Z270,Z3880,(R Z7246 u52 52),Z270⟩,⟨Z1062,Z5008,Z1062,Z1062⟩,⟨(R Z1971 u110 110),Z5420,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2869,(R (R Z5862 u114 114) u124 124),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z441 12),(R Z4291 u114 114),(R Z7510 u52 52),(R u12 Z441 12)⟩,⟨(R u57 Z1248 57),(R Z5127 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5506 u124 124),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u57 Z3029 57),Z6717,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z683,(R (R Z4492 u100 100) u114 114),(R (R Z7793 u44 44) u95 95),Z683⟩,⟨Z1471,(R Z5234 u86 86),Z1471,Z1471⟩,⟨Z2433,Z5604,Z2433,Z2433⟩,⟨Z3454,(R Z6876 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7046,(R u1 Z38 1)⟩,⟨Z941,Z4939,Z941,Z941⟩,⟨Z1805,(R Z5354 u100 100),Z1805,Z1805⟩,⟨(R Z2741 u54 54),Z5749,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z318 71),Z4083,(R Z7283 u44 44),(R u71 Z318 71)⟩,⟨Z1093,(R (R Z5045 u114 114) u124 124),Z1093,Z1093⟩,⟨(R u71 Z2007 71),Z5440,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2910,Z6031,Z2910,Z2910⟩⟩,⟨⟨(R Z490 u76 76),Z4316,(R Z7599 u95 95),(R Z490 u76 76)⟩,⟨(R u28 Z1302 28),(R Z5151 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2219,(R Z5523 u100 100),Z2219,Z2219⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6755 u95 95),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4535,(R (R Z7844 u44 44) u52 52),(R u7 Z723 7)⟩,⟨(R u62 Z1519 62),(R (R (R Z5252 u86 86) u100 100) u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5640 u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3527,Z6898,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3808,Z7101,Z88⟩,⟨Z970,(R Z4960 u114 114),Z970,Z970⟩,⟨Z1894,Z5377,Z1894,Z1894⟩,⟨(R u126 Z2800 126),Z5783,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4184 u124 124),Z7387,(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5073,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2049,(R Z5458 u114 114),Z2049,Z2049⟩,⟨(R u57 Z2940 57),Z6158,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4358,(R Z7659 u95 95),(R u28 (R u12 Z549 12) 28)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5198 u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2239,Z5547,Z2239,Z2239⟩,⟨(R (R Z3263 u95 95) u125 125),Z6800,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z777 12),Z4654,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1614,(R (R Z5292 u86 86) u114 114),Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R (R Z5661 u100 100) u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z6926,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3854,(R Z7200 u52 52),(R (R Z191 u76 76) u100 100)⟩,⟨Z1006,Z4984,Z1006,Z1006⟩,⟨Z1931,(R Z5404 u114 114),Z1931,Z1931⟩,⟨Z2851,(R (R Z5841 u114 114) u124 124),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4231 u86 86) u114 114),(R Z7464 u44 44),(R u71 Z369 71)⟩,⟨Z1213,(R Z5096 u114 114),Z1213,Z1213⟩,⟨Z2083,(R Z5488 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z6457 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4447 u114 114),(R Z7723 u44 44),(R u109 Z635 109)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R Z5216 u86 86) u114 114),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5582 u124 124),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3373,(R Z6837 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),Z4707,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5317,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,(R Z5689 u100 100),Z2640,Z2640⟩,⟨Z3649,(R Z6957 u52 52),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R Z7012 u44 44),(R u65 Z24 65)⟩,⟨Z892,(R Z4926 u86 86),Z892,Z892⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5340 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2665,(R Z5723 u124 124),Z2665,Z2665⟩⟩,⟨⟨(R Z294 u86 86),Z3884,(R (R Z7261 u44 44) u95 95),(R Z294 u86 86)⟩,⟨(R Z1072 u86 86),Z5017,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1976 u110 110),(R Z5425 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2875,(R Z5869 u124 124),Z2875,Z2875⟩⟩,⟨⟨(R u12 Z456 12),Z4298,(R Z7520 u52 52),(R u12 Z456 12)⟩,⟨(R u121 Z1271 121),(R Z5133 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u110 110),Z5510,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3033 57),Z6725,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4499 u100 100),(R Z7808 u44 44),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5238 u86 86),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u109 Z2438 109),Z5613,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3491,Z6885,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,Z7054,(R u1 Z43 1)⟩,⟨Z945,Z4945,Z945,Z945⟩,⟨(R Z1815 u100 100),(R Z5360 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2748,(R Z5759 u124 124),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z322 71),Z4107,(R Z7298 u95 95),(R u71 Z322 71)⟩,⟨(R Z1102 u54 54),(R Z5054 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2016 71),(R Z5444 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2917,Z6042,Z2917,Z2917⟩⟩,⟨⟨(R u12 Z497 12),(R Z4324 u100 100),Z7605,(R u12 Z497 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5176 u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2223,(R Z5528 u100 100),Z2223,Z2223⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z6760 u44 44),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4567 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1557,(R (R (R Z5256 u86 86) u100 100) u124 124),Z1557,Z1557⟩,⟨Z2489,Z5646,Z2489,Z2489⟩,⟨Z3534,Z6903,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R (R Z7143 u52 52) u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),Z4965,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1900,Z5381,Z1900,Z1900⟩,⟨Z2825,Z5787,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R Z4195 u86 86),Z7405,(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5077,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z5463,Z2058,Z2058⟩,⟨(R u57 Z2944 57),Z6175,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4364 u124 124),(R Z7663 u44 44),(R u12 Z557 12)⟩,⟨(R Z1393 u95 95),(R Z5203 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5557 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3321,Z6811,Z3321,Z3321⟩⟩,⟨⟨Z798,(R Z4675 u114 114),Z798,Z798⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z5300 u86 86) u114 114),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2550 121),(R (R Z5666 u100 100) u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,Z6940,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R Z7213 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1015,Z4988,Z1015,Z1015⟩,⟨(R (R Z1948 u46 46) u54 54),Z5408,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2855,(R Z5848 u124 124),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4246 u86 86) u124 124),(R Z7475 u44 44),(R u1 Z401 1)⟩,⟨Z1226,Z5102,Z1226,Z1226⟩,⟨(R u121 Z2117 121),Z5493,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2965,(R Z6614 u44 44),Z2965,Z2965⟩⟩,⟨⟨Z652,(R Z4461 u124 124),(R Z7770 u95 95),Z652⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5221 u86 86),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2407,(R Z5587 u100 100),Z2407,Z2407⟩,⟨Z3382,(R (R Z6852 u44 44) u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),(R Z4722 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5322,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R (R Z5695 u100 100) u114 114),Z2645,Z2645⟩,⟨Z3658,(R Z6969 u52 52),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39439 ok39439)
