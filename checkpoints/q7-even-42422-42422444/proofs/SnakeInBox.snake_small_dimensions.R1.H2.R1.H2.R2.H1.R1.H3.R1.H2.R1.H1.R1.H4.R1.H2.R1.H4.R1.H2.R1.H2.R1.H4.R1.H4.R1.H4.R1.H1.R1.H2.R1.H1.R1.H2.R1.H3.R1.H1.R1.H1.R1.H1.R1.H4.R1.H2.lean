import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s21709 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7527136367765052981292) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 1117024657037197402) (lf 7449468971) (lf 7449468971)) (node (lf 696349) (lf 7969930263337716285448) (lf 696349) (lf 696349)) (lf 3309935)) (node (node (lf 5435957261) (lf 1035926877187555380) (lf 5435957261) (lf 5435957261)) (node (lf 8523358271) (lf 1103496267310956556) (lf 8523358271) (lf 8523358271)) (node (lf 66527500755045) (lf 7969930278730879074340) (lf 66527500755045) (lf 66527500755045)) (lf 1008911876090232843)) (node (node (lf 12483526811) (lf 918839885556187200) (lf 12483526811) (lf 12483526811)) (node (lf 5973254153) (lf 1130494776941264932) (lf 5973254153) (lf 5973254153)) (lf 2056439) (lf 8855274910680699322396)) (node (node (lf 8412526037914533249156) (lf 9150621000632472748108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134467) (lf 138001863475268) (lf 14430134467) (lf 14430134467)) (lf 3227927) (lf 9150395800859894513704))) (node (node (node (lf 1409359877) (lf 8855392013067104190508) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607913) (lf 9150666049822886068324) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287299617) (lf 8191120057635816423436) (lf 53332287299617) (lf 53332287299617)) (lf 3506553)) (node (node (lf 12013723795) (lf 8855473082258443518004) (lf 12013723795) (lf 12013723795)) (node (lf 1581232) (lf 137998642249748) (lf 1581232) (lf 1581232)) (node (lf 7584161833) (lf 882802290967740464) (lf 7584161833) (lf 7584161833)) (lf 136347495645195)) (node (node (lf 6375612447) (lf 1008911876090445888) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 1130500274633703462) (lf 44535388921925) (lf 44535388921925)) (lf 8121147495) (lf 918820093004709916)) (node (node (lf 3288670245) (lf 8412724220483030745172) (lf 3288670245) (lf 3288670245)) (node (lf 119311441748167) (lf 138002266128458) (lf 119311441748167) (lf 119311441748167)) (lf 3391789) (lf 8855301938875533361192))) (node (node (node (lf 13221666949) (lf 7527136372163099492404) (lf 13221666949) (lf 13221666949)) (node (lf 3557072917) (lf 1130496974085505032) (lf 3557072917) (lf 3557072917)) (node (lf 1876069) (lf 7010456384819777716246) (lf 1876069) (lf 1876069)) (lf 1116978477548142603)) (node (node (lf 10537312389) (lf 918836584605384762) (lf 10537312389) (lf 10537312389)) (node (lf 117111747289283) (lf 134700241584150) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929895) (lf 8781650085962545086532) (lf 62129856929895) (lf 62129856929895)) (lf 1117024657037197323)) (node (node (lf 11208532131) (lf 1026926276613275712) (lf 11208532131) (lf 11208532131)) (node (lf 1062962225558880396) (lf 1103489672254357546) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712106200) (lf 8486511165991677591580)) (node (node (lf 90067113590792198824411146) (lf 1008923970718351446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526963769431) (lf 138004682096744) (lf 66526963769431) (lf 66526963769431)) (lf 3522875) (lf 963862685274521640))) (node (node (node (lf 42334217805837) (lf 918833288486420532) (lf 42334217805837) (lf 42334217805837)) (node (lf 991273) (lf 1130484879725854732) (lf 991273) (lf 991273)) (node (lf 57731273252903) (lf 972862188887408666) (lf 57731273252903) (lf 57731273252903)) (lf 864790088797028363)) (node (node (lf 14563860617) (lf 9150593969139103825978) (lf 14563860617) (lf 14563860617)) (node (lf 15503909063) (lf 134701180551200) (lf 15503909063) (lf 15503909063)) (node (lf 132507191877809) (lf 1071975465952804952) (lf 132507191877809) (lf 132507191877809)) (lf 9150359765465805717532)) (node (node (lf 99517413499043) (lf 1008918473160212556) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192781) (lf 1130525564072607792) (lf 62128917192781) (lf 62128917192781)) (lf 3482023) (lf 1116978477951549468)) (node (node (lf 97318390292621) (lf 123152416637018) (lf 97318390292621) (lf 97318390292621)) (node (lf 1117015867454570708) (lf 7305676339897124077576) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3375461) (lf 1026913082473742376)))) (node (node (node (node (lf 286739) (lf 8412580083304722071596) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 9150612004428334268512) (lf 1450033) (lf 1450033)) (node (lf 53332690034775) (lf 8781650052977196253192) (lf 53332690034775) (lf 53332690034775)) (lf 3457393)) (node (node (lf 3288604689) (lf 98964502954036) (lf 3288604689) (lf 3288604689)) (node (lf 12886466746) (lf 134699570495500) (lf 12886466746) (lf 12886466746)) (node (lf 7584161895) (lf 792724800862027814) (lf 7584161895) (lf 7584161895)) (lf 1116998268757737483)) (node (node (lf 18143888236565) (lf 8412670166292385923136) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047094281) (lf 1103489671851704356) (lf 7047094281) (lf 7047094281)) (lf 2056419) (lf 7896071240443822080028)) (node (node (lf 6912548903) (lf 1117004866230616140) (lf 6912548903) (lf 6912548903)) (node (lf 5704818709) (lf 1130517868967493702) (lf 5704818709) (lf 5704818709)) (lf 3244315) (lf 8264979106917989695528))) (node (node (node (lf 2483134469) (lf 9150548925446248644652) (lf 2483134469) (lf 2483134469)) (node (lf 131954281685164) (lf 1117024657037197418) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101313232) (lf 7674737324360576057356) (lf 15101313232) (lf 15101313232)) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 9150666023434607001652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 1103472078725873686) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 8191264200311683235902) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1117015860944044043)) (node (node (lf 4228112407) (lf 1080969471202115648) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 1103490771497566246) (lf 42336231399437) (lf 42336231399437)) (lf 8523800663) (lf 8265096193911231774748)) (node (node (lf 57727649128457) (lf 9150593983432754987092) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311441649815) (lf 134704133898320) (lf 119311441649815) (lf 119311441649815)) (lf 3178801) (lf 918826689000734760))) (node (node (node (lf 319495) (lf 8265006135112823734324) (lf 319495) (lf 319495)) (node (lf 134152566751380) (lf 1130511267736879112) (lf 134152566751380) (lf 134152566751380)) (node (lf 13134550210374361710628) (lf 891795196571336726) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 1026913080728420363)) (node (node (lf 14295408773) (lf 954865381624414266) (lf 14295408773) (lf 14295408773)) (node (lf 117111747289221) (lf 1130493676758532122) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503584177088541540398) (lf 936857581124190278) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 7084306414808068325404)) (node (node (lf 11476983971) (lf 105561572851776) (lf 11476983971) (lf 11476983971)) (node (lf 1827025) (lf 1130517867088445482) (lf 1827025) (lf 1827025)) (lf 16779215084) (lf 1008892086894460956)) (node (node (lf 102266125508770) (lf 1117010363385856086) (lf 102266125508770) (lf 102266125508770)) (node (lf 8120901717) (lf 630578721601978376) (lf 8120901717) (lf 8120901717)) (lf 3490121) (lf 1026913080728829992))) (node (node (node (lf 95118293049477) (lf 954862084163272756) (lf 95118293049477) (lf 95118293049477)) (node (lf 1531963) (lf 134699569905676) (lf 1531963) (lf 1531963)) (node (lf 108203214755541699262988326) (lf 999903577189629984) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1080962874132037643)) (node (node (lf 14496743572) (lf 1035930177333149754) (lf 14496743572) (lf 14496743572)) (node (lf 7047012421) (lf 134701985955872) (lf 7047012421) (lf 7047012421)) (lf 1085498367919390896) (lf 810733700873879580)) (node (node (lf 95119098552453) (lf 1117004865827717196) (lf 95119098552453) (lf 95119098552453)) (node (lf 15101206733) (lf 1130514569895690302) (lf 15101206733) (lf 15101206733)) (lf 3178765) (lf 8412490009113151242280)) (node (node (lf 130304007577741) (lf 1035953265466703962) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586635) (lf 7305793433487435923464) (lf 6107586635) (lf 6107586635)) (lf 3539301) (lf 92367433318440)))) (node (node (node (node (lf 1204357) (lf 918828888023990316) (lf 1204357) (lf 1204357)) (node (lf 62126769446953) (lf 1117015860944126048) (lf 62126769446953) (lf 62126769446953)) (node (lf 12913153249393756520478) (lf 7010456379322219577356) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3424627)) (node (node (lf 1543675923) (lf 8855446060660679245876) (lf 1543675923) (lf 1543675923)) (node (lf 4362592305) (lf 1130496974890811412) (lf 4362592305) (lf 4362592305)) (node (lf 66528037642341) (lf 1071947978162110502) (lf 66528037642341) (lf 66528037642341)) (lf 1035940071326973963)) (node (node (lf 86322065875085) (lf 9150539929242110165056) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 1103496268921569316) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 8486367050803601473564)) (node (node (lf 126455112851618) (lf 963886876946251860) (lf 126455112851618) (lf 126455112851618)) (node (lf 1098997070630109332) (lf 138001997692998) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3211553) (lf 7527136365566029725736))) (node (node (node (lf 9463472261) (lf 8486529189186280128556) (lf 9463472261) (lf 9463472261)) (node (lf 3959857203) (lf 1130480481410842632) (lf 3959857203) (lf 3959857203)) (node (lf 6913040483) (lf 8191120062033862934548) (lf 6913040483) (lf 6913040483)) (lf 3473791)) (node (node (lf 10182836931262867980292) (lf 7896071256936496496698) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 14161600707) (lf 1130496975025029142) (lf 14161600707) (lf 14161600707)) (node (lf 16175177957) (lf 7674737355146901635140) (lf 16175177957) (lf 16175177957)) (lf 1117018059967332363)) (node (node (lf 10625612834976808796176) (lf 8486511185782886891584) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114912724082829) (lf 1130517866820010022) (lf 114912724082829) (lf 114912724082829)) (lf 16712130791) (lf 8265105201110486532124)) (node (node (lf 97318121808009) (lf 9150611997831264501844) (lf 97318121808009) (lf 97318121808009)) (node (lf 9076798002144061571222) (lf 1130525566756962392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391797) (lf 7896161319033439420456))) (node (node (node (lf 9740061023700435124228) (lf 8855301945472603127860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 516119) (lf 1130514566271811592) (lf 516119) (lf 516119)) (node (lf 1099008066820260036) (lf 855768595756744730) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 810742494416699403)) (node (node (lf 117110136348821) (lf 8265105217603160948794) (lf 117110136348821) (lf 117110136348821)) (node (lf 954875284410613892) (lf 1130507970409906202) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856913489) (lf 7969930299621600002122) (lf 62129856913489) (lf 62129856913489)) (lf 8412471988117571960860)) (node (node (lf 15235113123) (lf 8265096220299510841420) (lf 15235113123) (lf 15235113123)) (node (lf 1958091) (lf 134701583761450) (lf 1958091) (lf 1958091)) (lf 1720444884563509310) (lf 1026906485403975708)) (node (node (lf 26941055131661) (lf 8855446079352376918102) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384981) (lf 891787497707929608) (lf 14564384981) (lf 14564384981)) (lf 3178833) (lf 92367433187368))) (node (node (node (lf 112160656171140) (lf 963869282344288308) (lf 112160656171140) (lf 112160656171140)) (node (lf 1414164371814563866) (lf 1130494775330652172) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135805189808295) (lf 108858631045152) (lf 135805189808295) (lf 135805189808295)) (lf 918836583665713163)) (node (node (lf 50031738724379) (lf 1080966173606936634) (lf 50031738724379) (lf 50031738724379)) (node (lf 5436399625) (lf 138001997414432) (lf 5436399625) (lf 5436399625)) (lf 974899) (lf 8855247889082935050268)) (node (node (lf 125905424130181) (lf 1008918473831350348) (lf 125905424130181) (lf 125905424130181)) (node (lf 131956429430988) (lf 138001460822078) (lf 131956429430988) (lf 131956429430988)) (lf 3293453) (lf 7822230227550390878248)) (node (node (lf 1062944631225090188) (lf 125352782102618) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 794715) (lf 882780300735184904) (lf 794715) (lf 794715)) (lf 3457383) (lf 7822230229749414133804)))) (node (node (node (node (lf 1597587) (lf 8855355984270085161004) (lf 1597587) (lf 1597587)) (node (lf 91882494649641645491159056) (lf 1117015861346893920) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15034212566) (lf 7453232280287582666764) (lf 15034212566) (lf 15034212566)) (lf 3408249)) (node (node (lf 10403094675) (lf 8855464075059188760628) (lf 10403094675) (lf 10403094675)) (node (lf 12953567408) (lf 1130514567077117972) (lf 12953567408) (lf 12953567408)) (node (lf 66527500738601) (lf 891806191687614506) (lf 66527500738601) (lf 66527500738601)) (lf 117656200593419)) (node (node (lf 10537304204) (lf 8412679173491640680512) (lf 10537304204) (lf 10537304204)) (node (lf 12175328519691929477130) (lf 1130525563267301412) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 2007269) (lf 918820091930968092)) (node (node (lf 22542605918217) (lf 116555346821204) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 1103500669518282826) (lf 1761367) (lf 1761367)) (lf 3309863) (lf 8265006128515753967656))) (node (node (node (lf 10000375941) (lf 837768492777685044) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 1103472077786349576) (lf 12148170899) (lf 12148170899)) (node (lf 15369789635) (lf 8191291198819703324692) (lf 15369789635) (lf 15369789635)) (lf 810733698323546123)) (node (node (lf 14295408787) (lf 864793390150582330) (lf 14295408787) (lf 14295408787)) (node (lf 6778560579) (lf 1130512368188047382) (lf 6778560579) (lf 6778560579)) (node (lf 15906676909) (lf 7969930296323065118788) (lf 15906676909) (lf 15906676909)) (lf 1117019159478976523)) (node (node (lf 1335331) (lf 8486529200181396406336) (lf 1335331) (lf 1335331)) (node (lf 130305886822541) (lf 1103512761730449446) (lf 130305886822541) (lf 130305886822541)) (lf 2039929) (lf 85769021243420)) (node (node (lf 96768365985928) (lf 1117009263874359380) (lf 96768365985928) (lf 96768365985928)) (node (lf 1777753) (lf 134705073422430) (lf 1777753) (lf 1777753)) (lf 3359035) (lf 954855487093506088))) (node (node (node (lf 221195) (lf 918833286070501428) (lf 221195) (lf 221195)) (node (lf 434217) (lf 134699302060040) (lf 434217) (lf 434217)) (node (lf 1099008066820014244) (lf 8781415875692177211418) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1035922479140667403)) (node (node (lf 10256777031044682629126) (lf 102261695660090) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1630279) (lf 1103500666297057306) (lf 1630279) (lf 1630279)) (node (lf 1657386792662138960) (lf 972891875701358672) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 8264916049926136627228)) (node (node (lf 55528894308389) (lf 9150539935839179931724) (lf 55528894308389) (lf 55528894308389)) (node (lf 1071978771065159878) (lf 1130512369932877872) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3227907) (lf 1080949679992946716)) (node (node (lf 11068262641749675245580) (lf 1080981566769725526) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136904298930389) (lf 738665112659066888) (lf 136904298930389) (lf 136904298930389)) (lf 3178845) (lf 8486529186987256873000))) (node (node (node (lf 253969) (lf 9150548929844295155764) (lf 253969) (lf 253969)) (node (lf 1126002723126591642) (lf 1103489670241091596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1108012517094375590) (lf 7010528450110397169700) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1080966172666970123)) (node (node (lf 85232590957989897477251082) (lf 8265060184905422045248) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5973352517) (lf 138003608223776) (lf 5973352517) (lf 5973352517)) (lf 2056437) (lf 7527109337371195686940)) (node (node (lf 125906229436549) (lf 8486529206778466173004) (lf 125906229436549) (lf 125906229436549)) (node (lf 6107619411) (lf 1103492972534120516) (lf 6107619411) (lf 6107619411)) (lf 3260687) (lf 8412526037910170271784)) (node (node (lf 4228259887) (lf 126452293746778) (lf 4228259887) (lf 4228259887)) (node (lf 794709) (lf 891787499989942280) (lf 794709) (lf 794709)) (lf 3441003) (lf 7084387488397454164012))))) (node (node (node (node (node (lf 286725) (lf 7822284272944942678060) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 131949851967578) (lf 4228243495) (lf 4228243495)) (node (lf 630813) (lf 936823496263729160) (lf 630813) (lf 630813)) (lf 3375473)) (node (node (lf 2214731785) (lf 98963160776756) (lf 2214731785) (lf 2214731785)) (node (lf 8523341883) (lf 1130517865075179532) (lf 8523341883) (lf 8523341883)) (node (lf 7047274597) (lf 8191291207615796346916) (lf 7047274597) (lf 7047274597)) (lf 1035933474257109003)) (node (node (lf 102265051635858) (lf 7896161332227578953792) (lf 102265051635858) (lf 102265051635858)) (node (lf 7046995977) (lf 1130496975964553252) (lf 7046995977) (lf 7046995977)) (lf 2023651) (lf 9150422815860589019164)) (node (node (lf 8412526040113556504708) (lf 1035940072937799756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1744981) (lf 1130534361507938372) (lf 1744981) (lf 1744981)) (lf 3277079) (lf 810740300359565352))) (node (node (node (lf 2483101701) (lf 9150539918246993887276) (lf 2483101701) (lf 2483101701)) (node (lf 105564995944616) (lf 1117019159479009382) (lf 105564995944616) (lf 105564995944616)) (node (lf 123710025179345) (lf 882782499758440460) (lf 123710025179345) (lf 123710025179345)) (lf 3187075)) (node (node (lf 14161207443) (lf 9150620987438333214772) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1130534358286712852) (lf 1597507) (lf 1597507)) (node (lf 8121032745) (lf 972874283515314224) (lf 8121032745) (lf 8121032745)) (lf 8456454155)) (node (node (lf 2080595991) (lf 1026926274868363328) (lf 2080595991) (lf 2080595991)) (node (lf 5436448843) (lf 1103486373450989606) (lf 5436448843) (lf 5436448843)) (lf 8121147479) (lf 8855355975473992138780)) (node (node (lf 26940786647049) (lf 8486511196778003169364) (lf 26940786647049) (lf 26940786647049)) (node (lf 122610110881991) (lf 1130534361910591562) (lf 122610110881991) (lf 122610110881991)) (lf 3440941) (lf 9150449844055423057960))) (node (node (node (lf 13221798021) (lf 7822284277342989189172) (lf 13221798021) (lf 13221798021)) (node (lf 1387137825643986964) (lf 1130500272620437512) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 57731139018789) (lf 855766396733489174) (lf 57731139018789) (lf 57731139018789)) (lf 810740295393411083)) (node (node (lf 12147990677) (lf 8486421110491804434490) (lf 12147990677) (lf 12147990677)) (node (lf 125907840311491) (lf 1130534358420930582) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574827) (lf 1071964470836527172) (lf 69826572574827) (lf 69826572574827)) (lf 131949851967499)) (node (node (lf 11476967587) (lf 9150620994035402981440) (lf 11476967587) (lf 11476967587)) (node (lf 1062963875027648652) (lf 1103490771766001706) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2056379) (lf 1008892085552283676)) (node (node (lf 90068884532267569981440010) (lf 1026938369496268886) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120901719) (lf 7231754255613330292744) (lf 8120901719) (lf 8120901719)) (lf 3547567) (lf 963862686348263464))) (node (node (node (lf 80999653353768227677749252) (lf 7896161325630509187124) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8120705077) (lf 1130485979237498892) (lf 8120705077) (lf 8120705077)) (node (lf 61029808136231) (lf 91266444738592) (lf 61029808136231) (lf 61029808136231)) (lf 954862082686615563)) (node (node (lf 14563844233) (lf 1008908579568877626) (lf 14563844233) (lf 14563844233)) (node (lf 126458200121538) (lf 137999715434528) (lf 126458200121538) (lf 126458200121538)) (node (lf 132507057660081) (lf 1071978764487688286) (lf 132507057660081) (lf 132507057660081)) (lf 7084360458003596869660)) (node (node (lf 125905692565667) (lf 1026932871938129996) (lf 125905692565667) (lf 125905692565667)) (node (lf 7584096337) (lf 134701986414640) (lf 7584096337) (lf 7584096337)) (lf 3178761) (lf 7527046293573482151976)) (node (node (lf 95119232770189) (lf 1080987063388209242) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376087635) (lf 7453250292487068925960) (lf 6376087635) (lf 6376087635)) (lf 3391845) (lf 8855473075661373751336)))) (node (node (node (node (lf 548883) (lf 864785693569187884) (lf 548883) (lf 548883)) (node (lf 62125695672361) (lf 1026943868799320160) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825498701915) (lf 1071931485487693832) (lf 69825498701915) (lf 69825498701915)) (lf 3482023)) (node (node (lf 5436088337) (lf 8412724202890844700724) (lf 5436088337) (lf 5436088337)) (node (lf 1573055) (lf 1130534357749841932) (lf 1573055) (lf 1573055)) (node (lf 8121032807) (lf 891803992664358950) (lf 8121032807) (lf 8121032807)) (lf 105561572507659)) (node (node (lf 18143888236557) (lf 8486457142587358347328) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047159817) (lf 1103490771363348516) (lf 7047159817) (lf 7047159817)) (lf 2056403) (lf 864776896402423836)) (node (node (lf 88859811084653856798556166) (lf 963886874530332756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311307530437) (lf 1103500669249847366) (lf 119311307530437) (lf 119311307530437)) (lf 3277083) (lf 8412553059507934543912))) (node (node (node (lf 2483200005) (lf 1008900880974168108) (lf 2483200005) (lf 2483200005)) (node (lf 131954281685160) (lf 136347898544234) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709958062288) (lf 8191264172823892541452) (lf 123709958062288) (lf 123709958062288)) (lf 3383707)) (node (node (lf 1220629) (lf 1116991672091082804) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 1130493676490096662) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 8191327250706466537534) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 123153758814219)) (node (node (lf 6375596055) (lf 1116998268757950528) (lf 6375596055) (lf 6375596055)) (node (lf 5167996941) (lf 1130512369261789222) (lf 5167996941) (lf 5167996941)) (lf 1040503) (lf 8486457122796149047324)) (node (node (lf 97318121824421) (lf 1008922873220038740) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211661586583) (lf 138002668781648) (lf 118211661586583) (lf 118211661586583)) (lf 3211569) (lf 8265060171711282511912))) (node (node (node (lf 581639) (lf 8412580087702768582708) (lf 581639) (lf 581639)) (node (lf 1098977826827436180) (lf 1103490769484300296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1603336999258325028) (lf 936831192845123606) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1035920280117379083)) (node (node (lf 14295670933) (lf 8265096210403906191418) (lf 14295670933) (lf 14295670933)) (node (lf 125907840311429) (lf 1130494776270176282) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194343) (lf 8191327255104513048646) (lf 16175194343) (lf 16175194343)) (lf 7822176177757792567324)) (node (node (lf 12013854883) (lf 9150666030031676768320) (lf 12013854883) (lf 12013854883)) (node (lf 1958097) (lf 1103500667370799146) (lf 1958097) (lf 1958097)) (lf 69826438225983) (lf 8486529180390187106332)) (node (node (lf 12483649698) (lf 117656200626262) (lf 12483649698) (lf 12483649698)) (node (lf 8120967257) (lf 7305586267904576503816) (lf 8120967257) (lf 8120967257)) (lf 3162443) (lf 92366091010088))) (node (node (node (lf 112710479093893) (lf 8855392017465150701620) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638576050203) (lf 137998104789004) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563297027211302) (lf 107759119400992) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 1116991671687872523)) (node (node (lf 14496743560) (lf 1080966172667363386) (lf 14496743560) (lf 14496743560)) (node (lf 4765294601) (lf 138000520839200) (lf 4765294601) (lf 4765294601)) (lf 132507124760752) (lf 8264952078723155656732)) (node (node (lf 125905692598437) (lf 112158642487372) (lf 125905692598437) (lf 125905692598437)) (node (lf 16174948557) (lf 1130517868430622782) (lf 16174948557) (lf 16174948557)) (lf 3195149) (lf 9150359772062875484200)) (node (node (lf 130303739076749) (lf 125351439925338) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107521051) (lf 7453367386077380771848) (lf 6107521051) (lf 6107521051)) (lf 3359079) (lf 9150666016837537234984)))) (node (node (node (node (lf 1335429) (lf 8265060173910305767468) (lf 1335429) (lf 1335429)) (node (lf 91880723694654925561987088) (lf 123153758896224) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12913288357932669026334) (lf 7453178237092054122508) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3473779)) (node (node (lf 1812111379) (lf 9150593965840568942644) (lf 1812111379) (lf 1812111379)) (node (lf 4362592289) (lf 1130507970007253012) (lf 4362592289) (lf 4362592289)) (node (lf 7584161893) (lf 7674701312056231444522) (lf 7584161893) (lf 7584161893)) (lf 1035944469373550603)) (node (node (lf 10537353364) (lf 954868682575216704) (lf 10537353364) (lf 10537353364)) (node (lf 58829979623499) (lf 1130517866685792292) (lf 58829979623499) (lf 58829979623499)) (lf 1728691) (lf 864776897476165660)) (node (node (lf 15436406946) (lf 1008922871206723668) (lf 15436406946) (lf 15436406946)) (node (lf 9002984002601856041108) (lf 1103512763877933126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244321) (lf 7822284270745919422504))) (node (node (node (lf 10000343173) (lf 9150611975841031946284) (lf 10000343173) (lf 10000343173)) (node (lf 483379) (lf 1130485978969063432) (lf 483379) (lf 483379)) (node (lf 7181475939) (lf 7969876226739257507860) (lf 7181475939) (lf 7181475939)) (lf 3506559)) (node (node (lf 10182981046450943836164) (lf 864793389076840506) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15235342531) (lf 1130500273559961622) (lf 15235342531) (lf 15235342531)) (node (lf 16175177933) (lf 7969885260326791331908) (lf 16175177933) (lf 16175177933)) (lf 125352782102539)) (node (node (lf 10625756967207516225564) (lf 1008911876761583680) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 112713566560397) (lf 1130522264866586662) (lf 112713566560397) (lf 112713566560397)) (lf 16712130775) (lf 8855401011470265925660)) (node (node (lf 792726454291169416) (lf 1026937271729553492) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9076770979996205891734) (lf 134704670769240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424565) (lf 954855486019764264))) (node (node (node (lf 11342520453) (lf 9150449850652492824628) (lf 11342520453) (lf 11342520453)) (node (lf 319511) (lf 1103496267042521096) (lf 319511) (lf 319511)) (node (lf 1099008066820260004) (lf 7010528444612839030810) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 837764092583575563)) (node (node (lf 117110136283269) (lf 1008908577555562554) (lf 117110136283269) (lf 117110136283269)) (node (lf 1026932878448541828) (lf 1130512368456482842) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856913457) (lf 972888577166475338) (lf 62129856913457) (lf 62129856913457)) (lf 8855193845887406506012)) (node (node (lf 1351717) (lf 8412670172889455689804) (lf 1351717) (lf 1351717)) (node (lf 1827015) (lf 138000118644778) (lf 1827015) (lf 1827015)) (lf 1720444884026638398) (lf 1035913683316555804)) (node (node (lf 24741897609229) (lf 9150593984532266614870) (lf 24741897609229) (lf 24741897609229)) (node (lf 136904298930391) (lf 936823494652723208) (lf 136904298930391) (lf 136904298930391)) (lf 3408215) (lf 8412724196293774934056))) (node (node (node (lf 112161729912964) (lf 8265105214304626065460) (lf 112161729912964) (lf 112161729912964)) (node (lf 1414162721943142426) (lf 1130496974353940492) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365720846534) (lf 972891874627551264) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 963872580610506763)) (node (node (lf 50031738740763) (lf 1116994970625966138) (lf 50031738740763) (lf 50031738740763)) (node (lf 7047159879) (lf 138002265882656) (lf 7047159879) (lf 7047159879)) (lf 811059) (lf 9150395794262824747036)) (node (node (lf 99517413499013) (lf 8855446073854818779212) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728595) (lf 1130534361105285182) (lf 1728595) (lf 1728595)) (lf 3162383) (lf 7896017203845363302440)) (node (node (lf 1062946280693858444) (lf 126450951569498) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745557) (lf 7453376393276635529224) (lf 745557) (lf 745557)) (lf 3506535) (lf 810742496966901804)))) (node (node (node (node (lf 1597603) (lf 9150503889449974857772) (lf 1597603) (lf 1597603)) (node (lf 106114751766697) (lf 8855473108646722584676) (lf 106114751766697) (lf 106114751766697)) (node (lf 1843297) (lf 7010528436916257636364) (lf 1843297) (lf 1843297)) (lf 3424633)) (node (node (lf 12013707411) (lf 9150611980239078457396) (lf 12013707411) (lf 12013707411)) (node (lf 12953567408) (lf 1130517865612050452) (lf 12953567408) (lf 12953567408)) (node (lf 7047258153) (lf 999892582744703018) (lf 7047258153) (lf 7047258153)) (lf 123151745499147)) (node (node (lf 2214846491) (lf 963875880487796800) (lf 2214846491) (lf 2214846491)) (node (lf 12175328519691862294538) (lf 134701181108260) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2007253) (lf 8265060165114212745244)) (node (node (lf 3288670247) (lf 1080980466318393428) (lf 3288670247) (lf 3288670247)) (node (lf 52232775721031) (lf 1130522267282505802) (lf 52232775721031) (lf 52232775721031)) (lf 3195179) (lf 8412580081105698816040))) (node (node (node (lf 11074117765) (lf 8264979113515059462196) (lf 11074117765) (lf 11074117765)) (node (lf 12550824099) (lf 1130493675550572552) (lf 12550824099) (lf 12550824099)) (node (lf 15369789603) (lf 972858890352525332) (lf 15369789603) (lf 15369789603)) (lf 864776894657298443)) (node (node (lf 99516339626131) (lf 8855301948771138011194) (lf 99516339626131) (lf 99516339626131)) (node (lf 5704884293) (lf 1130514567211335702) (lf 5704884293) (lf 5704884293)) (node (lf 15906480301) (lf 936856481612562500) (lf 15906480301) (lf 15906480301)) (lf 126452293746699)) (node (node (lf 2617548835) (lf 1026926275271098432) (lf 2617548835) (lf 2617548835)) (node (lf 1062963875027697860) (lf 1130534359494672422) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1693419988264484952) (lf 1080949679992815644)) (node (node (lf 1400875) (lf 116556689129556) (lf 1400875) (lf 1400875)) (node (lf 5973401685) (lf 138003608305758) (lf 5973401685) (lf 5973401685)) (lf 3391803) (lf 8855392010868080934952))) (node (node (node (lf 352267) (lf 8265060178308352278580) (lf 352267) (lf 352267)) (node (lf 991285) (lf 137997836943368) (lf 991285) (lf 991285)) (node (lf 1892455) (lf 8191264180520473935898) (lf 1892455) (lf 1892455)) (lf 94565113888779)) (node (node (lf 14429642899) (lf 1080966172667232314) (lf 14429642899) (lf 14429642899)) (node (lf 6912925767) (lf 1130525562596212762) (lf 6912925767) (lf 6912925767)) (node (lf 1657386792662138928) (lf 8781650092559614853200) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 8486276978811053899804)) (node (node (lf 55528894341157) (lf 963882476483821644) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712209) (lf 1130514568956166192) (lf 1712209) (lf 1712209)) (lf 3260675) (lf 1116978477548781596)) (node (node (lf 1351106279510458380) (lf 1117010363788755030) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101272277) (lf 7305658325498614562824) (lf 15101272277) (lf 15101272277)) (lf 3277151) (lf 1026913081131565096))) (node (node (node (lf 9961448981879765155846) (lf 963869284760207412) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1564735) (lf 1103490769752735756) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 7969876235535350530084) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 102263037575179)) (node (node (lf 85232590957989897410068490) (lf 8412634137495366893632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7047094341) (lf 16442523680) (lf 7047094341) (lf 7047094341)) (lf 2007267) (lf 837755298638151708)) (node (node (lf 6641602578041397330052) (lf 9150611993433217990732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430150867) (lf 1103496271069052996) (lf 14430150867) (lf 14430150867)) (lf 3293455) (lf 8486313014205142695976)) (node (node (lf 7449485359) (lf 131948912394330) (lf 7449485359) (lf 7449485359)) (node (lf 794701) (lf 8781541966586139164680) (lf 794701) (lf 794701)) (lf 3457387) (lf 837764094731173932))))) (node (node (node (node (node (lf 548869) (lf 864785692495446060) (lf 548869) (lf 548869)) (node (lf 7449468967) (lf 136347898544218) (lf 7449468967) (lf 7449468967)) (node (lf 12839366270349736509468) (lf 8781587002582412951560) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3408241)) (node (node (lf 3288473609) (lf 1080962874132348980) (lf 3288473609) (lf 3288473609)) (node (lf 69823216705583) (lf 1103500665357533196) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498665) (lf 936838889426518052) (lf 57731273498665) (lf 57731273498665)) (lf 105560230330375)) (node (node (lf 12483518610) (lf 954868680159297600) (lf 12483518610) (lf 12483518610)) (node (lf 7047159889) (lf 1130500274499485732) (lf 7047159889) (lf 7047159889)) (lf 2023635) (lf 7527136358968959959068)) (node (node (lf 8412526040113757855876) (lf 1117004865827848268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973385237) (lf 1130514570432561222) (lf 5973385237) (lf 5973385237)) (lf 3162395) (lf 7822257249148155150376))) (node (node (node (lf 4630585349) (lf 954857687458938924) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564863656) (lf 9150666050922397696102) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709958062288) (lf 8781532961585907662860) (lf 123709958062288) (lf 123709958062288)) (lf 3219847)) (node (node (lf 12013756563) (lf 1080962874132480052) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 1130488178931875862) (lf 4765294659) (lf 4765294659)) (node (lf 61030076801099) (lf 882809987549134910) (lf 61030076801099) (lf 61030076801099)) (lf 1035951066443415563)) (node (node (lf 4228112411) (lf 1035933474257322048) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921869) (lf 1130507971215212582) (lf 44535388921869) (lf 44535388921869)) (lf 991351) (lf 9150503880653881835548)) (node (node (lf 2751766537) (lf 1008922871877861460) (lf 2751766537) (lf 2751766537)) (node (lf 122610110881943) (lf 1103500669920936016) (lf 122610110881943) (lf 122610110881943)) (lf 3457325) (lf 864783495888109608))) (node (node (node (lf 73735) (lf 7896071253637961613364) (lf 73735) (lf 73735)) (node (lf 99517816152213) (lf 1130507969201946632) (lf 99517816152213) (lf 99517816152213)) (node (lf 1603338648727339076) (lf 82470351667222) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 864783491727163403)) (node (node (lf 14295474325) (lf 918836585679126586) (lf 14295474325) (lf 14295474325)) (node (lf 125908377182403) (lf 134700509429786) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574823) (lf 909835983359918150) (lf 69826572574823) (lf 69826572574823)) (lf 136347898544139)) (node (node (lf 12013838499) (lf 1080969471202246720) (lf 12013838499) (lf 12013838499)) (node (lf 1712331) (lf 1130512369530224682) (lf 1712331) (lf 1712331)) (lf 2056429) (lf 8855446047466539712540)) (node (node (lf 11544125602) (lf 117654858448982) (lf 11544125602) (lf 11544125602)) (node (lf 6510288981) (lf 7453115184498247565320) (lf 6510288981) (lf 6510288981)) (lf 3227975) (lf 9150548923247225389096))) (node (node (node (lf 81000833945388945089052676) (lf 954862083089530932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120606761) (lf 1103466580496564236) (lf 8120606761) (lf 8120606761)) (node (lf 108203214782563847118798918) (lf 855777391849848864) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 1026919677798285323)) (node (node (lf 10067542152) (lf 1026922978078392378) (lf 10067542152) (lf 10067542152)) (node (lf 5436399685) (lf 137999849668640) (lf 5436399685) (lf 5436399685)) (lf 132507124990160) (lf 7527082315773431414812)) (node (node (lf 125906229436579) (lf 112157300310092) (lf 125906229436579) (lf 125906229436579)) (node (lf 7583965201) (lf 1130534360165761072) (lf 7583965201) (lf 7583965201)) (lf 3211529) (lf 7822194198753371848744)) (node (node (lf 97318390243469) (lf 1117015860944044122) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376087627) (lf 7674611221371986198536) (lf 6376087627) (lf 6376087627)) (lf 3424613) (lf 9150620980841263448104)))) (node (node (node (node (lf 548899) (lf 864785694911365164) (lf 548899) (lf 548899)) (node (lf 62126769446957) (lf 9150621011627589025888) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825498701911) (lf 6272568601973985820684) (lf 69825498701911) (lf 69825498701911)) (lf 3359091)) (node (node (lf 5436219409) (lf 8486511179185817124916) (lf 5436219409) (lf 5436219409)) (node (lf 1564858) (lf 1130488178797658132) (lf 1564858) (lf 1564858)) (node (lf 66527500754985) (lf 936839988938145830) (lf 66527500754985) (lf 66527500754985)) (lf 112156226453515)) (node (node (lf 15944730714125) (lf 954868681233039424) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101532535098593296452) (lf 1130512369127571492) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 2056371) (lf 8265006121918684200988)) (node (node (lf 127004935774371) (lf 8265105231896812109908) (lf 127004935774371) (lf 127004935774371)) (node (lf 119311307415701) (lf 1130525565549002822) (lf 119311307415701) (lf 119311307415701)) (lf 3293467) (lf 837761896781660200))) (node (node (node (lf 4630683653) (lf 1116987273641672748) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 1117024657439916144) (lf 1466419) (lf 1466419)) (node (lf 15101264080) (lf 8781559983183671934988) (lf 15101264080) (lf 15101264080)) (lf 3408255)) (node (node (lf 46732801187861) (lf 7527136375461634375738) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161584323) (lf 1103473178237517846) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545428901930) (lf 972881980096708670) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035953265466703883)) (node (node (lf 6375858207) (lf 105561572720704) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 1130514568285077542) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 8855392004271011168284)) (node (node (lf 92919941079177) (lf 8486529211176512684116) (lf 92919941079177) (lf 92919941079177)) (node (lf 9076798002144061571270) (lf 1130534362313244752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309873) (lf 8412634124301227360296))) (node (node (node (lf 1122313) (lf 8486367063997741006900) (lf 1122313) (lf 1122313)) (node (lf 134152566636692) (lf 1130512367248523272) (lf 134152566636692) (lf 134152566636692)) (node (lf 1603338648727093284) (lf 972859989864153110) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 92366090600459)) (node (node (lf 99516339626117) (lf 954865384040333370) (lf 99516339626117) (lf 99516339626117)) (node (lf 125908377182341) (lf 1130496975293464602) (lf 125908377182341) (lf 125908377182341)) (node (lf 16108085478) (lf 972886378143219782) (lf 16108085478) (lf 16108085478)) (lf 756690505345335324)) (node (node (lf 15235080355) (lf 1116998269160849472) (lf 15235080355) (lf 15235080355)) (node (lf 1663175) (lf 1130522265135022122) (lf 1663175) (lf 1663175)) (lf 1720444884563640414) (lf 8855464061865049227292)) (node (node (lf 1417261) (lf 8412724221582542372950) (lf 1417261) (lf 1417261)) (node (lf 123709622509781) (lf 7674521149379438624776) (lf 123709622509781) (lf 123709622509781)) (lf 3195211) (lf 1080956277062582312))) (node (node (node (lf 112711552966797) (lf 9150539922645040398388) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414164371814629418) (lf 1103472078054785036) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 127008828350631) (lf 936857579513495584) (lf 127008828350631) (lf 127008828350631)) (lf 98964502642699)) (node (node (lf 14496727176) (lf 1116994970223198266) (lf 14496727176) (lf 14496727176)) (node (lf 5973352519) (lf 138001460477984) (lf 5973352519) (lf 5973352519)) (lf 132506990543024) (lf 8412526031313100505116)) (node (node (lf 99517145063557) (lf 8412724216084984234060) (lf 99517145063557) (lf 99517145063557)) (node (lf 16175079633) (lf 1130522266477199422) (lf 16175079633) (lf 16175079633)) (lf 3244301) (lf 7084360464600666636328)) (node (node (lf 1062946280693907620) (lf 1080989262411497562) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232909840411) (lf 7674728314962298044424) (lf 52232909840411) (lf 52232909840411)) (lf 3408231) (lf 1116985075021316136)))) (node (node (node (node (lf 1597573) (lf 8412634126500250615852) (lf 1597573) (lf 1597573)) (node (lf 91882494582086001678942224) (lf 9150666047623862812768) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12913288357382577635358) (lf 8191048000041778364428) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3252619)) (node (node (lf 1812127763) (lf 1008905281033994292) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 1103489670777962516) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454227497) (lf 8191210146121038413866) (lf 62129454227497) (lf 62129454227497)) (lf 1008923970718318603)) (node (node (lf 10537353356) (lf 963875879414054976) (lf 10537353356) (lf 10537353356)) (node (lf 58829979607107) (lf 1103500666968145956) (lf 58829979607107) (lf 58829979607107)) (lf 9224480056518695862450) (lf 8855301932278463594524)) (node (node (lf 1384489) (lf 1026937269984641108) (lf 1384489) (lf 1384489)) (node (lf 1098995421161226388) (lf 1130534361642156102) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211559) (lf 7896071247040891846696))) (node (node (node (lf 11074084997) (lf 1080958476085968940) (lf 11074084997) (lf 11074084997)) (node (lf 12550840499) (lf 1130488177992351752) (lf 12550840499) (lf 12550840499)) (node (lf 7181492323) (lf 8191264177221939052564) (lf 7181492323) (lf 7181492323)) (lf 3539327)) (node (node (lf 10537312403) (lf 8265006138411358617658) (lf 10537312403) (lf 10537312403)) (node (lf 15235375299) (lf 1103486372377247766) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 891820485338775620) (lf 16175177901) (lf 16175177901)) (lf 126450951569419)) (node (node (lf 10625756967207516225552) (lf 8855446067257749012544) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114912724033677) (lf 1130525563401519142) (lf 114912724033677) (lf 114912724033677)) (lf 16577781975) (lf 9150548916650155622428)) (node (node (lf 96768366002340) (lf 9150621005030519259220) (lf 96768366002340) (lf 96768366002340)) (node (lf 9076798002144061472918) (lf 138003205652568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473717) (lf 8265096200508301541416))) (node (node (node (lf 11275411588) (lf 864790092957876276) (lf 11275411588) (lf 11275411588)) (node (lf 4228177943) (lf 1130517864806744072) (lf 4228177943) (lf 4228177943)) (node (lf 1099004218327990436) (lf 7674611231267590848538) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 94564040146955)) (node (node (lf 7822230220957683957892) (lf 1026922976333479994) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1026937276495052932) (lf 1130514567479771162) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856716849) (lf 999910174930747466) (lf 62129856716849) (lf 62129856716849)) (lf 9150341751067296202780)) (node (node (lf 29140078370853) (lf 8486457149184428113996) (lf 29140078370853) (lf 29140078370853)) (node (lf 1958087) (lf 1130534359763107882) (lf 1958087) (lf 1958087)) (lf 3195139) (lf 8855473069064303984668)) (node (node (lf 26941055082509) (lf 1008923972731666518) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272279) (lf 74773770272776) (lf 15101272279) (lf 15101272279)) (lf 3490135) (lf 8855446054063609479208))) (node (node (node (lf 112161730035853) (lf 8412679166894570913844) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015911211163) (lf 1130500272888872972) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108016365720846502) (lf 114356189265952) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 102260621656075)) (node (node (lf 85231410240267290920763402) (lf 7822338327135587500096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5973270537) (lf 138002668584992) (lf 5973270537) (lf 5973270537)) (lf 1666396739890462770) (lf 810733703289798684)) (node (node (lf 125906229502117) (lf 9150593979034708475980) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839167571) (lf 1103490773510832196) (lf 5839167571) (lf 5839167571)) (lf 3211535) (lf 810740297943646248)) (node (node (lf 3288719403) (lf 1080990361923141722) (lf 3288719403) (lf 3288719403)) (node (lf 745549) (lf 7674737322161552801800) (lf 745549) (lf 745549)) (lf 3359083) (lf 8412526040109193527340)))) (node (node (node (node (lf 106663500726404) (lf 954857685043019820) (lf 106663500726404) (lf 106663500726404)) (node (lf 132503030833321) (lf 9150621013826612281444) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510338129) (lf 7305676342096147333132) (lf 6510338129) (lf 6510338129)) (lf 3449251)) (node (node (lf 14161191059) (lf 1026919679543509044) (lf 14161191059) (lf 14161191059)) (node (lf 1581246) (lf 1103500665894404116) (lf 1581246) (lf 1581246)) (node (lf 8121098345) (lf 7453340386469849055280) (lf 8121098345) (lf 8121098345)) (lf 126450683035659)) (node (node (lf 2214846487) (lf 8855401031261475225664) (lf 2214846487) (lf 2214846487)) (node (lf 13691871426) (lf 1130534359360454692) (lf 13691871426) (lf 13691871426)) (lf 2007221) (lf 8412634117704157593628)) (node (node (lf 26940786663433) (lf 1117009263874228308) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232641372183) (lf 1130525565817438282) (lf 52232641372183) (lf 52232641372183)) (lf 3309867) (lf 8486367057400671240232))) (node (node (node (lf 13221601413) (lf 837768493851426868) (lf 13221601413) (lf 13221601413)) (node (lf 12550824083) (lf 1130494775062216712) (lf 12550824083) (lf 12550824083)) (node (lf 15504007363) (lf 1071938082557460500) (lf 15504007363) (lf 15504007363)) (lf 1035913683047514123)) (node (node (lf 117108525670547) (lf 9150449853951027707962) (lf 117108525670547) (lf 117108525670547)) (node (lf 6778626117) (lf 1130517865746268182) (lf 6778626117) (lf 6778626117)) (node (lf 1080994217999302828) (lf 8191327254005001420868) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 136347495776267)) (node (node (lf 2885984291) (lf 8855464081656258527296) (lf 2885984291) (lf 2885984291)) (node (lf 936861435992506508) (lf 1130500274902138922) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712122612) (lf 1116978477548650524)) (node (node (lf 58827831877675) (lf 9150666041026793046100) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882133) (lf 1130534363252768862) (lf 66526426882133) (lf 66526426882133)) (lf 3440955) (lf 9150539916047970631720))) (node (node (node (lf 614411) (lf 8855355988668131672116) (lf 614411) (lf 614411)) (node (lf 532521) (lf 1103512759717183496) (lf 532521) (lf 532521)) (node (lf 61029942616135) (lf 7969930273233320935450) (lf 61029942616135) (lf 61029942616135)) (lf 1116987273641295883)) (node (node (lf 14362534034) (lf 1116994970223067194) (lf 14362534034) (lf 14362534034)) (node (lf 12027736550504384708614) (lf 137999044902938) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1657386792661942320) (lf 1071971067906293840) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 774704904928591900)) (node (node (lf 99517145063587) (lf 8265105227498765598796) (lf 99517145063587) (lf 99517145063587)) (node (lf 6510223437) (lf 1130517867491098672) (lf 6510223437) (lf 6510223437)) (lf 3285391) (lf 85770363551772)) (node (node (lf 1351104630041640972) (lf 1026943867054456922) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16711885013) (lf 7674593206973476683784) (lf 16711885013) (lf 16711885013)) (lf 3318163) (lf 8855464068462118993960))) (node (node (node (lf 1140957193) (lf 1008905279020679220) (lf 1140957193) (lf 1140957193)) (node (lf 4362592315) (lf 1130512367516958732) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 882795693897973796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 963875879145439243)) (node (node (lf 102814874558611) (lf 918839884214009920) (lf 102814874558611) (lf 102814874558611)) (node (lf 5436383241) (lf 138004682096672) (lf 5436383241) (lf 5436383241)) (lf 2007251) (lf 8264979100320919928860)) (node (node (lf 8412526040113757855906) (lf 1026932873683042380) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14295916739) (lf 1103500669115629636) (lf 14295916739) (lf 14295916739)) (lf 3195157) (lf 810740299017388072)) (node (node (lf 3154468903) (lf 136347495776346) (lf 3154468903) (lf 3154468903)) (node (lf 794653) (lf 7674755336560062316552) (lf 794653) (lf 794653)) (lf 3539307) (lf 837764095804915756))))) (node (node (node (node (node (lf 548871) (lf 8265006130714777223212) (lf 548871) (lf 548871)) (node (lf 7449600047) (lf 1026943867457142880) (lf 7449600047) (lf 7449600047)) (node (lf 1826911) (lf 972852293282758664) (lf 1826911) (lf 1826911)) (lf 3441009)) (node (node (lf 5435957257) (lf 1116991671688183860) (lf 5435957257) (lf 5435957257)) (node (lf 12886466746) (lf 1130525561656688652) (lf 12886466746) (lf 12886466746)) (node (lf 66528037642343) (lf 1071946878650482724) (lf 66528037642343) (lf 66528037642343)) (lf 1080969471201902599)) (node (node (lf 1286173) (lf 8265096213702441074752) (lf 1286173) (lf 1286173)) (node (lf 5973352457) (lf 1130507971080994852) (lf 5973352457) (lf 5973352457)) (lf 2023603) (lf 7822284264148849655836)) (node (node (lf 1368103) (lf 9150666036628746534988) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 1103496271203270726) (lf 48933972254741) (lf 48933972254741)) (lf 3195163) (lf 837761895707918376))) (node (node (node (lf 1409392645) (lf 8412679162496524402732) (lf 1409392645) (lf 1409392645)) (node (lf 131953275011240) (lf 1117019159881777254) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101313240) (lf 7453376395475658784780) (lf 15101313240) (lf 15101313240)) (lf 3416479)) (node (node (lf 14161240211) (lf 1116991671688314932) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 137998775877654) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 7674755366246876266558) (lf 61030076604459) (lf 61030076604459)) (lf 123152416636939)) (node (node (lf 6375596059) (lf 105560230543424) (lf 6375596059) (lf 6375596059)) (node (lf 5167996997) (lf 1103489671985922086) (lf 5167996997) (lf 5167996997)) (lf 8523800679) (lf 954848888949997596)) (node (node (lf 3288670217) (lf 8855446078252865290324) (lf 3288670217) (lf 3288670217)) (node (lf 135804250415303) (lf 1130525566220091472) (lf 135804250415303) (lf 135804250415303)) (lf 3522861) (lf 7822338313941447966760))) (node (node (node (lf 188423) (lf 864790090541957172) (lf 188423) (lf 188423)) (node (lf 134152566751396) (lf 1103489669972656136) (lf 134152566751396) (lf 134152566751396)) (node (lf 1603338648727339044) (lf 7674737329858134196246) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 92365016858635)) (node (node (lf 12147925125) (lf 918836587021303866) (lf 12147925125) (lf 12147925125)) (node (lf 125908377247941) (lf 137999044313114) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324327) (lf 7969930297422576746566) (lf 69826438324327) (lf 69826438324327)) (lf 6641584557038233780252)) (node (node (lf 15235063971) (lf 1116998268758081600) (lf 15235063971) (lf 15235063971)) (node (lf 1712327) (lf 1130514568553513002) (lf 1712327) (lf 1712327)) (lf 2007277) (lf 9150593952646429409308)) (node (node (lf 12483657899) (lf 1080981565830021206) (lf 12483657899) (lf 12483657899)) (node (lf 66526963769429) (lf 7674476113383164837896) (lf 66526963769429) (lf 66526963769429)) (lf 3457353) (lf 1008898681950912552))) (node (node (node (lf 81000834017446539126980612) (lf 8265096207105371308084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120705065) (lf 1130488178260787212) (lf 8120705065) (lf 8120705065)) (node (lf 108203214782563847118798886) (lf 909831583300042784) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1035926877187244043)) (node (node (lf 118757323341960) (lf 1035930175990972474) (lf 118757323341960) (lf 118757323341960)) (node (lf 5973270597) (lf 138000118136864) (lf 5973270597) (lf 5973270597)) (lf 132507124990128) (lf 7822230220953321111580)) (node (node (lf 99517413531813) (lf 1080976068271882316) (lf 99517413531813) (lf 99517413531813)) (node (lf 12396716473473078755344) (lf 1130512370872401982) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3227913) (lf 774711500924616744)) (node (node (lf 130304007577765) (lf 123153758814298) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376087579) (lf 765686710423339016) (lf 6376087579) (lf 6376087579)) (lf 3457381) (lf 1116985074618548264)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822338316140471222316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695672337) (lf 1080987063388291168) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825364451415) (lf 6272586616372495335436) (lf 69825364451415) (lf 69825364451415)) (lf 3391859)) (node (node (lf 1204243) (lf 1008905279691817012) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 137998641659924) (lf 1581121) (lf 1581121)) (node (lf 7047274537) (lf 972868785957175334) (lf 7047274537) (lf 7047274537)) (lf 1008918473160097803)) (node (node (lf 18143888187405) (lf 8855392024062220468288) (lf 18143888187405) (lf 18143888187405)) (node (lf 12101532535098593296392) (lf 1130514568150859812) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 1859795) (lf 8412580074508629049372)) (node (node (lf 11275657378) (lf 9150548947436481200212) (lf 11275657378) (lf 11275657378)) (node (lf 1098997070630109380) (lf 134703462809670) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3178785) (lf 9150422822457658785832))) (node (node (node (lf 4630814725) (lf 9150593961442522431532) (lf 4630814725) (lf 4630814725)) (node (lf 434227) (lf 1103458883646619656) (lf 434227) (lf 434227)) (node (lf 1859683) (lf 8191291194421656813580) (lf 1859683) (lf 1859683)) (lf 3441023)) (node (node (lf 46732801122309) (lf 7822284280641524072506) (lf 46732801122309) (lf 46732801122309)) (node (lf 15235326147) (lf 1130494776001740822) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 8781650082664010203198) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 125351439925259)) (node (node (lf 53330676293661) (lf 8412724209487914467392) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724082885) (lf 1103496269055787046) (lf 114912724082885) (lf 114912724082885)) (lf 974935) (lf 9150539909450900865052)) (node (node (lf 97318121824393) (lf 8855464092651374805076) (lf 97318121824393) (lf 97318121824393)) (node (lf 8191327264458147414166) (lf 1103503968992739416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375413) (lf 9150503887250951602216))) (node (node (node (lf 2751602697) (lf 864790091615698996) (lf 2751602697) (lf 2751602697)) (node (lf 516135) (lf 1103492968507588616) (lf 516135) (lf 516135)) (node (lf 130307497435301) (lf 765696601867157530) (lf 130307497435301) (lf 130307497435301)) (lf 1116985074618007563)) (node (node (lf 117108525670533) (lf 963872580879171642) (lf 117108525670533) (lf 117108525670533)) (node (lf 1026937276964839618) (lf 1130500273828397082) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1974385) (lf 1071965570348154950) (lf 1974385) (lf 1974385)) (lf 8264898035527627112476)) (node (node (lf 12013887651) (lf 954875277229064268) (lf 12013887651) (lf 12013887651)) (node (lf 1827019) (lf 1130525563669954602) (lf 1827019) (lf 1827019)) (lf 1720444884563640382) (lf 9150611967044938924060)) (node (node (lf 26941055131685) (lf 1008923971389489238) (lf 26941055131685) (lf 26941055131685)) (node (lf 136903762043093) (lf 675614717875765256) (lf 136903762043093) (lf 136903762043093)) (lf 3260747) (lf 1116985074618417192))) (node (node (node (lf 94568470126724) (lf 954862085505450036) (lf 94568470126724) (lf 94568470126724)) (node (lf 1414164371814629402) (lf 1130493675819008012) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143297191) (lf 972886377069330464) (lf 131407143297191) (lf 131407143297191)) (lf 864793387331960843)) (node (node (lf 1269787) (lf 102263037968442) (lf 1269787) (lf 1269787)) (node (lf 7047094343) (lf 134703328296992) (lf 7047094343) (lf 7047094343)) (lf 974947) (lf 8486313007608072929308)) (node (node (lf 125906229469349) (lf 8486511192379956658252) (lf 125906229469349) (lf 125906229469349)) (node (lf 132506252353741) (lf 1130525565012131902) (lf 132506252353741) (lf 132506252353741)) (lf 3260685) (lf 7527082322370501181480)) (node (node (lf 1062946280693907596) (lf 1117018059967332442) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12765570287405265141786) (lf 7969876220142187741192) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424615) (lf 7527082324569524437036)))) (node (node (node (node (lf 1335443) (lf 8486421102795223040044) (lf 1335443) (lf 1335443)) (node (lf 91882494649641645491191824) (lf 1080987064327864416) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101321431) (lf 8781343810401557757964) (lf 15101321431) (lf 15101321431)) (lf 3375481)) (node (node (lf 10134659219) (lf 8486529193584326639668) (lf 10134659219) (lf 10134659219)) (node (lf 4362477601) (lf 1130512368053829652) (lf 4362477601) (lf 4362477601)) (node (lf 8121032805) (lf 882798992432857130) (lf 8121032805) (lf 8121032805)) (lf 1035945568885194763)) (node (node (lf 86321998758028) (lf 8265105220901695832128) (lf 86321998758028) (lf 86321998758028)) (node (lf 12175256454401242972170) (lf 1103503965503078436) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2040053) (lf 9150449837458353291292)) (node (node (lf 26940786663461) (lf 1035944469373599828) (lf 26940786663461) (lf 26940786663461)) (node (lf 1098997070629994644) (lf 1130517869235929162) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3227943) (lf 864783493472190504))) (node (node (node (lf 13221568645) (lf 94566456573996) (lf 13221568645) (lf 13221568645)) (node (lf 12148170915) (lf 137997836353544) (lf 12148170915) (lf 12148170915)) (node (lf 15504023779) (lf 7969930269934786052116) (lf 15504023779) (lf 15504023779)) (lf 756690501989793803)) (node (node (lf 12147925139) (lf 8412580091001303466042) (lf 12147925139) (lf 12147925139)) (node (lf 1613893) (lf 1130507970141470742) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 909834883848290372) (lf 15906676941) (lf 15906676941)) (lf 1080990361923141643)) (node (node (lf 10625756967207516209168) (lf 9150593972437638709312) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 130306155323533) (lf 134701315325990) (lf 130306155323533) (lf 130306155323533)) (lf 136356019618006) (lf 1008892084881145884)) (node (node (lf 92919873962120) (lf 1080980466318524500) (lf 92919873962120) (lf 92919873962120)) (node (lf 9076798001593970114710) (lf 1103512765085892696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522869) (lf 8412670153098246389800))) (node (node (node (lf 106507) (lf 7822338320538517733428) (lf 106507) (lf 106507)) (node (lf 532533) (lf 1130525561388253192) (lf 532533) (lf 532533)) (node (lf 9003074083391570215076) (lf 8191120065332397817882) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1008900880973791243)) (node (node (lf 1237015) (lf 1035930175722438714) (lf 1237015) (lf 1237015)) (node (lf 1026937276964839556) (lf 1130517866014703642) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454063665) (lf 8191327260602071187536) (lf 62129454063665) (lf 62129454063665)) (lf 7084324429206577840156)) (node (node (lf 55528357437477) (lf 8855392030659290234956) (lf 55528357437477) (lf 55528357437477)) (node (lf 1958111) (lf 1130507971886301232) (lf 1958111) (lf 1958111)) (lf 3219847) (lf 9150620974244193681436)) (node (node (lf 1351106279510458404) (lf 1035945570495938646) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16711885015) (lf 7305649318299359805448) (lf 16711885015) (lf 16711885015)) (lf 3391835) (lf 9150593959243499175976))) (node (node (node (lf 918828892453707908) (lf 8855401024664405458996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1126004372998078634) (lf 1130507969470382092) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1071983720075411622) (lf 118754235842592) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1008908577555300359)) (node (node (lf 85232590831888008332066826) (lf 918839883140268096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7047012361) (lf 134704670638112) (lf 7047012361) (lf 7047012361)) (lf 2023669) (lf 7084387479601361141788)) (node (node (lf 125905692565637) (lf 1008918475173527628) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 1130512371275055172) (lf 6107603027) (lf 6107603027)) (lf 3244303) (lf 8264952085320225423400)) (node (node (lf 3288719399) (lf 1117019159478976602) (lf 3288719399) (lf 3288719399)) (node (lf 745501) (lf 7969885227341442498568) (lf 745501) (lf 745501)) (lf 3391851) (lf 9150395803058917769260)))) (node (node (node (node (lf 872488965) (lf 8265096202707324796972) (lf 872488965) (lf 872488965)) (node (lf 132504104607917) (lf 1117018059967381604) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332689952801) (lf 7453250294686092181516) (lf 53332689952801) (lf 53332689952801)) (lf 3473785)) (node (node (lf 10403111059) (lf 1035926877456089140) (lf 10403111059) (lf 10403111059)) (node (lf 12953567408) (lf 134700107366420) (lf 12953567408) (lf 12953567408)) (node (lf 66528037642281) (lf 7969876242132420296752) (lf 66528037642281) (lf 66528037642281)) (lf 7114276871)) (node (node (lf 4228128799) (lf 9150548936441364922432) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 1130496976098770982) (lf 1679437) (lf 1679437)) (lf 8523817079) (lf 8486421093999130017820)) (node (node (lf 2751782921) (lf 116556688998484) (lf 2751782921) (lf 2751782921)) (node (lf 103367511432038939215151174) (lf 134703731245130) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375405) (lf 864783494545932328))) (node (node (node (lf 11074183301) (lf 9150422829054728552500) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 1103475376321282056) (lf 1482805) (lf 1482805)) (node (lf 15504007331) (lf 693636808134836246) (lf 15504007331) (lf 15504007331)) (lf 1116978477548142599)) (node (node (lf 117110136283283) (lf 864793391492759610) (lf 117110136283283) (lf 117110136283283)) (node (lf 6778691653) (lf 1130525562327777302) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 972885278631592004) (lf 1957999) (lf 1957999)) (lf 8456585227)) (node (node (lf 2886000675) (lf 9150611986836148224064) (lf 2886000675) (lf 2886000675)) (node (lf 1062963875027697804) (lf 1130507971483648042) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 136905708437720) (lf 8412724189696705167388)) (node (node (lf 58827831894059) (lf 1117009264277127252) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510288983) (lf 134706147213416) (lf 6510288983) (lf 6510288983)) (lf 3473723) (lf 954855488435683368))) (node (node (node (lf 1155085) (lf 9150503893848021368884) (lf 1155085) (lf 1155085)) (node (lf 991297) (lf 1130534357481406472) (lf 991297) (lf 991297)) (node (lf 61029942616103) (lf 8191291202118238208026) (lf 61029942616103) (lf 61029942616103)) (lf 94566456066059)) (node (node (lf 10134659209) (lf 102263037837370) (lf 10134659209) (lf 10134659209)) (node (lf 127008023044291) (lf 1130534358689366042) (lf 127008023044291) (lf 127008023044291)) (node (lf 1657386792259289136) (lf 999917871512141912) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 8855211860285916020764)) (node (node (lf 125905424130211) (lf 9150548943038434689100) (lf 125905424130211) (lf 125905424130211)) (node (lf 7583965261) (lf 1103500667773452336) (lf 7583965261) (lf 7583965261)) (lf 3318163) (lf 9150666010240467468316)) (node (node (lf 97318390292645) (lf 1035951066443415642) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711950553) (lf 747672311913824264) (lf 16711950553) (lf 16711950553)) (lf 3514795) (lf 9150611973642008690728))) (node (node (node (lf 2214731789) (lf 1026919677798596660) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956091) (lf 1130514566540247052) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454243941) (lf 891802893152731172) (lf 62129454243941) (lf 62129454243941)) (lf 105559156588555)) (node (node (lf 10470252690) (lf 9150503900445091135552) (lf 10470252690) (lf 10470252690)) (node (lf 7047159877) (lf 1103473179177041956) (lf 7047159877) (lf 7047159877)) (lf 2007219) (lf 837755299711893532)) (node (node (lf 8412490009117514285188) (lf 8855473095452583051340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295916691) (lf 134703328591940) (lf 14295916691) (lf 14295916691)) (lf 3227925) (lf 8855247895680004816936)) (node (node (lf 4228243499) (lf 8456585306) (lf 4228243499) (lf 4228243499)) (node (lf 696397) (lf 909801898499457032) (lf 696397) (lf 696397)) (lf 3285391) (lf 837764097147093036))))))
set_option maxRecDepth 524288 in
private def p21709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36d659d820316e536ce1758b829acb35945ce4db1852a24b26d7cb3f168e152c1f689f89b5b0bc45b34dab894e23622ccc5990315067e0cf818a8c1f189c30784f49b5304fc13581cd0381369e2a1827d0502237a6d2c543125a0a0c4594da3808a066401180509b432d546c28b1c8d2b1404285805b00ba2b9c5a38d87069a0d141ce83b708522d2420f86949b3f07fc0fa8b569b3b129c5ce4d9b840e2d526ccc295043135161288b68826b01ec6a28134907b20f445c459d8bba1672582c543160a155c59e4d979b2e2b7a6c2c1431b09365e1358b549b2b050c0f74d938a8607840e34d918e9601ea6c6cb3d04d62d5a6c2c54303be07226c1cd83026134962b3856c9a0309ac0e04acf80b60702476cd3501320462453c34709c920de31685bb8c4e16ea3f4c03300a915c62ce85dd0ae11f0e27c850d049102c6058883d106e040e13d829c8163150c6c7828715a213e428685430162092405b80c3020502c605884f90a02098412c88a68f1b0fc444745d78c4e175a30dc61d0c3515465688d4d156d02c62a180b10f1a1fa42a8827b04fe1f0a2a8cd4f0aa11ff61ea84268aa302c42a887c3853a1e7a2a8c54301621e343f48d2b0fd21f2c27c85010b82170c31a8d2304be103c3f38d250f8502c605882470ffa15446a688ed156e2bb408e804716ae150c0828017159e2cfc0fa805b0b592b3e2a181ca91db23b441ec28f107a3612476c29b106f150c41e88b88aa3091c3fe829b048e2b3c3fe8ad10a8615443fe883d15a11ff62e782478162353c3fe824715a220dc10d883c906f091c56887fd050620da41ec27d05062522123cd4d053a1ff441e821d106e202c13f8246907b14043fe84f90a12151441e894512920a0c55b8253164a06ac29e845316e2251c248893a907b1ff413e8247956e13e4286850104a6095c12f8b250356091c45347fd89f214342a18d010ffa086c45c8d3311da35341408ab704a6095c592883d0356091a476cd8515a102c66a780b111d936161408d0091db13e42808543053a22e412f853d11d9154614888b8820314a42068550816304046c68d851b1e02c26c2cd4f0afb35342b2c253156d02c66a68d4f156e011c0e684f90a02150c5928d91160e06b40a081ab148a072429e8b571b122cfc04281d100a229dc2b28d850c4a2a4c2be80910162095c12d89469b2335346a781cd0a86071c59f81cf03a62d5c53b81af1b0a0392453c53d114d363e6a7829c9b1b04042a1828d15a1362e1278aca820309ec141827d053a2522058c5431b0a2a4c0588107020136162a18d849b13150c00f802114ee2a4c6c2c0990222040a695c233050609ba314c62b0c5234aa67fcacd094e2b52547ccff14692a3604c8d3494c32a3c5468a610212299a546c10f02162a32547ca8f158e04345354a6f9b0a29bc5394d87968e0d345a24d8583aa07445814d838b26159e30a85669b0329441a68a4c9a7f01240ce8d3e8b7318ac2dc4a6f839e29ba6a3cb2d08c62e122b5c6250ad508566a382149aff33cc2f04d7d97120d4c5d34d7b888e355627a8d550bc135e66ac86ee9aef130c4fc474b8ae6188c2b446ef806201ba36dc6db0dde056c3a54d75806200cc08b4b4d85da03845a64d738092012c5954d71827e062a6b7c08b15d535b6153839d05b935ae00b81ca9ad3142428084749acf2d6c1a68b589acb0d345c64217811a085a2d5c6250b5516b604482971a91157e14b8af8842f01ec26a857b042e157c2d64d6380b2016c566458b8bfe162a6b0c5431abf05240e54d5d843601526adc195031d34fe01080508b9f150c69f455d83e6155e0a181ca800f03dc2c3858b0aae15742ba85cf00f6001c18b4d459a8a163a6acc0df0225355e01880549aab18ac3064d538c5a17de31385f69aa3022c0984d4f8a860a322ccc59900f6157c2bd4d4d8a86352a0c2c543038d05f60be80130309352e04f81049a93084c6a3c07b0b52351631185729a87041c084810b15462a2c01c806e9a832e541a68ba29a2305040c746099a22153a2b0c5610c1134fe15082889a7b147c2a78cf599ea14ea69dc015003605ea69cc03700a934de0b78c729a6b150c082453f8a0213e429f4d338a860a22698c51b079e14fa0a6c14b029a1452697c3dd1a3134b628d85489a57147c2a845b18c4e16c2694c1470039349e29985171a4b0f5c29f4d238a561542690c0c30a2e08d41244d1f818a044a68ec51b06f60f4406283908feb096c3fa4d1b8a3608d406582489a33145c29f46118c2213d268bc5170a6214f22d9c61d0b65345628484fb0a91344e25b82c70675344626c86290c56180a687c2791a1b050c0e24c738a3a091a637cd0d18de0bbc6394d0d860a0bcc6364bf79a1a30041778bf69a1b342c60182f317e909e62a182789a170c141768bf88b0717fc2c14d09846a091a0a3c145028e1452683c533083134161ab84e49a07140c28783b0848b006415682af01aa091428a45418a2e1502680c54311dd0ed60d88054875f0ed428283ae99ff29441f68a5699fb05e40b2801c99f7142c27e854899f318642f1c6270bc533de25d854899eb185c679c62b0c5133c61be837f003933be119827d04d933b60a4819299cb0efc1ae8ce499d70f0c1e589168f2b097c130879507821e62674c91f077e24da673c35f06c625d2672c2db0619) (ReplayFast.packedGroup 6 0xb7418c8dcb00f615d431285cd14fa0c640028d6107ce01645bb8bb106920d3c6f8831b172d0c661ab834b174d0b7653e80051ac20f9c02c80450632372c03d85750c4a173416e8b3f08272dac5b9834506362da216ec059008a01ec2ba86250b9a161c53e83e70a86104c13588df01f603e42a5800b175a0d1416e88e8882715e42ff85db0aea18942e68a7d000a35841f380591bc62d242a5834508262d1c15383fb062d0c6602c835106962e5c5b58b49054e07fc135807b0aea18942c385cd063136ae2a18b8d169e2ef41a6826b1b562e725d8c3e700b22ef45a78ddd06362e7253ec543051a29f218dc2a7063527164ff89e1081a27125c1c54311be234c20688ce94fb0bc453e812505460d4c5b34a7d85e200146b08a7d1b960f9c02c804500f615d431285cd17062cfc5b38b73069a2ec45b44b83800a358453e8dcb00b2011403d85790bfe176c178835b07ce15142a18b831b4636a413588d911be130c27288da9b53379c5a74da39ac2150c2a588df082609ac20f8ae69a8704946ff4b779ac237945a74a7d800a35841f38059008a0d5c1a8835505460bc45b38b45170a09ac0ff807b0aea18942c3859b0b9a29f2151c125024e2dba0dfc35b083e10a40df42859b822bb20dfc54311a6279c4f081bf050a2cfa002c543051a00141518b6b068e36ea151c00505460f9c28485010a860d241a98357069e37c46fe8b31172e11f423189f311ae27e4253827f098637a449289f5043e071a586cd4301f10a8e092800507ce01640228543054636d403d85730c46158c5bb8b0d068e2e9c5988bad0a96237c1358b491b0a368c5894b77824a0164022807b0af217fc2ed83e70a12140416c847d16ee2cd459d854b1c0a0b6c4fc4b7787ce150c5bb846311ae0a0c4fc4b77824a0164022807b0aea18942e6859b0b0e0f9c5de8bad1bc60d14474826b14fb070c18cc0f905bb100c18b42a3824a00141f38059008a0d441a58355172e2e9c5988b89054e080c03d85750aee189430a85870b8a00346b682dd157a067e1cc8dc6801b11845d54005800a00341a98dac800b00341a983571b6a00141788b2a800b0164092804500f615d431285cd0b3615cc3118569069e0d4c1f3854305e237cc5c28b7706320c5c253800514f9003617883e700b201140068b6f16ce049c1a6835516d236d45b9807b0ae615d431186250ad217340cf800505462cfc5d8c4a706460c62151c5431b26071c53b81cd064a019a0cfc31b062e2cfc1928d9314ed003617883e700b201142a181251b5236d403d85750af218942ff85cd0bb62c341a68b83001a067c135831b11be152c5ce419f86b615140cf854b08260d7418b896b1b0e364c19f419f973a2d3c18b8d93064a2a1a006c2f1008a0f9c6d48059024a36d403d8b83161a15d431285870af217fc2ed8e09060e15dc30a8597054600345d8839905c6116c0cf4bb1824a09547028abf17620ea46e34b838aea18942cd8587024a01646a08de303862e0a704c125166a2cec2a58413083e2b925c1c5750c4a17342c3812507ce01646a08de3062e09ac18f8321064a03e45c18a8b020e381e01e80709c0b152c20a4b0d87ce14242808543171a2cac5ca847d0a96237c4ff89f904d613045a28a031b0a071c10e8b0d03321f426d4c12500b2150c1a88355170a2cac101807b0ae615d431186250ad2161c2cd85cd16ee0c5c00281c314fb2d146c981c714fa07340334b778406016418f8321064a2ddc53e8d93007a2d146d4807294e32c7c6c98a709c0711845b84e0194ee364c59f4dc781ba049402c8543002e023c04b81cb01f603dc1358dc69bff150c08d828d15d923161ea842c9187151402f8325067e150c46288c7098e230a6fec34906a62e226e8cb97175a129c6e84dfb95ce364c5354df99506364c5a44dd996aa364c5454dd185b2142428085431bb22cc21f3c3e7069e37426fbc255167537d614a88b89bdf0dbc2764dd187ce37446f74df386a60d5c5ca4dd187d60f9c1a48dd09be30d241ab8bac9bcb35846f24def87d60d4c5c24ded84aa2aea580c5730c46158c02285430396050c5808023034601426f5c04508c606642cc4de99bca379e1a98b449bcb0bc41a48b489bc715cc311856316aa358459d8da31b4137860fc82031641377e58f825515613756022854316562d145ac81cb033a04e40c543e787ce37546eec34d171a0bc41a28ba69bb72cd45de85090a02150c5c68dd988fa36ce23188e696e7353c5b948f19b662e52477c01f00cd23a62bd85dd0c022e8c100826b0a960d1c5c28ba311d2133c264845d174123a62a188ef0a12140447884c108e623a26a3cba30a1214042a1847d1a8e23a2471cb970a8610a4579841f11c5375e1278b2c9bab0f9c1f58b9c9ba707446dc4dd185e22e5a6a1cafd16e6350c13581cd01f600240e04dcf957e0fb455d45598c2a15626e5cd9b1b9537365b38b6f069a0fb45b44dcb967e08045b94dc9873a03626e3cae702122a426e2c0b119fe2b7a6e1ca7f15160fb418dc4a70635366e0ff8d9a9b8307fc5734dbf85ee0bc45d54dbd894e0fac46c41c383fe09ac005800d01f60c540e1480d8ae601ea3fcc7f9050620326ddcb7105ee2d9a6dcc29504d61fe26dbcd9f03f22cfa6ccc07b042a15cc31185a91b322cfc0e78b069b6b36d410282071649)) (q (ReplayFast.packedGroup 6 0x158c2c0800d11aa0bc456b83191a9a041418a8abc91ab0014022854315a6041400b8099152e171601085999ab6014218ac08f1b910036103805b03fe00141ab804f008a01ec2ba86250aaa0d541a8834b062a0bc4598800d172d0c5602d8005016201142a18ad316562e14082813f062a023c04c800f00422a5a103c34b040e35845a4835505e20b721f3c0050a862b440e18b3e842b0c245a9420787ce00141a8835706aa085416e8207009e080c00643e780fa021c6fc400d80ba0014022807b0aee18542e282f115ae0c640068d4d1ada2af216ec0050a862b4c0e18b44842b00142a18acb03862c7a103c0050a862b545a381c39ad60412027c129025a2afc6a68ada800b353c002808501062bac10a83e7000a021403e80870386081c2848501068a013c5b98b69068e371c2538b7108e611744f9404f87ce0014042807d010e070c1038345042a150c13588d90692013c6e08d9c809f0f9c002808500fa021c0e1820705ba150c1a384f90a1214042a2804f0f0e06ac2298bc108e614f446a88d70902237216ec21507ce0014042807d010e070c10382dd16e60d145b484a7068e104e5928b730a12140423e8b6708c627ca16ec00507ce085413580870386021403e82070a86237c46c85090a020d1c23e88d7098e093c59d4215800a02140418aeb000a01f40418dfa840f150c5ae8b6b175a37e41358dc111b22e9c253834f172d070e1a58005034f021c0418af4809f013c002419d852a22ca0ccc29f0017369c6d24005800a173c0cc83e7033a358447481a7040e066446d8059008a070c002819d1ac236dc03d85750c4a17341f38413034e081c0cc88db00b201140e18005033a35846db807b0aea18942e6859b0b0e0f9c13580fb01f2002c0048093020e07040e681d1039e08542a183e704d6237c02c8349068a2ec46e1854b00de2a8c01f8b1c842b150c46f88d90a8a13a46a18bac834f081c46d8059008a070c002819d1ac236dc03d85730c4616a41f38b55167e36dc14d8291034e249c49684c30431081e0cc88db00b201140e18005033a35846db807b0aea18942cd8587040e08541a58b6a842b06641f3805904d603ec07c80090126041c0e081cd03a2073c1a58a9b15062c4c01f806e840f35841a58b48833b067410383e7033206ec4744207833a06646e3819d0332081c59583471661081e46d82dd1b6a081c0ce82dd038600141f38b551bd236ac2a5829f1b622b9a103c1c30a86081a0cec8db00b2011416e8db500f615dc30a85970aea18942cd858703860b6410a859904d62c945b9819d08c635c22ccc5010a1211f41f380590a86236446f80fb01f2235c0048093020e131c0e08aa311e207340e8804100de2a2a10ac50105ba142416c847d1b6a236c0e183e700b201142a189f5164a2cfc5b9819d08c627cc2cc89f90272130c0e481cd042927d616e88db00b201146da807b038627d45808b1e93eb0f9c002819905ba27d4280850905b211f446d8059008a36d403d85750c4a17340e1854306920d145828207840e071a582cb551762118c6d749f58a02142416c847d0a8a2cc42748bad08c635dc4fa48db824a046c57642dd85ba0d2c002819907ce150c5b5826b0536369c45942dd8696070c0cc854316622d245b58203038e0494103c1cd1bf9070e0e180050b9d070e0cc800516ba070c1a38b58838700145ab812500b201140e18b65040e01ec2ba86250b9a06645ae83e711b6358459e82dd06922ec246dcb5d0692379a0e1c00503320d2c5ae4199800a173c0cc835b000a15146ea84e905e20f9c5828d611b96236c09281c291b72dcc5b38b3f09aa0d346f141c380b2011403d85790bfe176c2ba86250b9a166c2c38d6106b600142a28dd509d20bc41f380ef0a86236c1a98dab1b46070a46dc543172a2d1426a826b11b52c160cc835b000a15146ea84e905e20f9c582835305460f9c1788dd506b600142a284e903322c141a68db500b201142a18d9716e62c945b484d5033a27ec10a84a7039a37fe0e38b3e9b2f0f9c1788dd506b600142a284e9160a0d4c2a18d97038e07346fe8b3b1bba2cd26fec059008a0f9c0ce8da71a91365e02c804500f615d431285cd0b36161c1ad80050a8a375427482f107ce03bc2a18dab1bba070e6a08b551b2e070c46d835f062d377626a854b14052c162848501172a11f46fe419986b600142a28dd509d20bc41f38b5716b22d946ee80051ac22c840dd8207024a0f9c02c80450a860d4c0e58b0516c204e40cc854b0b3227fc2608a029bab150c14682f1000a0f9c02c80451bfe37546b08db706ae0d441aa82a3170a2d9c5a2807b0aea18942c3859b0b9a070c702c323062d37561788dff000a0f9c02c804506ae0d541518b2b16ce080c0ce807b0ae615dc31186150b52165c6ea845b099a133c6d382189bab2cac0228d711ba937fe002835516b135de6bb89f29bfb135453e4de785b21404284847d16ae2c845b28b611bcb152c23189f89bc72da425389fa9bbb150c6c68b6511b2237c6a1c4c311b529f650189fb098e27d216ecb571b822d92002cd430a860a3416e8a7d000a35841f388e99bfa23a45bb8dbb1b8e37046d54dc796d60d1c5b34dc18a8609ac2a588de9b7723a45d6834717292dde5a48347168923a61a5835517110b762a1828d14fa00146b08059008a) (q (ReplayFast.packedGroup 6 0x340278dc5024a0a8c5b48b25167e2dcc1a984a708fa2d9c209846301e6239a027c19f15a20d5c027419f86ae0a8a006c00d0352067a16ec005148a0b646e68055006600c46ba8a610e7106a612781a784a22aba0cfc565164900861f68dcf04aa2cd2006c00d1b8a00846eb8b688043140400685091ac6067c0d381a906a611f41a484070042150c16e8b2516ce2dcc23184a70826239c0788d590ea50b766b9854304d60b741f588d9094e2bf4045807b0aea18942c3859b16190b766e88d7c835306a416c834705ba2da45ce8ba304d6152c47142dd88520b745b783eb1b550b761f688e905ba2bb45b9841f094e278216ec54304d63704469841f15f906a61ac835b03522da45ce8ba304d6152c6a341a983522dbc5de826b094e376a0d4c5010a1211f41f688e90352104c2538b728353150c1358dc111ae2cec2308bc0834f001428485010a8628f45228a5114be09ac25388d9151e0d4c23e8db3149900361a58021001a2b5c0d38ac6801b0d2c0cf802106ae0d54006820705ba06a457c808b06310b765cb808b15e506a613581a90852140428583ed1706085607083ac840f2dac0458aec8353001451b808b14a9067e0d48acd1ac62b9c5a38b55163e012401085090a02067c03d808b16922ddc1a48347040e2d3c23e8dae833f2d540028a41033e2d3c6d48349169a2d220cfc5790bfe176c2ba86250b0e2cfc2a583ed033e10520d4c34b1692008457381a781160032010c02103fe07f45924021862a2cfa006c3551ae60d5c1a58d6300f6003414e80210257362c568402186aa35cc03d85770c2a165c1ab8021032a021c5928b671c0635c2043c00b1bae0fb41278b3480430d546b9807b0aea18942cd858706ae0d2c11181cd004209ac5b58b6705de2dc2010c1c1001204fc07d8b2d07da2cd2006c5790bfe176c2ba86250b0e2cfc5a38acd16922d3c57383ed083e067c20840059a9e00140228543001a008456885511a9a04140d38017011e021c5b4834d16ce0d441a2834f07ce072c6e58b6f00b604ac16e807a810f0014010855115a2150c0828017001a069c6c4805d010e2c946b0845b035201142cc4087800a00842a88087035304745764087801a00845ab800515a2150c08280991526069c69f85630c4615cc0fb805d008a01ea010c00d000a00840d48d6108b60d44043811f099235345634087869a0c4400280450a0215142a1850b010e35046b38ad31b0e02146a6810500b6006418e8345069e0c7c03d8b8909d235941db857309aa37742a5862313b217442048366810f01142a18215010e04140d3808f068a0d3c16e807b00b62ac434a8b4e85bb01142bb86150b020bc455e8dc9174d08566a68086835300841a6800503522b4c5958d4d11e106a601080871a9a0bc41a28abd04aa2cc2043c005068a0bc456b4021800a02c404382dd1ac208546a688df010e0b746b082150a86041404c8017001a069c6cd804503522a645a3802100b6166603d80450ae6188c2b185988353021c16e8d61042a150c0828099002e00340d38005016217746cd804500ba01ec00280b11ac201142b986230ac606a425385c5152106a62b986230ac60114551802100a206a45e0460191b62b0a2eecb5b167a129c5b242dd810e17746a6854305b917760028d8a8af7095455244c98252047c55341a7810602145754087801a0014022854306960d5c1aa81a7009e021c08280170132072c22d84c916b22e1454b805d004201ec2b986230ac634fc0288d5b165513261a58dbe88b7367c6db8b3c810f00141a5835515ae0bc4569400d800a02c4006808716e6116c2538b69069a2d9c1a282f116d5116e04383e6842b00146e24087800a02c404382151ac2116c6dd8b77094e15ec5c28347172d116e0068d6108b6150c08280170326142428082d908e5116e00280b115ae2b7c1a28cfe842b0014043845b001a150c10a84c91a9a041400b81cb119e15ee1a683451711132656b834715a5116e00280b10a860d246f8834f15ae2e5c08284a7002e072c5a442158a02003428482d908fa021c002850b042a0d145d68ad716622e9c2318d4d0a962af41db839d13ad0856002804f001a36d42a182151a9a0b7608280170396233a10ac0050162150c56f8acb15aa33fc02e8d851b26072c5648a67027201f46f54087801a001428485010a860bc416e804f13e635846cd874b020a005c0c98087069a11ca043c45b1ac2366c002804f010e02c4022821500b601ec2bd85dd0c0227d42538d651742152c26884c893eb0c245e049f3800a0bc416e804f001a36d44f942dd800a02c46f98353069e0b742538b8493e7150c3a58d4d020a005c0e588cf069a2cac478c2551571233e00280b11bbe233c25388d48e97021c00280b1008a150c5698adf069a33fc56a8d851b26071c02e8ac914ce073403d8023064a1d2c03348df82522b0c55d88db894e2ac246acded1659233e6fb8ac2840f2d542318b1e801b0d2c103800d0696001428085430a160d5c1aa88d505e22b5c18c8d4d119e2af246ac00506ae013c1aa834b034e011416e8ad300b607fc6a6807b157215cc311856311aa095459548cf876e0e744e58283119d0c561018b1e801b0d2c006820796d60d546d6400d8696069c0028357009e0d5410381ff00b60d2c022854300f615cc2bb86230c2a) (ReplayFast.packedGroup 6 0x2540928055032a06b4005819900ce0fb404681cf0abe3522043cd61000a290c0798357025d0086043834900422da40068d61167e066c5b984a7000a29140d78aed1aae067a010c087069200840028a51001a066c0df4021810e0d24006819b004206fe2a284e5035e0a7411540219ac200142a18a5f004229020cdc00d06aa0d2c078812b835e03ee09c818e81e3001452a8a4d05de296a043c00d1ac2358c00282a3010e29145b48b3f15da2dbc0d783ed01e22dcc6e584a70d3e0b745b3831b0b9a18942ba807b00fe355c53b40f196de00145228aed1ac20d2c1aa8b6b040e2d9c0df841f009601ec2bc85ff0bb610441ce839b156e03845b64087801a35842a1808715e62e745a3826b01e22e8c2a5829d052622fa078c00514a22e7457985010a86142c1a5835508522e5c471841f11a6103c46883ad01c20eda043c00d1ac2021c14e80fb15f22d3c135829301e103ee1f680fb04d63704078829315f903ee5aa8ae70a960a4c4964087854600346b08d6309f214042a1834b010e0d5404a812b035e0a7411181cd0a7a066407d808b15ce2be413583ed11ba22cc13387868333150c57a8ba716920fb41358293116503ee03d85750c4a166c2c380fb17760bbc5c640fb87da03ec5a282ef16a503ee1358d01001203ea095c1ff050a2d3c5a483ed037d0256214854300962d145c68b8915e209ac20f867680cf150c5818b1915c609ac1f68066810f0014520826b010d00360958095164a00345ab81f700922da402c8aed023602240cc8b7300f615cc31185a903820a5c0cd821909aa0d245b541c196d22dbc1f68b7316ae1424280854509ce11d45b884d314f906665ab8aed0112046c14f8b2503ee012414b819b03320d5c5b7419980b2150c1f68d491166249c0e681bd1bfd045e2a1826b022d065e2a185dd1b1a20f2078c543116622e41f684a717790256006829f012a3784092805903322cb45ad8ba315e6012414a808903c603c45ce8197038103c65798ba3024a01642a1854b00f624b445f857301e2188c2c7813083c72d6c579829517460a7c2a28543168e09ac45c88bf033a130c1a484e91175065e02485430692071c0e681e3042e35240cb8b12833300341f58198842b042c1f5870a838315142a1855d038d04be002854314be290451b84a704d637d204ac0950a86072c0a181c7039a00346f0812500b204bc5968b5b161e2bcc0248197052a02246a4412f801a0d5c14f81a7069610a41278b3115ca04bc59a41a78a862bac5b083ed069610a45ae841f1242234c13f89e6812b02546eb419d8a8622cc45f8b9d081e102c45887fd116902561a5809481f315142a181ef022a03e4135819d034e0fb457c8dd3150d069e2a188b30ff60a540e88a6a833b150c5758a7516c2042c1f686fa81f32cf45398ae7169e042c14a83ed0e1503ce00285431482290c51b8a8f04d6067204ac095163e09ac0068b210a860a7c572829511660fb41ab8b34812b00340d38de1053e03cc1ab8049024a0164101826b027e08542ba86250b0e166c0e081cd0dde35e408380f901ea02546e74215842a2d7457a808900f5085603d808d1add080e2148b3d15ce2d3c5a4812f852a0fb420f892081e7003414f8545067e04541ab854503de150c214820304d603cc1f686fb1182234c45987fb00c204bc535420388522cf45398ae7169e2d241928295083e23e20d3c005148209ac1ab8086833f2dac5b4854514ee0cfc08a832502161c8209cc01300a9045e253883c81e7150c5438af9174e042c19286f8810f10a40028543151e295c52a8a3700cf107c469404f84a62c92010c26b1b790036095804f0a8a00845b9800d05b20d4c1a38d691b9a371c2728b7109a229f2006c00d037600847008d85160e00a45928049009e2da402c8db50a86072c09c8b67054e019c55b80950246003c2aa86250aea01ec03f8aec80cf2c940278b7316ce118c280850908fa0014522800d037638045b485430396364c2a2819f06920cfc5b580df064a045c530871e804300841a9829d010d00860928059009e00341018021069223546c98543038e07340e585010a1211f46b981390376019c0d38545067e095455e8a6315720c9446184630506260a033c05915862eb46ec8da1172a0254033402180b2049410188d50a8600340e58d851b26071c0e6804f00b2049407982030026008418c40f39ae6001452880f306920852101cd730a8600340e58017038e07346c98d850376151418a8349067e080c06e80df01c2105c08b8a61049e29c45998b3115ca108438d83251bad0c560278543001a072c0cf82158a02142423e8005147a297c5268a8f1bca295a027c543001a072c002835706aa013c5688a351596067c2bd404f801a0d541ab85451b260d2c19f8543039606ec00285010a16013c5228b6916d638045b78b67033e0c941f68ab7076e0e744ad404f80b2013c1a5800d0a86071c0e681cb1b2636146b983570406067c46a83571ae601646c9834b0a86072c09c8013038e07346c28215012a0c541f683199aba002a18acba7171a2c645438067854e00a4192808100ce003c2ac856c842b151419f85431b9e2af4531832511820a0c4b54203800a03cc528419f802e1404285821501b903ce0028a3d14aa28ec518820300520c940408d9100cd003628485010a86)))) (q (q (ReplayFast.packedGroup 6 0x109a285c42f0d72346429f85050a0206fc28586928a7f15d42ad8659097610bc35c85170a7e15222bec445072e17e22adc5750ab615f402082b701560b1c16086ad0b46199c05f801d046e17342cf82770b41173602b805b03ba172e0a98c728b47015c02d815b03ba168c2d98397048613cc22545758aea1a4216bc4b109d90b3e167801505ad17265da85488b8f00f419985a785560b422ccc5030445159628881f68ab715942be450b87fe1a4428584b30ab612dc35b86b50bf21ab4219839709260afc22245878a6634622b2c2170a0a10bc68c86b8885f161c2b28693085e0ee410b837b07861a5a2b2c3c9085f10bc35685650c321aec28f85a68acb10bc35685f70b41142e34e83f30ac90fbe20783ee885f161c21786190aea1a4428585f70b3215a2285c50b0d3a0b1c2d645c584fe09c22ccc6bb00ba016c25885990d6d17060ba82188a17142c0d4857c8b5b0fcc349457f846a069a217c6bb0a3e15fc35283cb0a76127425186b70c9612c421783fb07f21a4416386928b530884273442f885e1ad22bfc5a90d76147c2d6853b093a128c35b864b096216b434885c107b615fa2e0c5870b82171c11185c50429171e28c85090a91171628c805d00860b441558b9b0a91170e2878223042a010c15682d08b83085c0f1850f06fa0dfc16682230b6f057c00e45ad8b0e0ee41e483c30d261a5c2d5c37b042d16a62c385a907720f2434982c703c516a635d851f0a7612dc24e84a30d6e192c1b784ed0442097c341442f840e054c10a842f00ba015c02d816b0cb2077425782770b3d161e2c3869c8b4f125c29d45a5858e07da2d0c5450d69161e1fb83f30b0e1a4a2cdc51d0a91166635a8597898612b22c3c0c50c79161621d801c8b07088415040f18a3203c2067c0cf0351160621d8439003915fe1ff86928afb1a4c1f9869c8af7034410c4579818a085a2bbc20d03b515d61fa869c8ae70c6c0ee456d843e0a822b4c5190a9109ce2dc82728acb34b43494563846a066a2afc21f09d1157611882728ab712dc35a86ad0a8b017402d85448ab303440cf45558c3617e22a8c21b0535151621984ae8a7b09d414644f980ba0e4222bc01102f504c6098845700c513d66168463184d01c6018807089c712ec1a0417f82fa05fc11b81a689ab13dc2a442b385660ac428a44d3855e0b42268c37b037d1326271854888b712cc2a44097812e037222cc04305a1115e2b58590806b00d402a40d9865a0192007c0d90b06003a0a3c14702fd115628b854888a7051c0c14451866a01ca210c2a905a90abe15782ad0a29105619c854883d707ac2a4400780ba001a122c0410489104e02d8d008823101c34a440599d633a21f5c05711dd0f9e1838d0a80a3011402840f580b203d207bc05901ed018e02b8062831701240c540d9808e036218bc05d062d019602b8064876b1874308439b8c3a17ba1cbc61d0bc90e5631385a0872718542bf43918c4620321c7c6230b950d9e2e185c086b3170c2db431b8b86169a18cc5df0ba90c562ef85c885bb182c2fd42a38c1617c214ac60b0b8d0a1630585e6849b18ac12642778c5617d2133c62b0bd50926312824884ab184c27a424d8c1a13d2125c5d90809003e2ad800e8493155400740b18106011405842478a6634c2111c51908a5086628e824a842f146c1c842158a321142103c51908b1080e28c845483ef146422b41e38a360e5a0e0c51b072506fe28d838e8353146c1ca41a78a3a09220cfc51d0499067628b853c8337150c13b41998622019a002c0051b01065e2988d18830b14746844139800a2952097c00514a1045e0028a4881f3001452040f3800a296a078c4b70a9102c66c18050812b182c2d240898b56166a043c4bb0675019e6a7800a809f15a431185848017002c6a6804f1a8a2aea027c05d001603bc02780b1012a0654033855115da2d5c023811d0afa2c946b081ad08b62cfc58381cf0b59019e04a81950016013c058829b00ce35840d6845b04a201746a68aa71566022414a8086816335340028a4504a228ca044cd4d154e2acc555811f01120a546a481cd039e061455840879ac2012c3428ab906aa1802027c00b01de013c04a8195048e06bc0434095809e002c07780b1031e04e4043c04f1ac200145288a41010e129c52f408786aa0d2c078407b8032004416a404f8016019c077804f0aa1019e0058d4d0351003601a83b48017002c0068d611b8a0d54569834b15ae0bbc56e402181861f0a005c00d1ac2358c00285450042002c5228b6916ae2cfc0338b73094e01ec02a8033006a00c46ba81ed14de298436e407b96e6358459f8b57000a29142a281ad09ce2dc458381ed09a6073c41a406786962bb408d8b570112358422d835516ce012c03d85750c4a17341538b6b06ae2dbc1f68e048017008414f800d1ac215142a1800b16b62bcc5a3829504d622fc45c819d06ae2e8c26184e71175002e010829f001a35842a28543010e002c04a826b00ce01540d681ed032e045c57e8b1d039e36e204ac125053e358422d8d630a8a2cf45aa8ae701120a5404a803100aa06540d684e716a6134c3438d98812b2b9c08a821514e5002e1a5800a80cf15142a18033006235d401b8a6106821bec37f83130df1002e0068021053e021c6b0845b1ac60d5c07c8203034e00c42148d6106aa) (q (ReplayFast.packedGroup 6 0x2c061f883fb11ed2bf667c853a95f303143564af58e160fc43864af38a362b7625986928b670c1417f82f31961112e2d9839704862b742254af1856e06a2576c3db0ab52bae49b83fd0e2d2b9e21d815f04452b96258858c95c7032400e4adf8a6a145256ec2b7015606a256dcadb0e4a0fec3a34adb88060ff44ba471d95b60fec1fe871c8e0b1c1447c84030e191c161fd83fd0e092b6e4b684030e7d25f650583fb12f92b5e56b885b08061baa56bc3fb07fa1b9256ac25b10d12b4e11081b4856b12c415a831c95a320741f8881e8abf12d42af47278e4e0fc41fb87288e4f264c1fe8726959f24141f8890691eb0fd447a4acd87ea2562565c99d07e226a2564c21d03e52b1e43283f510ad2b0e1f989fc957f12cc22a4abd896a1a4a51ac4b114692ae62008ab892c70fcc1ff896295770fcc1fc89e095730fcc1fc8736956f0fcc1ff896a954f0fcc5534ab3898e149c2a64aaf84c21de2553c3ff10b12a8e5518aa715570fe41f989e4954f0fe41f9826312412a961ff896895470fcc1fc887c95370fcc1ff83f912c12a661f983f913cd2a5e1f98a04952713dc27d8472952310342a64a8f886a131c2324a8b840e088c165858489d308842744a8786de10a2541c36f084929f61b784e48d0b125c3424a778806215a53ac3ff0e0929ce283819c94e3054c23d46258c4a139215ac2b505560852537c3ff07f2100438d4a6b91ea100c3834a67947a21b412b8910947b096c51e45b58b6a090a531c21d14c305ac0f64a5f86b610923b6c2610ed9296e13d829a94af09743c04a558946122c3ec4a518a4a14ea526c3450685292620689c2819f0b240674a458bf20e5c34149e9898e27a249ec25f12790e061c0801c9487097c4264a418a560a042a74a3d84be210a51dc25f109528de12f8848946b150c2b44a33879214ea518c5010a9123a647488648d23121c34849f5893a14ea4f9c09f01fd276624884da93af17dc4c5c60509b1260e1b184d891e3086c0b581f291df149c262854c91d30fc443348e78816338a471c40b081a262a1f3c4c3098e228217ac2f507cd237e130877691b7281451389db05b6102466548d980860b5246bc2610f3d1c6638c80ea91ab0afc652446585b61192468c4c309221ae2467c4c31a79230e219860e9183095c49f48bf8b2e130c45dc2dd0c62153a459c17703ed22c626281c8907b096c5084835857e17c2406c4930d091df6428825f1151165657d8bb9083e2ea22b7c8370a9d07e6130877c800307e4000456588fe1652209c5270825024e1ad856e804f024c01340b3809202ca208c2f70ac90fbe1bc83ee81af035c20847fb88fe17321f5c07d07d511f602c805d15aa0d34569805b159a3584565835115be1424280847c8d1b0fc41fd868c8f8700ec0c145738a8a056c2b9455d80b2016c2ae447d88c611f41ec46af84120a7a2fec65b09721aba2b9c5730bf91e1e10482a08ea7345c1ec474b8c0a136a39cc14103211c860d58d108e33025c07640d5807e035237fc3f308020ffc38c46fb89261b7237cc4930912127450e456f85e20e4a17ac2f517ed077e13c81df1a1d0f9e17a8c0307ce301a17ac2f50add1b76250849d0fbd0abe28a82af0d7710fc00e46b98a3e33d42a646b784f20a322d6c0a70209020e04180508b2b10c42e684c50b59162601e806e831716540c5413180fe04c21c9c39305fa0c0c664439399620c2465a424986062dd2059c05b027e0922013c027021a02ca027c3930b1100b6016804e8d6b12ec03746ad842a167628781a88acb0bbc2b2458d886e08522c5c1bd19dd104e2628464861b104c18642f585ea0bc417b8cd8833312d42a4412f833204ba2b8cbfd06522f1a2b7c56f060e0c24666456f998e0c2c664456585d22fb223dc437044511de28785030765104e18a862084d710c422241f588f6140c23b414d8a3e153207bc4b1042903d625c817501b315946394081886e11e2027c081024e04341f680d9009e0026049810d01ed000e0a6818e800309ac0e8800301ea000400481f4800716342c5859d0ade104c001806283eb07d42b846a583c21a7e0a481c48d3b028c1d580dc8d2f147467b4695822a046404c81048d27150c2a446918a4214ea343c37d05a51a1615f86838866111233bc4a91aa61532333c51f0a7500e608a8113007201ca2d3c223042a010c2d3457d898610cc2be84a88cb308e405f82188c97130421a84a883df12ec03681ee8c7b082426d462b89721522314c3970c0d189e1ef8d1887a70f4c2c34625897e153a311c16f0c3b144463945b5850a16d230ac3cd0b5512be219844686270c4c2574613803e0142308c2dd0b7d183600682a08c1712c42a44601828206ac0c845ff807a01ca0a8c7b7057a1e9a0a7c14f02a214522fdc0c7033d0726293854e8287050c0e445f58c52185a2f8c433089517be26d85eb8ac2187a2b8c1d100c615c45674213814a0412044c1f50426022456745e7813e03722f2c2750391177e25585dd84f606ec0cd45db80da04622ecc5d90bb61e0424a889a8bb7127c24887788bb322a43bf84991131175621a860e8ba30f7c2a045cd8862111a2d6c46704ce17822d1c4311af5168606181a68aeb032c0d3450b8a0e069a217c4c30a9d0f66285869d07b20fc435243d9885e1ae434e83d90b59156e216853f8692) (ReplayFast.packedGroup 6 0x238a1ccc3f1073120863b285831041260e0ab899287330e6468e89829ac7125c33386190bc61a126b0c7750b0622121ccc5af0b420e644c1825b16da220c4448a5711a222145798a4c93070e642d0825b19dd0f3e2c1877287330fc447185af0732238c2d785a1105a27f44e48d61110e056c20685290866146c117898317622cc456e8a0087330e641e749838c5a18bc4c1860e9ac316bc5024d5d82ba05b400e479784be1e5a6adc25f0f251e0e12d87829aa7098c444485584b621526a4c22f0a560ed26a2c8ab04ae253269fcd3f11fd238e4718d449a8f12cc1a14d458b5e2b2a6a1cd550b992cae59588929a83097c12d88469a7f095c42f4b219642221a54cc25b0fe1291612f890c934f291468749938932263629d8cf9095d238e55585af8656238c2d7898d16de26824c6c5af11c60cac433c3f313b916be47185af15762dbc4d245af9a4e16ba415c9e307e6269a2d7c5af16de253a2d7c8e31a422a642d783f310562dbc4c6482b91c6150c55f8d2108662a642d783f306f2103c4158b6f1a7e269a415c8e31a422a642d783f316de219a2d7c87d105627040ad8529045e09345b78992849b10cc1ba824d0bc216bc2f88389048534fe587862f17612a665b789ab953226aa68cc82b07e6207a568c24d0bc212ba035c06b0231265e2898d1891c7349c19588e316de33fa471c8e316de2662471cb6f11c5260e1b9844a91c7260c69f83f107f2150c4a78ad111c62afc0ad8b71176218b42f18d170ff6265a69fcb6f0bbd2c3e117852f0769260e2a18b0f1a42295c4c18abf1499260e1f88883110a2ec426186310ac2260a587cb0f046a069c06885de9307124c4c14d31881610344e3481d87e20fe440e4d19818a0f7410b496f881625ba45dc8bb1a1f10cc2554d0b87e2220a5b8c3f916e133fe1fc8cfe9a130fc44424d0187e21fca26fc62909bd33be1fc8cee99ff0fc44ca4cf587e2265a677c3f110c933a61f8884699c7095c42b4ca5897a1522616c3b106a60eca613c215008605ea612c2350b412fde106820b0f2d2ef618882b706752eee43383f310f92eb612c87c08ecf09643d9421184221d9a5a9c2571259177e1f883f9133d099e133860286570cac59e894e8aa7181430185f719e615342a984ef0bbd177630286030bee33cc2cb85dd16a52e9e5d68ba69763130c295854c975b0fe41fd8958974f26a41ff897496c302ac08945eb96c217ac3484ba384ae247a5d0c43704052e76258847a953712c4103494f9536253a5cdcaa711d12546009801b05a1253e4a883fb07e2253a4a8c95107ea264a5cbc171040d1db612f876c972b10ec0af81f6971b0f2c4d54b8984b21ef25c2c3cb120d2e0e5c18893078a21b25c1c3cb0792219a3d1c3f907e624821dfc25704b21e8a1ddc3bb078a0f2c1df4b7187e2266a1ddcb7107920eea5bbc1130bce03a25b8c98d078626a21ddc3bb13a50efe1df898e96df03145a2c3dd168a085a5b6c887078221c25b4c435098212aa195c32b046a2d9606881a694af295c444840910f50cae59e832b16c9295e206840b10e1214e52b885296cb293458c4b33893a128c3bf4b0189861ae2526c3fb07e22162305c23b047a00721a0ca4d0681161628c860a86570cac68e841887170f742a0432b8b0a2c04163832b16662d9451a837107e20fec1c543cf9a3a27221c5c2cd058a0b1c28c854312d2259c1e784c306c6256c20683bf19b6335c266838b086e14c45b482ae96cb2c041638b3506552c065b68b33065628d459e8b03166a130c5b2840d0a521534318856116020d8c26e4b0187f62044104820d05422c025b2cb3116ca0fec4ad4b6d87e20caa599c32b146a2cf41f88b351606130c5b683fb1666127435c4b3387822cca5b6c40d07f62cce68e895a96070fec4b34971818a04624b7c40d12290cae1958585967a2c0a195ca3512e216144f184c306560b1c4b0835f12de27941e789c104ae14a44908b330c0633cc081854e966713642448d1713bd25be24e84d90c0e186c33383c31a3a2702195c25b16662792193c32b064e30922c2cb6f12e2096c51a8b6d09860b1c1fa8b3112de0f3e16682c50a32150c1bd83cf0b5602f42c28533003a08ec28a4b6d858e2db25b7c97104b628d459e8b6d09860fd45988b6512df2574207852906f21534317822f076a10d468b896e96db0fd44b94b6b8986186430b85f719e6165c1f2814c92e325c44f04b69847a14524b8cb3d12e12d961bd83cf037d2d86262848709b12d7612d8b2a96b711e41aa847496b312dc163821496af103c2a64b55896e0b1c103458d896e0b1c2c64b3387ba2cca5a9c4c3095213bc2a74b4d93322d3259ec519167926661fc83f113312d3655d89a4855f150c00e823b055d2d2659a897113c12d162828d2e967f0aac18e497187ea25c259ec4b70d252cee1ca86188f1b1e344414b3587f60fc44b24b33818a078a524c40b14912cc659883f507e225d2598c9e507f625a2279c4f304852cb64f783f114112cae12b8936964b103c20589d29643095c4954b1f963a27941fb8746963b0fc41fe873c9633216c589c3f510f92c3e44483f1112909e60e28278961b21fc1f8888a90ab097c42a4b07960e1bac1fb887c960f0fc41fe86e896072c0c1f883fb12d52c1606281a8960725dc1fa89e691f32c0447c83f51241))) (q (ReplayFast.packedGroup 6 0x3406162837d0351309e021821481b30364258851911da15220a2c511028a309a22bc01708ad23b6476811499c70aac00e4bad87960f24465431d863a10e415581f6971b087c0f94021896214640108548970b0d541db40d981b214642588b6d9b1e15225b5c01702092d9606881a9161b144c0d34acd818a28f61ed81e281b328d406c417b86de01ca06ccb0d147a12c40bd80d9007602ea0bdca3d0962081c5668a3d096200ec0bd843b042923ce13e88f2963304140894b0f84c21e4c1fc8798961b006c5668015096228f421c81f702f61684286859a959b12c428c806d159a152418e8ad5850e002a568c34706aa13aa566ca3d096210e40fb8175077d236e20c88da958713b41a584e6817733f455b80ba917b0a0445e49ab92220fe449b45df8bbe26aa05dc0bb034d187630e8222954f02ec00e4a3d947a2a9c19985fe956f08dc11c801c88a300f42284aa78962146454c4a3d80da2cfc51e48bd850622f2552c40d13912a662a48a979a66002a51ec4b11aae14640978548933f002c2a448e391c60f245c648db91b628624cdc06d067d264e061819e84e309fc2b7827093172e0c12b8983930624441e2893693070f245c248e3937e0f1450c48d1850622ba04dc09b013a1452429c7bd07fe1eba1dfc76d077e214a3b6c25b0ed920f611e80cf077220f2447c36f0859220e1a7833e90c718b42f1868290c30f0c481484f8bce044a410c88507ea21723e5c3f510c108f611e87cb1a3a35923f8c15b02b21daa3e5c0cf07b608f233bc2a905c5154e24988a887cb10cc25442658906289211ec265047a309456a83f30f9509962a9823d0cee13fc11a83e504ca2b7412d8aa684cb08d426788630fe2099441043e58aa619dc11a83e48cef154c11e85a1109e220c54c83f30ced220e43183f310de147c4c1825b0b061dd2437c25b1111218e431851f1306133c12d899290c7096c437484f8aa616841f2c23d07ca0fcc12d8885109e22221f2ca9910c6149412d886b10de12441f28a5090c721944cd899f02b6124428f898c909f1244408c8cf07d21abe13d86ae87cb0fa41f2898c8aa720442a982350f5208f2408c23d0aa608d451e4553847a154c406ca4504be17e61f989268aa717e41f98553047a17e42d08d631aa5154e2fc8553047a17e42d083f31019189628f862d0c492036423892d02b6147c24b898c8bf317e411e47b184be1ec23e5c25b11051ec612d884e8f530fcc6a0467784b61fca2fcc5a1147917be1f9888488ab3574639437786ee0dd448a43e9898617bc33343e5839e2daa1f1c25f121d08f611e845507c613fc56e832a87c708f422a823507c62b0c3d880ce87c726e443689bd133a26fc219852b09860f941f483e30ced0f962618d490bf218bc25483e51761189e1f9886c88cb0fcc4414455819e141c31343d38982119211ec23d08aa0f4c1954455847a0f4c54b80cf08aa1ea41b787b088ab033c4df899d0f520d6c1b789bd098611523d8c3f3140a280426187b106b6203424987bf8bc6262a3d8c429080e2ec431685e31019115624984548f53033c21683d5019d1d9e1848a388aa70fcc40243d387a6033a22ac55309b108f611e832b0a86115425e88d10b0634843b383f30f521ee412c88688f531ea43d8825910c51ea61bc87a90a520fd4407885711c61e9a3d4c82510de1efc24d852f0b5d1d9e3b387a90f96096444147a98f522eb443847a9911e14a41ba83ff154e20443d488e3893616ba3b3c76710c9234669088d107e623d41fa8ce291a323441ff8aa704ae23da468c90504ae2192447cab7133d08f6447823d019e0dbc259824d9a0a10a211eca9711a2093411e88e3081e16841f98529086626f443684c30a9a2c3c317424d933a20b44e485290b42221c0ad822f04992a5e56189b891c70fcc4c748d1952e26fa447c88f019d17763c384da8aa7130c2a983e50bb9223e1ef883d86d210b22d7c43302b608bc568432b86560fcc566432b954a267211ec37706f2263a067c0cf065608f42d78a09111e0cac06785af047a282441e8b65019e08f419588671341223e11a883d84b6222a11ec83d046a08f4067832b111d20f611e80cf065620f4447c25b161920f65b2883c90fb096c43f483d819e0cac67f45b587f2242212ac25b147508f606785af06562cb2067c5af04aa08d411e80cf107a223a067c2550a2616d406783b90af1033e46880cf0b6a08f412a823510fa22522dac8e304b608f412a8235177508f6468823d04aa08d4685439982b616d42f8423d91a208f468e839904a9264e3b8858310d508f611e88d184b6033a11ec255046a340412a8235047a033c2d783f114ae14945b68889130623446b04399846a33ba11ec0cf04aa08d411dc3f11a81033e2d7825511c6144c11e823b1662033c00e82c1160909564c9839904aa16bc41e4255963209526b2c0c516ed09566b28d1d13260e642d7882f02b635944f289d306f214bc219822f04aa2cc41428af3095e124c50a4d6b8a1e2d6a35dc5350a2a10f435d4d6591c62c6612d8993873235ac4c98b65111d264e6b58993073235b46b78d6b073235b44c98d6510fb347443e8873081e23444488af3163135be68e8d689adb2d946b5c5a107322eea6b4c3c310e535966b2839916ca22526b3c2c1035135961cc89aa93270e642d7889316ca) (q (ReplayFast.packedGroup 6 0x18a6460889a884b145c28e88790a2e146c4c780ad0e690e1e21283868a7f151c27284f709fa34141aa83ac884b18a41dc84250b06145c28d851d1315108628c851b084110962a3853f1a0a109231ec3491a0918a63148385078b146428b851b078918a628c851b070a125c24e89ae878b26c424989bc870f0f141c38628878b18a41e483c50a2e0ee4314851d0f0202b436a80ab0c790f1624d83c48c7b04646ab80ec878b0ee431480ab0a32145c28d851d07920f1418586fb1136282451080ad0e9e04642168d5706de0b3c52346298a32145c28d86290936128c4d846298a32145c28d87b7092e1ef2311c2091571026e04d801c8c3712e40ba847a8c0f05ac25c822289bf0b1c0df43d389be1132023c48907a50116022804700962f2a250c03100e5127e01d8072891b1a141e48afc808318541e68041037d121e141823304d9120625c88ec821b12dc103410982122b140878a64821304340848a6883fb07f40d144158fbe1e040ad876a84df05540ab889a83fb07f413787dd090e1f62137c48109221f8a0fec48d0932127c50d41a383461f7c24987ea8347128424d8a2080a3008c028411f823e3102028c1a300a1028e05180dc839f08cc137413d80b601646074089827a073c04440b383fa02ca0c5c03d08a201cc09c8414829305240c740b38166062a2eec9b307b6282a186c25f04b6210214dc30d10360a6c12d87ee861b150418683dd101d0c362a083f907be204a14dc30d0536206c2ee8815033a14c424188168bbb05bc5398c7285370c3414d88170902121c40a8819064705bc258862304450a6e191829a8b332adc00e80b7034d0c8e186816f173a127440c430d8ec60c34130881a861b345c3b1848f102d0a6e24b88148393130c3df84ae830f0d7c15e810389b218a422240778d9e1c340c380770536160c3a28741098a0a84104821b0db2040c38d84b70e7e1d0c23f830d0e95040e3a1874105420824262832302060722191c62d0c6217dc2b0864b064613722b2c0cb033d0a6e367870d0b061b3c68b8747030e01dc14d84b704b61bac0cf80cb14de1ca214dc6cf0e1a061c03b8d17053512f62838c7285371d1c3a2873f0922147c3a184c3053612ec36c830d0c0a18b44ec83278d5e10ba186c5e30bee12bc687815b037a1bac0c286fc85371d143a184c30e8e1cfc248851f0e3612f410d829b04f610bc31686310bc617dc2b08aa480ef1c342ee86eb00ee345c30340778e1a0c343a08153099e13142b2827b0ff622c439f862d097205c425b844f0bee1d0c266871b00ee0c9c32545658e1a177437586070536086c0a985990aca067437e873f0a0e066c0af81c4830f1c340c3861b0dd61b3c2eec5dd054117ce24882bf0792113467c89f48bbb17740b7873f02a6082411081ab0e8a15943a38b970922147c64889d90c0633cc127854e8acb345c3a08565049e1fea2eec4bf02de1cfc0a98b6b0bba1d0468b87470a3e160c3a285f30a9e09ec68b874716d612fc39889f5053218f430f473187720f241e187290e62032c2d545dd861a2dac2e685e30c0a177230dc3150c0f096c3a345f38c5a18bc31885e30c361584226853b05f213622cccd170e8213141048283116218c42b0848909b50c5628b8a310339061e38686cf030e1d1c12d86eb033e032c393430f897e34f2186c5830e890a16151863083730c3429d4187830e1cfc2cc819c830f345c3a0852708620a143a2822109da061c0ce854103720d6c2f985330772013418a873116d60b6c18742859a2e1d04218852708fe1314142820909b6181c301839b19e6119c12788b0850b345c3a082850c62296c4584285898a11fc2188285054611ae2b0844508260b9426c41879a2e1d041108ad309ce06740c384bf0a6611ac16d8730972f130c3a14b6b8906125c3a08d170e8d1fee4588d7f0ff506d667681b496bb096c3bd4ab988660a1416e8ab9088d275e261851f053a09ec21786310ac21772254c9d709512be64a18257114506b60d68d10954b1364552868295870bac65d463d8ac218f246dc619056e236a55ccd0f02a606ec0f64aa586420f922b2c5270ac9138e03684e28e4f2ae439345a5896e16924a6c4b9129925be2a18b6a91ef12e434948ed82d611ea46dc5e3089917d60b38c728b8f054c226436b87b6085a15ac1670309098e1ed8426849b0f241e589a481b317d4333409f8962036404f816f0c39027e15a809f01530dbc258824c813f0ad4258809f058e2be204fc4b101b2171c10a84390a22143c572896f15ce0ad44768aa5003a02d45ae809f0152036c1f082e304c6215446d426388320f841438ac3146e098c65e8cdf05d2332a04fc0b50962085404f88f70a06143c2588b9706d60cea5cbc34d069e0eda5aec5030a1e0ee41dd80db18592b0e47989ab050232aa47bc3e101d1171e06c82b5154a12c457382c3003a02d44b788ed0a3223dc2e38118954b12c41658b9691db12c428c82211a2a15242768215066a23b24b7c2b50a322b72131c26312dd2a6621c82c50429267e12f88f891ef0a1c4cf42b58a3212c406c8aa5056a2a6247ac8f511ee0ffc4824aa584422b0a51bcb5d146d0db61b684ec929b10ec0b1822284c7098c52b48f3964a2a944f2417991e6253205dc1790175075e0de81d690c30f2443048f587e623d2685c3cb0eed) (ReplayFast.packedGroup 6 0x14241594869819616aa3c6c897019d11a624d852f05b610c40c48468830312d410f8181171911963c68aed08ca21a244fc0c501d915e61ed8578913712ec696489789761a4a43dc3db085921de1638ae490eb123c0c48c8a90ab12e410d8a608efb1df412b825b12950f9e42883e70986131412d889e87cf215412d83e690ab096c452485190a228942638a2890a3130c2628a22909f21546a2484b944e28b42608a2a88cf10d42638466887f10fc0e54413886223bc14284128f7f130c3df86828207131408140d588ae035209fc43715bd02ce09f80b28b63128407244f382b6178c2d884f3088d06060be8181096a3652194c11d016107565f6832517d505460ea81510f590a6e00b801b12a2109416a4151857605420eac2bf02a10746194829b03aa074463c4329865a0ca465344178986343a0c8c1af03210e060de8b68813b02741c043af882e10ac1a383ae9037032c10b851306fa0dfc6ae8218903312ac308826c902f16040ba8740902b026407f42b385660b8a3ffc3dd14311fee51b8b2a8ff30d8c1ae89668fdf23cc50c42658df2099424b848b1435099637c8a2108821be413247078e0e125c57e47d993e227a44f54169896a05a456447c3956e086221ec2c903510b7e21e82df08e51dc625d81f28e9f278c6988a028c571464315410388fe10c40814749856e0e1a3a1c37b09bd16ae1e885aa8e8312e40fb44e3856e0c442714487837a121a2e3c2b70b8d1cfe05a85da8e63086c1504729909e0392383c49708991bf60b980d304311bd625d80ce8ddb2aac56543918976266a096c12d07210f1e1e083c7120507c60a4872103e1029e29e8298814b029405386af88da11c428a414f835e07d2042c14f039501460428050821312d410e81088c97250413e88e4874f0a0414188b687430e9c1d0851488bf1fe4140827d0ffd05e645e817888bb117422f84611725117659c845d1651176610e85170a3a087c1df459d807a10822cac1f905de0c24525457d919a09f4489453f85e20b945f844fd85f6331a1ebc3df07ae1062276c4010806255224cc4b911e1123604680888727141c288847282170bdc1c9400182160002212c4b715150f3e25b8214878b059c4c943ad858e16742d243a9892e148c1c343a3920e0ff4383438795fa1a0a1c2c49709190d0e1a1833f056e0c442be429395ea0ff41fb892083c312e416688b2836310ec0b185a4830f146447b410982ce07b2057c493030d02b6084825b0a2e0a4c05682a1123e23143ec40ad8526145c28d80ad131e2444394851b0a2e23144d48583137a0f141b18ba8815b042405580ad03c202bc0d880e5070a213c2124385815606c407280ed0356146427d84f70a36147446283a9074a11e41c2811903ca00ec3e1801b05aa07e428c8517070e192c2c186f914410e1e15f838708222fa21c2c5170d5e1d1c3ab84830b2902be0848241070a2c540f080ad015e0a4c05583a302260eb421243a3875a179c1d143ad95c206541d180e1074a28e458b812101610e8e0728aa9035e094c57f41e1821202b412083850156145c1d18259118a145c36a87d702320eb45708b151622107c58b8d5703c10eb628c851d0df90e8e12c87c48527095c084c5170a3a042443c851d0a2e2314449851b0a2e14741fc886c82130e1408483a30a3a0a8442282930a3221d428d8517092e0f3c14b83ad15ed0f3e28d851d0a3221d424b82a1108a0a4c28b8b5f075b0f8421484070ff50e8e08482a10a32147451d8109070a125c15085470a3a13b45b18afb17522ecc14b83d50ee22142084c25f070a04241d183cf09ee13f424c80530a7e03841d68bb305c21cc229fc4290a3213dc28d851d09fa0edc21082e10e6223a42ca8b7f057e222a27fc6e507fe1b9a24cc4290a32145c2a3851d11be16542ec84e50a7e03843a143cf885214744228873053a0f3c13d887b14ae03621d1c109085202ac28b851b01da03941d183e0879f146428e88750e8212641e743a387521d3c0fc85190a3a125c251849d0ef2160c44c425187f21dda0fcca590e7e2ea2084c38501561fbc08480ed03c30e9407241098a32145c28e8109053a212c1df81af04a2125c0708bb282130a2c203851d03c203842168357069e0a345db8b99021214f44f98b4b019e129c10d81f883c302ac07483a307aa101c14683570212078407f8119019e086c6ab41e1802201540d787491582094c59b410984f602ac28c84ff0a3a044c35b81e102121bb437a849701b107860f086ee8fdf0e1428e8845053a09ec28e84070fde1fee06c887a8fdf151c682874085270a4c1488ae88fb3146c4d543eb9a4a0faa1c3c30306120bdc5bd8387170d1dc61b188488e9f147428d874f10851d8e3d48a668e9f0fcc423474b91120fdc37a474989f613dc239825b0e611d0e27b84fd06ae2e123a0c5190a3a21d424888768e7f0bc45c747318a32147424b848b112d09461288b2304a62ad2128c251049e2ab2394c5170a3614743948b8910d91ca612d851b0a3a1c6e13087708dfb07940be46fb9aaa1112375c0770e910e1e0218420870b0e141c383b90a2e146c28e86eb054200342ad86fb16351bae1dc80ab01d90e161c286ea8df709045c146eb8a2e146c28e8a668db30cd470346cf815a217a357c5190a2e147444d80ad0e9d192e28c85170a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x37c070869d0bce02840cb842b03821abc1dd8a9d17322ebc5be8a85174a00b456c4001868e028c1a6833d01f606bc0a5818d00a60074170835308da11c40d6800301c600cc4748099032e10ac150822b03e60eec145869f16be2bdc5be8a8516962b6408d800103a1000e0c68347069a052c170835301d2000c0748471033a0a62001c51b000633c4357429988520f82115c51b07762eca0d1c1a3092e1b7425187dc83e7151c0d681f30bb208aa0a5c5cf0015028e0d680370552052c14c86330632037c07080a3042d0c660a582e1053300dc0d6867701be064c2d5829a829700dc0d6812b084233b433b8353068e0d545688193002e052c14d88a506f60f441d886b70a6616ac06583af05320c641638265109e009c1f388e70ff50c6614c884f004e0c641f387fb0efa102c1b08cda884300dc21082a9035a18cc1a68055031a33c432580670d5d192e67888e90006085a319c2d505a212dc23d46218c420fe467a462193be0fcc4d144fd85d213f2309ccbf199a0b9466c460b80ae0174609400180fe00022ffc7610e7a103c39a4125824a1cb22eeccf10351175e47481c083670de448241a5834a1f7c12e893e834b098412f879a825304a412e82610e2d04a636a825f0d91049637f840312ad020e0d2808282470fec20186ea823f33b40d9411b8236048c08e812918a1046e08f811b024a310a08fc11f187d174e0b3819e87530ea439183fd12e516264aa82bf12f11556348855516d111de6618c97094e32da04dc4771a0500ce019809a806b067c0b3803487cf0f9c427458790a2212a2bdc05b00ae30722a9c36f0aa5157e289837d06fe35742bd4553867e162419d4523897e237a16bc16b043a2a6c16b86d903e5129624b879a88ef0d4c23b43ef84c21e9203ec07d0c250ea61fd84030e890e9e13e81ce8747125c2a9439f874610041fc870c8633161c0f8c30d1a7d06e61d3864a829b096c44c408584b6119203bc0a101b901d6283850d0a260212001c5110a0e0f44171800302962d6a01ec283020100261418d228007000c1f8800307b60f441ee88e9007a01d40f883790a460ee40dc82e306aa0d1c1a6822d0a260e0c16c807703520adc00485dd0866125c37d40098a260b64689800912ee0ea450b407786f2148c147840f073e174c18c85d70c1e1884319853b029a128c25283ef07ee03bc089807683e30ee40dc82e306aa0d1c1a6851305b20fc44ea851f03e22734689800912ba27441d4c49d06be247a0f8c49715e20e1a0dcc1b907e2273a0dcc2e306aa0d1c16c852306f20fc4509840f073e0c64310853b13ea125c5078009140d01d603a816987e2284203ac34d068e0ee411682d902d20de41f887ef0ffe14a41fa839f12ea174c68988c3141100f6289803d087a2adc03a416987e2274a03ac3f10ff500f61f8803d07ea25d201ecb4905c60d541a3803d04be245a01ec3b9045a0b64291837907ea25dc207839f0ba60c643078621086627d44b6897300131444283873680071ad41e888e9069a0d4c1718355068e0f741ed83b90e9e000c4f289e10012278c24e8b008013278400486b90a22141c23a84eb19aa129c64d81cb038a1a9430584b502d207c2004c5110a0e125c251847511e213aa001c3db07a20f741a6834706aa0b8c1a988e90d6a1d3c1dc85110a0e06e41d4800319b61ae417d83091982302423a84eb035e34e2001c3d1069a0d4c1dc83db07ba0d1c1aa88e90d6a0b8c3a781b90752000c25984e4800723a428d800303961f0428d800304261fe42898383051a17fc00488e500ea157c6a08ab7007a06a22ffc125023631a203ac5ff160a01d23e0cc3918621f0461a48e5985630bc3e08c208ff3315c62d8c5f0f83129c1ae896480071444283850d0a2608d46a0847509d6088400143a98a260ea43e0843d16611f064fe860b11da072c46e82831952129c64a43a98a26336c1ae8969087a182c47688dd050632ba0dcc35306aa0d1c0dc89fd14020d8c2618cda83730d341a98355068e144c16c85250f82344c0d482b7037227ec4e383a913d906e624e836303711f063fc8cdb166a130c581474f8a260b644e58a0513ce148c3a78a03093a0d8c48f474f87721444283851313fe06a415b83a913e21cde5ce84750e4213aa35ac3d111d20d341718355068e0f741ed85110a0e0b6435a88f30e6e125c251849d08ea1d3c27588f10f8227c447287d08f83103452488e50f8123c64ee87c711cb06ac5ce473791e614941dc851311ee1d3c4b3873712d60d744f3473792b6258447888e5013e100c39b48f1856e2b94478495b881a0d744ad49678a4a247a47bc8f7123f0ee457881b891e723cc50248f786c60d7c4b048f193ba0af44b048ed8c160a32474c0b915c51ad61ee83d107b60ee42898d130d6a06a415b89c511ca23a44e589c9138614ac24b838691d310344f883a9140923964ee87ef13820ea44f046b5871a0324062833d0d6a0cea233c52708cd104e23f841291bf14a4548453f85de14fa41ec441107908f6220823c856713ec15942df8a6a0b7a115c1af0455231625a8b8c827b015c09e404186f60102460cb67069a002a45ec4b914c522ce24b8a5485630aa415881a8809f0d341a3833e804f350459040098012013c01348a59a3a03fa199c03f1a510b4e01e82ab06660b4a159c5030a22) (ReplayFast.packedGroup 6 0x4940a1414d82de264a0a1c075020203dc21b8b59093a0ea4019cd1d018a00ca016c02d0225040624b8075093a24f403a849d092e03dc003814c80eb040403a84810c36050c3b641ed8a3607b203ac101075e050c03a84208217042c2088be905f62fd20a1c56d02030fb40808b9d01ee12c40a1835704c50fb61f68101173a139c319818f9a1a063a319c101086e03dc29c8b59013e166e12d8ad68ac70c3420186e289d7100c18644e782020fb407b843716b22b941438b3f001616121f6c101173a03dc1288539013e096c583425182de0262080c3ed01ee13ac1f68251019e03dc24b81b91a3a192c12f8809127624bc48c88b7020220dc24343ed81ee0ebc1f6849709460f6c1d8888f0f5a0fd43e443ed84a2125c1f643af892e0954128c0f7000e18ca0b2c3db111d0496240861b02c903de1d78251094603dc24e87bb09ce05bc4c9849d09461eec0b7847b096e0492273c25101ee127412d886a89af097c3d0425189ae094424e84a301ee0ebc4c9816f07e61f3226bc0f7093a10041f9873a8997135c2164459880e297a205c25f12690e8e1ea855a84a303dc24e825b0bdd059612d8b3281ef0ebc5ce80f702ca14e4533816f0946356a0b2c3af173a05940b780f70a72027c0fac4010251063e145856282cb03dc29c83af013e100412d825f0dc5050e273872101f313941a381f481ef15b41d784b10a321a4c1d78ae5173a128c07b80f9044205bc29c809f0e4e0e8c12d8ac681f3050c69c87b90eca1e140de80f90b0903de2b683af0a72027c07b822108160e8c37f40f789460ebc5ce84b101ee05940c784590a02166a07bc3af173a10dc69d825101ee132c236440b875e14e404f872684a3096c12843af875e125c24e893d075e127424b814d03bf0a74150828d0afe061411a8c25102a077a1d7c3af092e15b429c869d04a90ebe24b86ad075e11bc205825f0923100438743ed84be0fb2237c51d0b42030c4c9850d06790ebe35684a3092e0ebc61285830f6e100436843af892e128c2c187b708de124435783f9050616ec3e983af07fe1eb2357c7690fb6121c24846ad892e0954319c4a3092e160c319442184be108234ec1a500eb14740b382b5021201d4639469187922422205c25f0815192e12f89408c67096c3bc462590920fec4204623894204622ebc81d1a310f3e16183ce807f00ec01f811888b310dc5ad442589461162199c4b70849043624e85d6817b12dc001810d017a0cca2dbc37f0b6d1876201897e8baf122c45045b782e216da076cd3901d916c621c843b017d16061fc87ba8aeb128c24e848b0fc515c667888e906d5081e00882cd040e0cce54c8519042a143c2848503066513b624584ec88b3122c3bd43c7878e245c1de890681ef12c407b84590445081e1038223059a16020a2c5110289109610382c3084905160a282228a7f0f443a141c18a860702275c51b018a0f6c0e881e3085a2af426bc451023113461ff871e894b122c49c449f88da12cc1a8855288e703a43f480ea85c3132c170847281a70fe41ff87aa817f034c05f42c986fa33c447482c903c5124624b878a88df128c237447187e60fe4469446f892e1f82236c4b314f9108625184a48817125c4844333866606a21f6c92f07fa1c3a05fc0bf003902de49d842f128102762bf823518e605740b6851d0a86027405b86ba87cf096c5c143b187b6206a1d7c4b306de18921d1c4b31bdd0d861e684d0867b04640cc845b093d0cb603681148643101c5434319837a22ea154c5130b4104ce26181328533044c6a580e883f7097c43040e78232044c6ab8d4b01cd001e0658007013107ce2f082771a1d07b61bd86ba82e715940d3817302c2144c6b3859881f703ec2b88321065a2f120f3c0c507b60464216845103c507563fd83f1004d010e021817e83a315e406285ad022507060cc823c835b225c41e419782a612ba0c6c233086606f440c414b8186176a09bc51719ed04ce2b0862309b5049e16081be8237033455340fb83aa2f0a023c435008d02960ba84b90c39024e146829c80f304dc03c8132811b01b43b8408789821362003c575033e08e46ae809307b615d428985d31ace021c0038583011a0ea4248871c811b024c1ee83db0aea144c6b385d30119001e2e985750a26359c043809307ba0f6c56d8525033e05b42e985750a26359c043809307b60ee40a980070e3a14ec46d85dc813302642ba82390a26001c065819f0352010c00e8d0102fd028e051848f09362872051c7df09061f92050c08f18062b0c66440998196067c2ba850d0542079c6964093819615d42898216811f024c29f8bf8811b2b6c043c0cb1a3a00ce0898119005b179c2d84007846e15d2001c4b7058e1ab2000c001068e11bc09584ea800311bc05181ad01f6014c0d7818d00020074170834d068e0d4c003851d0a8e146c28b833b00e2128408380b5085207b41f08d5f01fa000a003c0fb035e0d340a5834700a60634000801d08da11c40518033014a00b2001c01d011e2e840cb80030776001c0438cb9193e30cc63d824109ae0e8c44c408785f630dc66b8cd119020904221887f07da3172003ccbf1946318466c8ce119be334c04681fb07da049c1908006805b044c03880870ddd000e67885d6800303ec0d7834d02960634029801d05c20d4c1a380a30002)) (q (ReplayFast.packedGroup 6 0x1d240f14069823201a42ed857907b61a1c0f1419f8506233a0cbc0c507b62dda05bc52500ea14e405b83c704c2067c29d86190bc609cc0cb83f904f3299c0a68792833f01d429c8907122e1fec3cc83750186069c0cf8017029a08b40a98931125e10d46a141978a720fe45338909032e067a139c0c304b60fe442140b799d6031403a853904c209e43fd879916ca02dc0d38d1b0ba6044c15b892f045a22d440380ef0d0606f413985e084f3096c03a8525018a14e429d86190c3e0a5413c8d01016e0efc31282c7075a16dc58242798bc6031403a827901b60aa415b868305350aa65b2823a853709540b681a684f3096c13c82b716ca33a213cc0750a721a0c48c8255034a23ec00b8ce5127109460ba818d058a0b341284043816e010a128cab718e502de5b282c5016d010e2ac80d100862d92126c4b10aa60d44236420f837a131c68741fb9006243c4858381115d021e1b18086837322bc0de8802831f16942d883ac831b196440b87410a221bf20b6c5130879059e1ed889e814722cc051400784a2001a08dc36f1a8d020e0118082821310e41e740ff80b2182a06dc37d1acd0336009829a81770fbc57c40478a5a011a05bc0bb019902761fb885880330fe44864017802e00642fa850d0d2d006600b8731002e059c2b283c50841005e00b816f029a15940c2809308f612dc2104017802e160c086801700ea027423783b1016e0ee429280190a7611b430c84bf049a0c8435c4019859e006205bc88f0841027614380750a72027405b8525031e030c4c9815307760f8429d8c3b195a18640dc85e3089a26341c48a44816f027400b8535031e168428882e0813b032c04e80b70abe359c08d40b784be0a4a04ec07510d216d420885250a7618642f180cb0b42264c2af8b050236054c15b82b1089a0e4c4be81b9061d006603a85250a7618642dd809d04be04241ff8018813b0a1c03a864b0752235422a408991fa100c389401981b6200200bc08902da005c00d8019016e024a044c08900ea03fc292820f03f614ec30c85e30b7609e411a81850b42054c04e818c84f301d449e83e30802139c061899302a6044c25780ef11d60e9c4a241fb83f60f8a107c3b11a36149403a820f127a14ec30c85e30b7609e427389930b8e2d9213cc3fd0815083e06583b9042e0aa41e040ff811221a41f183f301fd07ee1de84d0813b01d404e418d935e10043a640ff84be24a204ec707095e0afc4db4089813a05b400b801b0032022405bc235184a03fc13c408981260434107819500ea07ec044818d0762149405b8a45057e17cc0a9899304be15d20c6c0750a4a14ec30b8cf3031907ee0fd85b4841f14941608093041d0b0603a82351a3606142d08153058214ec30c85e309b612bc4d984010ea10b061e183c91321083e107864b05820ec42cc42c185821662107c3c3079216d41d88990831b097c499891b007a22e204ec18d013a187418c85890c35022633386190bee147c46784c307d206e422f8d0f041e263410681bd0111162603a86670c3213b405b85891019186e30e84ed013a166432543198c3a13b404e83c90632186a30ec09d01250c66522851f0986187412f88af1006234418c461d84be1a4230dc4ed013a097c0498912816f01d4333861719e6147c12f80b68b3301d4292853b0c32162412f89488b1316ec2f186850b11093629285bb08aa192c1c284da831b0274434818d0b321c9a0c6c53911c60f241e58bad049a130c14189a1031a207a302c0cb161a0daa0fdc3b103f517ee2898d6708790b0612f829311f2046c1608b648b6b097c67545998186264c0a9807508e204642eb805f0a4a077459d853a817f02fc6ae819e887b08dc05f843d156d162612f84a488e3175c2c48abb037a11c22c4c589037a23241f888ca8b1733fc4d045899332269226dc9bb08021d72193c4c30c0a18b419384da8afb15f448145758aea01d434183870bc216e425283bd0afb100438445758e2613fe200890c836706cc48140b7837202da00bcab7002d034e06987b507f61e9a22ac9bb119a244c2c58824802f166400b845489db032c30a41e583ca01ca273c7590dbe1c542c5870089a3097c48e416d82da17ea252c1091225128e27f840114ed0f061e0874507ee278a1e0c3c107fa1cca24fc96312a60fd44ca442584be16d4497442184be06d2208c25f0e090fbe12d8a42875315f41ff890104fa231a08dc0cd02da057408d42079546299a066cc73033e033455b411b956e046c0d341b594d6100453a418f84be0e7a0a1c25f07dd04260848802821b063c0c24109915e121c48640db915a121c47e407581b601d4086853904ca15d40a6849d01b6122c03a8755021a14e413285750c3a05bc208833281b7043403a810901b614e404f88b30b060ea2084c109014a22ca084c10902ce08740da40db8842122c251810d00ea050c2588a99040e2adc24f80db02de2b9c212449f9a6e0262212c0bf0431050e2108497021a01d400381428843122c03a842109da13443954421893e1c9a208c2391a6d02f616380bc81b7097c3ce409b81b6026a16bc4b505ad0fb60da88bc875f0aec2c443a9892e01d40a1c25f09490436245814300ea096c086825f0b0621320a1c07504b61092092c37f19f9040629c877c81ef217420186f080eb03dc57680750202) (q (ReplayFast.packedGroup 6 0xad214ac07505620a5412d801706022082183c21b0b9d0c06232830113ae1f2a14ac29505750c0644289d711110b3613082cc85c3098412d877685af096c1308d0a859b096c3bf42cb8bde21aa164c86b07f2224215dc2b105750b0e20382628577096c04e42b5879635a203ec3eb00f90ac64c981df0a72026214dc95900c2208a04cc099017e04a4200820a813302fc04c8016841709846ad4147817e14740a341d9841607620f9c1f3095d07961fd83f9101d00ee01d81e4808702fc02142998f660fe43e3429382ea31ca0a6c14d07ee10043d941f583ea100c1fa873c824b0d6c092429196e220aa13cc28b033509ce4af83ff131d085e10b85051ad508e61aa88a6840f036c103848b075d02fe05f8c25017e168405f823901862c62126c7d907e626b44d984c5135d0866200875e840f122c24b89ac82bb081c2d9815d19760bb465a42078c2613f465c82ef1965057617c82e71991047e4de84c3137d036e06d815d136101c6038811e817f02fc30285d103be005c0c6c18d133a0fdc39740bf817e1c9a0aec2bb057e25ea06dc2bd057e256205fc0cb0aca069c0ae8507047207ec69780bf01b62b6a0fdc1df002d07d639283f712d1078e1728cc2837331d41788c70836706e40d9830b05fe0c145f641d7874211e20dcc1b303720c0417c8c0283732fc41838cba836706cc0dc82fb05fa301a0dccc01060633620dbc4b1062906d63b5849b106506ce65f8cb906122fba09ac20100fe04d20d4c75b07fa28420c9c193036d042e0d9847705d606a203bc07701c9028608580a083672ffc5f384a7181506a66678cc5094e32620cbc4c30c11063620083f30e7905b61ae8986800f001c2b241618eb610044dc40f5875a0b1c25b8341007617740d8806e813b03d4201809c82af055c37483f30dcd055e20083f710c9053636683f30d9504962f185f70d062ef41f24069818a01a2044c24b071e0c5a01acd1d032d006614881d6802f097c00c8035029a049400b890d08020224389414d802e097c47e83f5124d049606581248113053446b401984be005c49d8089003104ce14188b08113005c2928089101600d409985f9121904ce065886907b60ec448d81e30f3e0adc0ab83c30e0d006600b89330032005c499813307fa1c4a099c0350266032c0b64133802e23f401a813302c20ffc4864161802e0ec446b413387f624ca044c25f002e022401a818d02661c4c27f80cb07b60dac0b080130591058606583db06d6036c0b082c8831b097c00b81330e260ff44994173819605ca044c25f0266005c044413384be005c01a83c511ad00d63d8801784be00d429c81a910d204cc0c681b5036609840fd81f5006a06a44348133031a06d40d9826103f6005c20087150dae1bdc38881bd079215520d9c18d006a06e40d4886904e60e7a0c6c18d035200d4061814d184a06cc1ea80e6836706a40c6814d006a21a4587418d826600d40dc81a910d214940c681b3036a09cc13081fb070a12420fdc793002e129430881fa836b04cc08681a88367063401a8207035106360d48035018606341ea8c25053106360d4899302a601d4292803510d214e44c1898d084904ce0dc81a9031a01d401a81b90352052c25d8869043209cc099849100ea06a401a81b910d212ec10c8273036a04ce292890f0266244c318842f04c206cc4684219806a06e40d4814b040f21a41cf41b58a4a0e120c6c175031906a60da825b035106d60da80350a4a01d429c8d1d040e0f543be8a67109e08645194207806a34741034133826624220dac1b9006a06d4149853f04f2093410342958a72027a149c1b9006a01d413982070a4a14e41e8837b037e0adc14a4279837209e401a421d843a0fb20dac1b50a721d8a0dac035037209e425983d1052606d41a78a82852b1fec12a83cb070d09e668e8273040f14e4103427387aa223a0dcc25f037108de1308790837306e447a42198c2e33cc30f856109862ec422c84d88373267c01a8d1d09da0ac20dac51b1a5a2af456a41b3856a1e4a01ac25f0069063625b8c730a2208e411b81f705860b2c00e41858b1633fc433416d81b605b42d0416f87fe204a07ac6e507ea1ba2063c6f107ee221201ac539006a06340d982730432098414d8525006a06340d9827904e608640b7818510c2005c03a853b0c3e031c151857d0372100414a40c78ba617d407a80c7156e0b0c0da421987b6032c10b8d010a260dfc67e8218858306c416484de8563096c2b142a9896e0b1c26f8b9505910a5638a80470e2109e613c81b3052a0c8c01a853904c20a6e09484010f2509e613c829481db0f6c07681e2852b06cc0c680350a72096c1df86e305ae093427541b3806a0a540d9870f080224220d9c0750a4a09cc14a81b305361864430853a853710cc2f1860f095e08b42e54133921e04cc48941b386ee06ca14ac27304f318140c6416182c21f0a139c25b006a06a637183f71a81063e21986fa831b00d41494125858e063c06d8125035102de0ba818d0b8234041668ab6806b149403a80b704e6147406181a7132615fc08c81130a261434116833d0bce15e407480e50772355c01a8017029a06e41bb8a51070a18642ea8938837306e41f18555121509ce12d8261016e149403a8539108a09cc12a81970f5209e2139c3c30a720e1453380c507b6) (ReplayFast.packedGroup 6 0x2d425984b70dea2d342388291030a056c12d86ed1a2e188423f81f2816b077c0cf831504b61bb2059c0970e4e02cc2eb8109016a1bb40cb8184816b175c28b87270166025c3c681370212061405a8299011a0a4424a81df02b1023610f808c816b0c1c2a840b3812e05bc39880d304b2077c5cd40b194ce02fc1054097847a095c04b409b886622ec2788818811b02342ab81ee812f067c05f825d0531023e31580058a12181c28484b9042a34e4079812f06220cbc00282ef0271020e04180bb011e02fc3f2408f810609744a1408393ee020c1fb87568107020c164808f04b21f94150802304cd023e164835d15da26d2045c52b04f1020e0ef88a280cb231401f818080a714a42618b56808b0964130887880731f1412d877280570c845d18878804b224423f888a804700ac1a4802306a60d5c637802500720bdc1778bd2807331b41848bd080570d24011835318e231d40dc82ed17aa31dc0d780e118c6094c622402386ae0d240118353001a086c01585410ab6057401c84a112e20dd416740398056156c011854104420d4c0a7800d0072099425b82230666026c20c403980460d241a9802b02ba156c01c8ba91756011201cc3530ab60d240ae805305da00e2029cb91171e01162a4878d06721a5201cc349035e0d4c01c815d176a2ecc2a4833904a6046406f8c4c8073322c64682ed191d00ae0118025853a08841a4805306a6003410d834f029e06bc012830100720ccc69a80e3023203840ca810504ea0f5c13280450a922e3c54f8b9f15822c6c59b8b51177e0a9c2318091005602ca022c2650a8e0ce437a81ad07b6093466781e319b900e610d805306a6053c1108349004a03f40494025801a356401280e302250096074815d016a0314066801d00720ab42ad854106660454132833902460ecc1dd822b0b91008e1a983490046025c17a40238692041c10d8195051e02c408e80450652007c01282530046019418480830e42322a032cc29170e062c658402385e20bdc01187211919008e178819500450116147834f06920a741ab80e50162047406280c1016a0114075821b00ca30145fe8a5300ba022c05080cd0326007468b82df07c2106c146818b022a09d45e3813517c9022e390825317b90196147834f06920d5c058811d008a041c0458d510b1e019404782ef04a62f7c0d58bd8811f2fec5f98bd709f208143908bda80cb0a3c083834f06920d5c058811d1aa2163c0458045043601945fd8bf309f208141008bdb0d3e2f82032c28f069e0d2414e80e50162047406280c11a9e086c177808f01f6019408a40fb80522f22047c2ef14b2086c03985490672023a032c10702222f246a885910ad6022c0328131063e0c9407d81d312a217945f140b181622f345e582ef179d02c60588c4705ee312a058c2f106123122011c0b105ee008c64240839aa2164c2b38309010631fa04bc3a5012e1ca21bec17d163609be20a837d04de1fc43fb437d8fbe09bc41942b58a720ad2038c48110aa126410d816b014e01c215ac2b5170505d60ba82b086ef0a0c40c431b843605ac1bb4279890e0a0c2b741c7819e071a0bbc197002d00660ad8231037a17c42f085e90b720c6c00c826c829302fc0a482788213042439f894d003a05dc1994163897210ec0b181f683c3143c0f08cf086ef023414a4375852a2e9a0b3c36b02cd06fe1ed857119e206fa154c3db05510dae06282c714790da61e6874286bb0ffc4c04003800610ec5ac42858a522acc1428a8e800704244748002867b2d5414a40478912011a191c2b30cee08520e4cce3067d05664a7819f0bbe2d3425d806d02b207241a143198f7e138c254431787fa1b4a0f9c4c103e50c36261854f0926218a133c3690851021e1af83d2808f011c04341e5881a104a023c267008d05be0f2816f103d05b6673816d14290b2650683f113ed0a6614c83f107e61ed211ec7a3159d08de261846482cf0314311816683430adc383419783be059603a8165054215b410d830d0599050e03681150436050c2a84165813205942ad83b9047a024a0b2c099034200cc0b24125898610bc0cb81250c59068604c883d0125067e6778bba82cb067c2c18164833f0a84104831904b62d342ef83e90591059617083f9046d050e29e81ee8247140426a406b818201aa04cc07502460264094c539028602fc427412383be096c3a580998a72048c04c81231a82096c12f83f70dc5048e0ef825b160e048c1dc855a8247077c12d8129051e048c232819f0342059416641a1851e096c232819f0646031a0cfc19f034104a618b81df04b6147c09482368647048c259822106de13a425f8a5b1a790c6629c83e6862f02fc0abc25b02ad0686333861f0ac218642fb851f131a130c1f4841709b20684246430d84b60c5a11bc25b0e3504a61c28464824704a409180bf061a097c11b41298a72048c18680bf02510c360ef812384b6048c1868ad702460c64292858310ba0aec0a98aed0be6215a091c25f024507261ad81c88247096c13084a315da048a094c40302510c8612d825f10890c6612d8318815f10cc26180ae863b096c557431984c21dba18bc46513ae0c3e1308782824f0df40934147828e114a115c5170455039e06283db01cd06fe16281be86170c74005430181c6188a053c8550436029c68f42b59a3a)))) (q (q (ReplayFast.packedGroup 6 0x176292806c80b301b4130825b0c85015e04a805700b2077c036819700b901660ef8059146a01b4059c25b0cd1016630c85bb00b219e403b813f07e219d202cc1df0aba0164695866c80af0254036819700ae016e036805b00bb096c332405b80da02fc07f405780da065c02b81cd0c32016c2fe80d70ad1016e03681970bee017402d859716d20f64359817509020c3a02bc06d032e18642fb805d00b602cc2cb86b30bee016c5b483d9029e12dc0ef8a71072a01b402b813c829f01b414a81530bee016c02e85970cbe0e5402bc05700b60772059c06d0c320e5432d808500da02fc158864d02a602ca09ec25b0ca103fe13086488167015c02d81d8812b01b404a866104c202fc322409584b601b603680b3029e03fa036c095027a02fc0368257037202ba04ac5d1012904f612e80b307ee191a059c14f00da18ec059806d029e095c31d40ff87ee19fa059c639017e097431b4095834201b60a7806d0d12025433580bf04ba193a04ac14f00da095c344406d829e174405980ff00da017454b8287027a025409f86530cf60a040de8679041a08a464e41bd957e0fec338409580da03fc09e8a9700b2015c02d81bd0cbe09f40e785bf012a0b742bb86c30b0a1acc2a286be837b01b407f813d050e017413f8c6700b2016c2e285bf012a06f432b83f10ca906f602b805b052e076a09ec68107e219fa07fc34f00b603fc09e81c303de06f20e1c05b01fe04f40e1866f050e0a0464a41c380b604f407f8287050632520dec287192904f63a98d27037a04f40e181cb0d31070e02c805b081a149c33982710cf906f607f828703e6016c63283451926107c35584c70d4d03fe0e1806d038e03fa0aec33100e503fe02c805b18ae03fc02d805918b20574355854b050e314a0aec05900b60d1420e8c5481ff016402d80ff18ad04f602c805b0d021aac09f82710a4e1d4a07fc4bf00b2016c1a28c5501fe107c62740ff80b2017402d86810d5604fc35385c50c2212b2036c0b300da04f407f805d00ae016c0e18c1e827b0574059806d03ee015c02d82891836016c02b813d1a963034610834d037a15ec1ce81e283ef02cc1a8828903860574059806d00b2015c60a8c17182207ce2a581ef8d1609f433d41cb88121a8a0aec0b300da0d3c683851700ba015c53f80ff042616b428a805700ba016c60f835706a610fc0e583d8816702cc0ae41e38cfa1a6413f8672839713d46768c1880db01b40aec68d02b906f66a5834d0a6616b41db415d8d1e0fd434d40d788fa25bc2a181cb08fa353402e805b15622d1c06b834f169d053e0a785d102b9068632083f70d41057635e815d053a09ec0a7805d00b61b1429588bf0d8212d410f836c82bb1af432e81bd0c9e057402b805b02aa06842cf81dc837b197435e805700b602fc33581a10b3e1e1c0ed41a1829e068435880770d82017402d82770b2e1b120d0c05700b615ca0a7c1a1029e0fc435041a1829e1aa20aec1df0cd504a604b81970252147c04c8d1d02ba02fc2ac8b650f2a054c0d0415d8a72065c11d815c83730ff431c419f833e0f343a18361167e2a5c315419f833e12ec1b083cd03720b4c1978883085506e60cf8a971135067e2d580cb031707c41fa8026830b0954314418382d60efa081c52b0a5e276a07ac829032e209a064c459020501be160836b01ea0b1c25b80c900dd05fe10d883082df020c0cb80ba810f124c15e808681bb03743ea831702de03743ea80c50b0105be0b787eb168a05fa0b7c2cd024b04940b787eb02fe03444cb81a682ff037404b416f84be077c3d041258da60fdc3e641118a420442060c0c10ed9029e05388a881bb03743f584d7024a037669383df0e320154239801101b904960ef82cd0fd502be0c18025112215b40b7402588ca025c0b78025111612e4589885b000a34b2012c183032e224c0bf8873112a145c2978025024a02bc42d412582de12ec3498895027e0a0c09240258882133c0128d17111905fe0c1819702fe224a0c1c14f0ff5060621884c50c5a18bc31885e3073611aa0bfc247012d05be0b7814f112505be583853902ba222c04b80bd0065059614180b482bb065c3fd415992961df405f825d0fd504fe0ac883b02ba04fc3c4415d817e20ec0acc14f04b623820a7c1390a8104fe0ef825d116904e61ee8096826f2964098cb8f025f0bac5bf412380ea020a030c29b00c21b3a054c259110d01de25880770a0215a203bc4b1026e0854054812307b604d416885a70446170c1ea83df0262146404f812f0a2a091403b41378a12161209acc270445048e09184268263048c05484b10a3204c41118a9b0a121444281803704c6134a098c4b1001a0db2091c4b10c7904761fb875a822b119426388aa8223149c29689da820310e40fb40f781060b6c3e240d38a3204fa063c4c30976034a061c16b0902087201fc0c3132600fc0bf40a78596031c07b85390efa040444c80c7059a029c01940c7818e2264080c1650201031e0638d091121031e1b580c680df01bc1a0409b837a026a07ec2db0e69006e00d8015030503ee0de823306ed03ae11382a081cb224c12c87d681bf2a8454f854881a710cc036834306b60c62059c5170f19025e0598096816b06f405a40c182ca0c7205ac4c304da20641b384ef0c6a10ba059c0b3039a1c9c4a781df033e) (q (ReplayFast.packedGroup 6 0x400d8355171e29646ab800d06960622000c01b0272146428b851d000200bc0518a59177e0154009801503220b8c59b8b8f08c60304041402f8002006c28d80370c0206bc0178a59006203340c940378002146428b8547007608e41328037029d00ee000800f0a32145c01d826508ba17640418497106100ee000800f0a32145c28e8b8f177e2cdc23180bb02de05fa01bc00f0a32147400b817704361fd2000c01b0a3213ec27b85170a3a11d4549802f000229640d180750bb205f41378a388003015400a8000805f151c00d85190a2e146c0d781ab14ba296451c8075005e013c16780db148d00be03a801b069a293c28c85170b3a1a945238a3f0886129c50f401b8036151c1a6802f009e16741a3833a805f146428d82cf003601341a3802f0612043c5bd402f82022ea200dc095009a003c28c851b00360b3c18f802f03f20cd403e8a88805f146428d82cf063e003c18482f7170e0cd403e8a7a803701340188130801f04e428c84fb09ee146c28e81cd001e006c0be800d11b206ac5ad82e30091003e0e6803b009600dc1a3800f005e1144024c137006300c41248a4a80630ba417b8a46805f2a2453d82f7145d003e28c84fb09ee145c0d7834708f2003c0178a8904ca145c28e822109c2117405d402f80620572007c4f709f611e428c8517001e0994270845d0245003e09c85170a36151c58d8a89166e2e3c5cf8451009204ec1538b7f05ce00bc0074037809600ec0e68547006e037c05681af094202445978ba90a3213ec27b85170a3a2e1c23c846100b60992056c0df007600dc0568a53170e0bdc5d440df8076012c01b81cd00c21654056c59d06a604e428b851b08520f840d940618a8e1bbc250806101230d342ce833a80c306bc28c84fb09ee145c28e847900c22e3c13282210176120c0c240618272145c28d85470a3a0bbc1768bb307c2038c21480df004602b402fc2db017500de28c851b0a8e2a0402f8a79059e013c19f8a7b05560bc416a8037145d017e17d8a88809700ec0e6804b00be2ea45448d5703f229642ce810080bf146428b851d00ea09bc5368b111aae1d9a025c03b039a146428b804b00be068c27083471525017e0e6805e8097146428b834701462e3c5448d5708a204bc52c403b839a05cc01d804b00bf146428e80c102a5012e28c84fb09ee145c051869f16b500ee0b9805f039a146428d854700960244070807b009e0b3c030810f0076291a087c30305f6294a030c5190a36151c02f81cd02e6012c04880e100f6013c167834d0a2e018417f82fb01b62e9415d80e3023101860e685170a3614745bd8b79060a0c945be830101c60aec3928061152901ee28c851b0a8e2e1c17d830916ea01ec52540e18272146427d84f70a2e146c1a3817516ea0c0c17f8a4b171606bc1f0847904ca046c1034091809602441a38b8e8123012c02f85190a2e146c2a38ba9171e013c1678b7f05fa036c17c8a5905760c045d9404b80960bdc175817516fd012e025805f0272145c28d8547021e062458d802914b205d40d78b7f166e0b9c152813b001f2ecc1f080e30846038406f8bb915f62b040908091073a003a0c4c5190a36151c5d48a5905ca2dfc03dc2cf00f6033401b81c8821f0bcc17482d900be146427d84f70a3a05d45238b0916fa06bc0718479164e2a5408c8aef08c2043c36d41758a3603340e2417380be146427d84f70a2e146c2a38173059e01ec027817503120bdc066819d1a7206bc01b847919c6099403a833f0106138422e419d947e074c51c419594ce0fcc013417380be151c0b98195009e05d41748188832b146428b851b01b605dc24f41899636074c5a841759616074c5a141739612074c5a041538a32145c28e837c829f145c2668587177d04e628d83a3012d04b6060826e82030bf45bf403b86122dea002c08f0c560a7c01d8004814b0294061405d812a0172011c0230541030e2b680c3077d03b65aa83e0804b0b14080400f804a003a054c0250259001625c80050615025605481df027202a40ca8095019603b4130825d126e0fec47f817300862baa04ac13904c2097404a8910827302a407f80d79a5e032c28540a9815209642ad8138812b0fcc04a40a981ae09641308095015204e604a80b387e202ba054c3db0c4d0256130809503be04f4054409584ba025412c8847097a02ca04ac26104ba24ac04a819c8167098412e819d1255025612e8259108e098449581950a0e14cc29889150e7202cc09c892305260b6c04a84b1047221d204ac48f031206544948225012a322209cc26104ba24ac29880b3090a10c4299850702a6097412c8915108e11a42f685e30892069c15f80cb1209035e1ef813881670974492409597ee08444024047808e1f4404a82591111025602387d103be0252023c0b3140a349c06b85d11396280c4f38d1713f2011c4ff413d871603fe2e8809681af02fc444858316a502ce05f886e812b097449640818a6a0202036c0a90f9d0116053825901b900e6022803880bb1b5412d86c680b7088405d40598ebe1d6c261876080af12d41c8835109c90096036825f012a015c012806d017e02cc2c18094804b0254012805783be0162012c06d04b6015c02e8095032e016c05f80d702e2057c03689f507920f2c33181bf0049035e05f806d00ea0cf429d83c90cc5) (ReplayFast.packedGroup 6 0x4ca095c12b008d04c6001811c825f025404c40d387f6034a06ac095011901a604a80d280c70254067402b8056035404a825700c602fc232400d801a01a2040c00d0101005e00680168257003410c4059801a0162081c00d020504a60068158822b003408a40e5801a039207bc00d01ed03f600680fc824b00342ff4083801a020a091c00d03e90486006816c823f0034139411d801a063208dc00d0b0d045e0068178821f0034592410b801a2cc2084c00d163d041e006863e8203003443c40ff801a256207cc00d10bd03d6006895e81e7003447f40e9801a261a071c00d12e90386006874681bf00343af40db801a1b8206cc00d107d035e006886c81ab00344a340d3801a1f5a067c00d0fd90336006882e8187003450a40c1801a262205dc00d13b502c60068a18815b00344df40a3801a22aa050c00d0e2d02760068702813300343c74091801a1d82046c00d0f5d021e0068828810b00343fb407f801a1daa03cc00d0de50196006878080c700343f34051801a1cd2027c00d0f79011e00689bc8057003400a811d001a0054015800502d100ae049800d00561d6c01f807d130900fe006883d167a0202015c00d005628440838aed02c100ae006841b019e06a2007c00d044200dc0074029801a22ac11b80a6803f02fc01f400b8a860d3c146800a800b2bb43988005008e007c04a8150803f00145768047059e077c39885d108360734083828f00ca068c6358b8100f201342c985910ace15ac0158c2300fe018c014801f18fa18345f8402b9702355c01581e917e231f40288ca0800b12e40278695051a0012032c06d00ca355c08b4069812a021c0348aed008e1cc44294069810e08fc042806914cd021611f8087010a00c40484085847e0212043c08d047e02042ad83b907b601d40ca8081012a0a8404c807b04121fc43d7808701b9026603d804881230ffc0f8408d847e024c042c1d103290206596801507e6156c1ed89b080fb0fd400a40018002051a03dc001035901d600081c080db00040cc406180021e3202fc00108b5016e0008cf680ab0004157404b80021322015c00103d5005e2978734801b003400b802b003b12dc0008b6c801b003400e802b052a057c0b881bf03f60074015800d052a05ac025400d812e0074015829502d6005c03a81fb00aa013422782a11a1a003402d834b068a0d1c085808480b710a41a980a080ab363c00b404f80021a4a026c0010a91012e019859a803b01d40fd808503f614e41df804b061e025400e881101b900760fd8085009614e4187851f00ea14ec30b8cf30c3e0a8c04a802b018601dc04f82e1003a2d742638467049e34f200ec4b1086e2e745728d3b08ae04d40a28d39003a03cc0a0804d0072148c07c404d800234ec22b801d028210dc0f680d30a6a075c04080d5075603a2025c53903f60f0c16b83a3007100ae025802b0a7200dc058404b80960264062804b025202641ed8acd00d2132a025c02b0a72095405f81a48057096c01540498002160c14e8d4f1949011e00085db19ee2a34196403787e60052015c1df0056065c44c849d113a275c232403587ee0052015c583005500be1f880148057077c0604027830223ba00ac01500562dbc07f8015802a009c01780bf04b6160c0cb887f0092150c01780bf0056160c442819710fe011c01b80f1006a21641ff8864806f02fc01580af056a0d8c2f58036809302fc442802b06361fcc023883904660a0c05a8464806f025c526858d110100be04a825b03be1dd2013c095002a009c05f8796802b00541958aed166100560158015140200bc04f89ee805f00bc495825704ba221c05f87ce805f011c01788dd0466005450084b3005633ec4fe8433011a20b424385bd072e077c443815b089620d44ce4015800200544f784b70d26011c4fe84c3005600544f78109105a022c46e40138926004a00ac493008e00ac01b802f002a23744438231105a011c0b289fc806f031c4fe402f800200ac0d68b3d13dd00ae01b802f00561744013403b80022b7201bc02f005600dc4908257015d00de1fe802f00561ba412b870a8063000444b402f806204f40158887005e096439887ce805f04f40178031006e27bc416802b110e011c24989fd02b614ac25785e3064d00de09e802b006201b4018813d006e25a401d89e50552063201dc031027a2c7201bc031027a100c39e40318056055c018825b00562c1a018c02f093a00c4015825b013a000402384b706d21a4c438883907860a0c16180d880630264015887c805f04f4018802f140202644f6402f805e096c09e802b0b0601b2018c13d0062280403b8b1e8063096c017c02b027a2214443809910fe00ac03b8b06802b02fc00a402b805602fc00a80d7017e02540a6401b817e006a015c1df017e02543cb401b812a049200ac0950f9d004e063883c801f047c4dc40018002145c28d851d03290006150800106aa005400780130002006c28c84fb09ee145c23c82650bb213840158a4b170e0034030807a8057146428b801304ca003c110802a802b003c009800100360d540d78a4b05de0d2c529400f8026003c28c85170346176403a81b48027004c00d812b14b1004e000800f0272146428b851d002600541aa8b8f0056086c07a82db02de20c2015c1390a2e147402f802a802b13ec27b8b5a8027))) (q (ReplayFast.packedGroup 6 0x30e2006c001000e060c00140098002001c001800500c206c4004800700060944002400b800e000c0008005002e00fc427400983c2137c0c180ec800f001c00a801707e2000c000800502ce1fea003c01700860012001c0170002001400180070076079c0ea4007800a031404a8019017e168407385fb00f1000e00b8001047e00340ea4001800a2bb400a8029002a001c05980011b1e016c0854001801600140308015006a000c00083f101860334004802107ea18b407185bb004e34ac077858d01022d84279400b802a01b41f8813e80070004002800b10ee020457984b30006003c11085a9005612fc017829f016204fc13d809a801f00bc034400b802e00142b68032800715b401780cc800300042c1800a80030044036800b010600ac21a8007000a018408884cd0236003c001808100b22f0429b801702860314035804d187a08bc12085a3190e0dcc000400f800a002c0098071001d004e008811b099a0dc4090805919b900465768004801f00cc00b400b8016003c2b684b9000a01841918010801f002c037800b0106001c002806100ba004c5aa84cd0236321c00782b30cee080a007c08300ba0014030800f199e0b6c0808155010d004e0028061000e34ec171800b0023000c04a800f810601740028061005a03dc0338ccf06963322001c0030009002e0058011000e020c040800500c20254022803901ca033c07b81e4801701640418007000a15b409680810862018422385e10bd2025401c8cf306b2033c025800b01ca00f400b80490131001e0038005803a00dc00b800f000a004c027400581260012007c005003e025c150829d004610a401583a30412003c13d835b06962dcc078801b09ba180c679811f002a014c1f980ac80370254018801b0b060012018c01d00ca014400dc01b012d00760ef8004803700c4002801d0036029c006812a8063011c1ff80e8800b001400b401f801a025a002c005047e0652002c01f000a00c406c400580260104002810c803f00dc05f801f009f0254039804e803f09a401b81170296007c05f8063025208cc05f809500fe02d4015401f803e0652028c09700ee017a010c3f701c1007e02880170042007a028c0bf012a013c03a801700a2025a03ac0bf00e70ffc046406d8092005a033c0dd06be0232030c2471a3a005a026c02b010a028c06c811501f500fe06880b6806f00dc06b4031817e04ba00cc0310032042a018c0610033004c00a83f5001a0062009c03f000b0124002828b0092004c01883730af100c602480050026067c00a854300da061c040804d033608b40818031005610cc1da862f07ea019a026c049000a067c00a854300da061c04081bb005610cc018804d05ba18c41fa80f50182014c0744013802a0fd41f980ad0056150c03681870102011c00980fe80cf030403e8a4101e50136255831300f90126030810a80530fc40584011802200a40fe804900b6046c2668bc080930134014c011010202fc398805f010a00a403d801680230044398804880bf003400b4011802201360ef81fd01060204005812d0b9a17a41ac8095009704b4032822f048500b606e84c5019d004600280168017174400b800b085200b43fe8010805b0d140334011815604640058429000a013419b802c8017008c05580110232002c04440118156012c1a7806702260d2421683b900ee001408c805f00e60044082807507be0202025c0ab0226001408c842902f600441508d3500950226150804d03d203aa03ec0e90986030203cc0d3011901be04f801680bb122424780dc80b3020c2418080806b043c0588409017500a6014803480af06dc052405587b601ba01dc03b014e005401780af002e0fd407c805186de015a01dc0150056028c01d8081002e0fcc1fa80d701f2009c063404181f20ffc06b403b811e01f407c40358056036404580a2804f02f424980808033032407c401782460054084811d07b601bc040802700320fdc028809d06f208cc00b8493111e037a00bc02b0102006400b811d0212063c15b8a3d019601e402e85af04ae036c39880a0804f00ec08e8027021200d411a81df02920f6c0658216806b00d403c80df023a000c0408493005610cc00c8051020e150c18f83830212106c048805900820ae402a85e1088e056c02d80da80ab33cc13b805301120f92020c529092610cc22287bf134e0c342f0836503fe33cc029854d0152092a00cc027023a042430a83cd00820dec1b085350246049c00c80b900a9006608e8109002a0fdc06a808106c20adc04e802b01fa067c05080db003221a403c40fd82120474091801507ee027407e802b01aa02041b082b70c2a02ac0ef807904620e6406d806700b503f608e8109068a21ea06ac11d02120d841638122804f009c09140c9817e0352013c027023a03f4041810901920da41b08081056e0054241826b07ee178406d809d012209dc107802a8193020c0988081090604940154027823a000c08e80830212020409983cd06c20adc00a83f7012204d424181090192009a092c01507ee0244092828500a104ce0408083026600541fb8051002a0fdc241840f004e04d601d80de826700d404840fd824600c40918083023a042400a83f7013a024409980df00be15b40cf80a11a6603f413f88c0826700541fb8091010604c437c80810302) (q (ReplayFast.packedGroup 2 0xe2c00040038ba200060028003000e09440018009000a0154000818a8013001c001800504a2001c0018057000e002c01d80010012001403083710242003400a810f0832335c12b8404801b00240018007097200140068025001e0e340b188e8801f04841b880150016001c01d800500c2043c20c8c830482) (ReplayFast.packedGroup 0 0x400180968003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21709 : (runProg 6 (evenMask 217) (s21709,get4 s21709 0) p21709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h64 h76 h80 h87 h91 h94 h100 h103 h109 h116 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s21709 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5236,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),(R Z5835 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6874,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3824⟩,⟨⟨(R u7 Z338 7),(R Z5392 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u27 Z1560 27),Z6082,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2668,Z7557,Z2668,Z2668⟩,Z4443⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5607 u127 127),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1833 36),Z6352,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u121 Z2954 121),Z4976⟩,⟨⟨Z914,Z5745,Z914,Z914⟩,⟨(R u121 Z2123 121),(R Z6624 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3425,Z5086⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5274,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1226,Z5860,Z1226,Z1226⟩,⟨Z2472,Z6979,Z2472,Z2472⟩,Z3863⟩,⟨⟨(R u65 Z427 65),Z5409,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z6164 u116 116),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u36 Z2685 36),(R Z7710 u116 116),(R u36 Z2685 36),(R u36 Z2685 36)⟩,(R Z4643 u109 109)⟩,⟨⟨(R u7 Z714 7),(R Z5625 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,Z6408,Z1925,Z1925⟩,(R u57 Z3020 57),(R Z5008 u117 117)⟩,⟨⟨(R u28 Z981 28),Z5768,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2217,(R Z6668 u116 116),Z2217,Z2217⟩,Z3528,Z5124⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5341,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1302 28),Z5984,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2560,Z7179,Z2560,Z2560⟩,Z4115⟩,⟨⟨(R u76 Z477 76),(R Z5534 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1743,(R Z6226 u116 116),Z1743,Z1743⟩,⟨Z2826,Z7816,Z2826,Z2826⟩,Z4723⟩,⟨⟨(R u65 Z840 65),(R Z5642 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1975 u110 110),Z6462,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),Z5037⟩,⟨⟨Z1044,(R Z5789 u109 109),Z1044,Z1044⟩,⟨Z2248,(R Z6712 u116 116),Z2248,Z2248⟩,Z3596,(R Z5157 u109 109)⟩⟩,⟨⟨⟨Z267,(R Z5372 u127 127),Z267,Z267⟩,⟨(R u28 (R u27 Z1403 27) 28),Z6032,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2623,(R Z7393 u116 116),Z2623,Z2623⟩,Z4263⟩,⟨⟨(R u76 Z581 76),Z5570,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u103 Z1808 103),(R Z6294 u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2914,(R Z7851 u116 116),Z2914,Z2914⟩,Z4935⟩,⟨⟨Z895,(R Z5725 u109 109),Z895,Z895⟩,⟨Z2044,Z6524,Z2044,Z2044⟩,Z3335,(R Z5056 u127 127)⟩,⟨⟨Z1105,(R (R Z5819 u109 109) u117 117),Z1105,Z1105⟩,⟨(R Z2289 u100 100),Z6822,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3775,(R Z5182 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5241,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,Z5841,Z1182,Z1182⟩,⟨Z2402,Z6882,Z2402,Z2402⟩,Z3829⟩,⟨⟨(R u7 Z342 7),(R (R Z5396 u109 109) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z6094 u116 116),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u36 Z2672 36),(R Z7586 u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4463⟩,⟨⟨Z653,Z5611,Z653,Z653⟩,⟨(R u36 Z1837 36),Z6370,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u121 Z2958 121),Z4982⟩,⟨⟨(R u27 Z926 27),(R Z5752 u127 127),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u46 Z2154 46),Z6636,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3445,Z5108⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5283,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5869 u117 117),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z7017,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3880⟩,⟨⟨Z436,Z5415,Z436,Z436⟩,⟨(R u65 Z1689 65),Z6178,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7784,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4667⟩,⟨⟨(R u7 Z722 7),(R Z5629 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,Z6422,Z1931,Z1931⟩,(R u57 Z3030 57),Z5014⟩,⟨⟨Z989,Z5772,Z989,Z989⟩,⟨Z2224,(R Z6682 u116 116),Z2224,Z2224⟩,Z3545,(R Z5140 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5345,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6000,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2584 u58 58),(R Z7276 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4167⟩,⟨⟨(R u76 Z481 76),(R Z5543 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1756,Z6240,Z1756,Z1756⟩,⟨(R Z2850 u39 39),(R Z7825 u116 116),(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z4908⟩,⟨⟨(R u65 Z849 65),(R (R Z5649 u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6476,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z5041 u127 127)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5794 u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u36 Z2256 36),(R Z6729 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3658,(R Z5166 u109 109)⟩⟩,⟨⟨⟨Z290,(R Z5378 u117 117),Z290,Z290⟩,⟨Z1447,(R Z6042 u80 80),Z1447,Z1447⟩,⟨Z2637,(R Z7458 u80 80),Z2637,Z2637⟩,Z4303⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5580 u127 127),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u36 Z1821 36),(R Z6306 u80 80),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z2928 u128 128),(R Z4944 u109 109)⟩,⟨⟨Z902,(R Z5730 u109 109),Z902,Z902⟩,⟨(R u103 Z2058 103),Z6580,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3372,Z5067⟩,⟨⟨Z1118,(R Z5823 u109 109),Z1118,Z1118⟩,⟨(R u46 Z2300 46),Z6856,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3783,(R (R Z5189 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5260 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1200,(R Z5848 u117 117),Z1200,Z1200⟩,⟨(R Z2423 u39 39),Z6923,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3837⟩,⟨⟨(R u1 Z389 1),Z5400,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1611 28),Z6124,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2677,(R Z7632 u116 116),Z2677,Z2677⟩,Z4535⟩,⟨⟨Z683,Z5615,Z683,Z683⟩,⟨Z1871,Z6382,Z1871,Z1871⟩,(R u121 Z2962 121),Z4986⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5760 u127 127),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z2185 u110 110),(R Z6648 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3470,Z5116⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5298,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1242 57),Z5956,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2509 57),Z7115,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3884⟩,⟨⟨(R Z461 u12 12),Z5512,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1700 65),Z6188,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2809 126),Z7798,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4687⟩,⟨⟨(R Z779 u12 12),Z5633,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1954,Z6432,Z1954,Z1954⟩,(R u121 Z3046 121),Z5022⟩,⟨⟨Z1008,Z5777,Z1008,Z1008⟩,⟨Z2238,Z6692,Z2238,Z2238⟩,Z3564,Z5148⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5349,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6008,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R Z2607 u116 116),(R Z7298 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4191⟩,⟨⟨Z485,Z5552,Z485,Z485⟩,⟨(R Z1760 u100 100),Z6260,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2884,Z7833,Z2884,Z2884⟩,Z4915⟩,⟨⟨(R u65 Z856 65),Z5710,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z6486 u116 116),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R (R Z3234 u61 61) u64 64),(R Z5046 u127 127)⟩,⟨⟨Z1079,Z5799,Z1079,Z1079⟩,⟨(R u76 Z2272 76),(R Z6786 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3689,(R (R Z5171 u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5382 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6052,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2659,(R (R Z7472 u80 80) u116 116),Z2659,Z2659⟩,Z4379⟩,⟨⟨Z609,(R Z5585 u127 127),Z609,Z609⟩,⟨(R u36 Z1825 36),(R Z6324 u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z2941 57),Z4949⟩,⟨⟨Z906,(R Z5734 u117 117),Z906,Z906⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z6596 u116 116),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,Z3378,Z5078⟩,⟨⟨(R Z1127 u94 94),(R (R Z5827 u109 109) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6861 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3789,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5265,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1207,(R Z5852 u127 127),Z1207,Z1207⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6965,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3859⟩,⟨⟨(R u65 Z418 65),Z5405,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6148,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2681,(R Z7671 u116 116),Z2681,Z2681⟩,(R Z4619 u127 127)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5619,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1895 u39 39),Z6392,(R Z1895 u39 39),(R Z1895 u39 39)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5004 u109 109)⟩,⟨⟨Z973,(R (R Z5764 u109 109) u117 117),Z973,Z973⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,Z3505,Z5120⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5332 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1271 121),Z5974,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2541 121),Z7164,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4059⟩,⟨⟨(R u76 Z470 76),(R Z5517 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u36 Z1715 36),Z6208,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u126 Z2816 126),Z7808,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4703⟩,⟨⟨Z811,Z5638,Z811,Z811⟩,⟨Z1969,Z6446,Z1969,Z1969⟩,Z3071,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),(R Z5784 u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2242,(R Z6702 u116 116),Z2242,Z2242⟩,Z3589,(R Z5153 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5365 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z6022 u116 116),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R Z2612 u116 116),Z7342,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4235⟩,⟨⟨(R Z515 u12 12),(R (R Z5562 u109 109) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1765,Z6278,Z1765,Z1765⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7844 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4930⟩,⟨⟨Z879,Z5715,Z879,Z879⟩,⟨(R u103 Z2024 103),Z6508,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3321,(R Z5051 u117 117)⟩,⟨⟨(R Z1099 u54 54),(R Z5815 u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2280,(R Z6804 u116 116),Z2280,Z2280⟩,Z3742,Z5178⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5388,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1498 u94 94),Z6070,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2663 u116 116),Z7503,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4411⟩,⟨⟨Z623,Z5601,Z623,Z623⟩,⟨(R u36 Z1829 36),(R Z6340 u80 80),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u121 Z2950 121),Z4968⟩,⟨⟨Z910,Z5738,Z910,Z910⟩,⟨(R u57 Z2095 57),Z6606,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386,Z5082⟩,⟨⟨(R u7 Z1137 7),(R (R Z5831 u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6867 u116 116),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3805,Z5222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5237,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),(R (R Z5836 u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6876 u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3826⟩,⟨⟨(R u7 Z339 7),(R (R Z5393 u109 109) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u27 Z1566 27),Z6084,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u36 Z2669 36),Z7558,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4451⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5608,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u36 Z1834 36),Z6356,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u121 Z2955 121),Z4977⟩,⟨⟨Z915,(R Z5746 u127 127),Z915,Z915⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,Z3427,(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5275,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1229 u72 72) u87 87),(R Z5864 u117 117),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2485,(R Z7014 u116 116),Z2485,Z2485⟩,Z3866⟩,⟨⟨(R u65 Z428 65),Z5410,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,Z6168,Z1659,Z1659⟩,⟨(R u36 Z2686 36),(R Z7728 u116 116),(R u36 Z2686 36),(R u36 Z2686 36)⟩,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z5626 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u46 Z1926 46),Z6414,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z3021 57),Z5009⟩,⟨⟨Z982,Z5769,Z982,Z982⟩,⟨Z2220,Z6672,Z2220,Z2220⟩,Z3530,Z5125⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5342,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5988,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2576,(R Z7193 u80 80),Z2576,Z2576⟩,Z4127⟩,⟨⟨(R u76 Z478 76),Z5537,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1744,Z6232,Z1744,Z1744⟩,⟨Z2827,(R Z7817 u116 116),Z2827,Z2827⟩,(R Z4727 u127 127)⟩,⟨⟨(R u65 Z843 65),Z5645,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1976 u110 110),Z6466,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5038 u117 117)⟩,⟨⟨Z1049,(R Z5790 u109 109),Z1049,Z1049⟩,⟨(R u36 Z2250 36),Z6723,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3620,(R Z5161 u117 117)⟩⟩,⟨⟨⟨Z268,Z5373,Z268,Z268⟩,⟨(R u28 Z1407 28),Z6036,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2632,(R (R Z7421 u80 80) u116 116),Z2632,Z2632⟩,Z4275⟩,⟨⟨(R u76 Z587 76),(R Z5571 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6296 u80 80),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2920,(R Z7852 u116 116),Z2920,Z2920⟩,Z4939⟩,⟨⟨Z897,(R Z5726 u109 109),Z897,Z897⟩,⟨(R u36 Z2047 36),(R Z6526 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3351,Z5062⟩,⟨⟨Z1108,(R Z5820 u109 109),Z1108,Z1108⟩,⟨(R u46 Z2296 46),Z6823,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3776,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5243 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1195,(R Z5842 u127 127),Z1195,Z1195⟩,⟨Z2404,(R Z6883 u116 116),Z2404,Z2404⟩,Z3830⟩,⟨⟨(R u7 Z343 7),Z5397,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),Z6100,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R u36 Z2674 36),(R Z7616 u116 116),(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z4467 u127 127)⟩,⟨⟨Z654,Z5612,Z654,Z654⟩,⟨(R u36 Z1838 36),Z6374,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u121 Z2959 121),(R Z4983 u109 109)⟩,⟨⟨Z940,(R Z5753 u109 109),Z940,Z940⟩,⟨Z2164,Z6638,Z2164,Z2164⟩,Z3446,Z5109⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5285 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1233 u72 72) u87 87),(R (R Z5871 u117 117) u127 127),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7024,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3881⟩,⟨⟨Z440,(R Z5417 u127 127),Z440,Z440⟩,⟨(R u65 Z1692 65),Z6180,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7791,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4671 u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5630 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u46 Z1933 46),Z6424,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u57 (R u27 Z3031 27) 57),Z5016⟩,⟨⟨Z997,(R Z5773 u127 127),Z997,Z997⟩,⟨Z2230,(R Z6684 u116 116),Z2230,Z2230⟩,Z3546,Z5141⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5346,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1339 u94 94),Z6002,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7285 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4171⟩,⟨⟨(R u76 Z482 76),Z5544,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1757,Z6244,Z1757,Z1757⟩,⟨(R u103 Z2857 103),Z7827,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4911⟩,⟨⟨(R u65 Z851 65),Z5650,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6478,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,Z3231,Z5042⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5795 u109 109) u127 127),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u36 Z2259 36),Z6757,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3661,(R (R Z5168 u109 109) u117 117)⟩⟩,⟨⟨⟨Z291,Z5379,Z291,Z291⟩,⟨Z1461,(R Z6044 u80 80),Z1461,Z1461⟩,⟨Z2639,(R (R Z7466 u80 80) u116 116),Z2639,Z2639⟩,Z4307⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5581 u117 117),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u36 Z1822 36),(R Z6308 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2929 u116 116) u128 128),Z4945⟩,⟨⟨Z903,(R (R Z5731 u109 109) u127 127),Z903,Z903⟩,⟨(R u103 Z2059 103),Z6584,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3373,Z5071⟩,⟨⟨Z1121,(R (R Z5824 u109 109) u117 117),Z1121,Z1121⟩,⟨(R u46 Z2304 46),Z6857,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3784,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5261,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1203,(R (R Z5849 u117 117) u127 127),Z1203,Z1203⟩,⟨(R Z2425 u39 39),Z6926,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3839⟩,⟨⟨(R u1 Z392 1),Z5401,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1612 28),Z6136,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u36 Z2678 36),Z7655,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4571⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5616 u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1879,Z6384,Z1879,Z1879⟩,(R u121 Z2963 121),(R Z4987 u117 117)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5761 u109 109),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z2186,Z6650,Z2186,Z2186⟩,Z3471,Z5117⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5301,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5964,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2512 57),Z7148,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3885⟩,⟨⟨(R Z462 u12 12),(R Z5513 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1701 65),Z6192,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2812 126),Z7799,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4691 u127 127)⟩,⟨⟨(R Z781 u12 12),(R Z5634 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1957,Z6436,Z1957,Z1957⟩,(R u121 Z3047 121),Z5026⟩,⟨⟨(R Z1017 u92 92),(R Z5778 u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2239,(R Z6694 u116 116),Z2239,Z2239⟩,Z3566,(R Z5149 u109 109)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5350,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z6010,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R Z2608 u116 116),Z7334,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4199⟩,⟨⟨Z486,(R Z5559 u109 109),Z486,Z486⟩,⟨(R Z1761 u100 100),Z6268,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2885,(R Z7838 u116 116),Z2885,Z2885⟩,Z4918⟩,⟨⟨Z864,Z5711,Z864,Z864⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z6488 u116 116),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R (R Z3235 u61 61) u64 64),(R Z5047 u117 117)⟩,⟨⟨Z1082,Z5800,Z1082,Z1082⟩,⟨Z2274,(R Z6788 u80 80),Z2274,Z2274⟩,Z3718,Z5172⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5383,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6056,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2660 u116 116),(R Z7479 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4387⟩,⟨⟨Z615,(R Z5586 u127 127),Z615,Z615⟩,⟨(R u36 Z1826 36),(R Z6328 u80 80),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u57 Z2946 57),Z4950⟩,⟨⟨Z907,Z5735,Z907,Z907⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,Z3382,Z5079⟩,⟨⟨(R Z1128 u94 94),(R (R Z5828 u109 109) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6863,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3791,(R Z5200 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5266,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1219,Z5854,Z1219,Z1219⟩,⟨Z2454,Z6973,Z2454,Z2454⟩,Z3860⟩,⟨⟨(R u65 Z421 65),Z5406,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6152,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u36 Z2682 36),(R Z7685 u116 116),(R u36 Z2682 36),(R u36 Z2682 36)⟩,(R Z4623 u109 109)⟩,⟨⟨(R u7 Z707 7),(R Z5621 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1897 u39 39),(R Z6394 u116 116),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u126 (R u121 Z2997 121) 126),Z5005⟩,⟨⟨(R u28 Z975 28),(R Z5765 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2194,Z6660,Z2194,Z2194⟩,Z3519,Z5121⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5333,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1279 121),Z5976,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2542 121),(R Z7168 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4071⟩,⟨⟨Z472,Z5518,Z472,Z472⟩,⟨(R u36 Z1723 36),Z6212,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2818 126),(R Z7810 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5639 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1971 u110 110),Z6448,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z3092 u58 58) u64 64),(R Z5033 u109 109)⟩,⟨⟨Z1023,(R (R Z5785 u117 117) u127 127),Z1023,Z1023⟩,⟨(R u36 Z2244 36),(R Z6704 u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3591,Z5154⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5366,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z6024 u116 116),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2613,Z7385,Z2613,Z2613⟩,(R Z4239 u117 117)⟩,⟨⟨(R u76 Z523 76),(R Z5563 u109 109),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u36 Z1773 36),Z6284,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7847,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4932⟩,⟨⟨Z882,(R Z5717 u109 109),Z882,Z882⟩,⟨Z2030,Z6512,Z2030,Z2030⟩,Z3323,(R Z5052 u117 117)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5816 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u76 Z2281 76),Z6811,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3754,(R Z5179 u117 117)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5389 u127 127),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1553,Z6074,Z1553,Z1553⟩,⟨(R Z2664 u116 116),Z7542,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4419 u127 127)⟩,⟨⟨Z625,Z5602,Z625,Z625⟩,⟨(R u36 Z1830 36),(R (R Z6342 u80 80) u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u121 Z2951 121),(R Z4971 u109 109)⟩,⟨⟨Z911,Z5741,Z911,Z911⟩,⟨(R u121 Z2112 121),Z6610,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3388,Z5083⟩,⟨⟨(R u7 Z1139 7),(R (R Z5832 u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6868,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3806,(R Z5227 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5239 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),(R (R Z5837 u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2370 46),Z6877,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3827⟩,⟨⟨(R u7 Z340 7),(R Z5394 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1568,Z6086,Z1568,Z1568⟩,⟨Z2670,(R Z7559 u116 116),Z2670,Z2670⟩,(R Z4453 u117 117)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5609 u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1835 36),Z6360,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u121 Z2956 121),Z4980⟩,⟨⟨Z916,(R Z5748 u117 117),Z916,Z916⟩,⟨(R u46 Z2149 46),Z6632,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3441,Z5105⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5276 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1230 u87 87),Z5866,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7015,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3868⟩,⟨⟨(R u65 Z430 65),(R Z5412 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),Z6172,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2731,(R Z7774 u116 116),Z2731,Z2731⟩,Z4655⟩,⟨⟨(R u7 Z719 7),(R Z5627 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1928,Z6416,Z1928,Z1928⟩,(R u57 (R u27 Z3022 27) 57),Z5010⟩,⟨⟨(R u28 Z984 28),(R Z5770 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2222,Z6674,Z2222,Z2222⟩,Z3531,(R Z5126 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5343,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1322,Z5996,Z1322,Z1322⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7200 u80 80) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4139⟩,⟨⟨(R u76 Z479 76),(R Z5538 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1746,(R Z6234 u80 80),Z1746,Z1746⟩,⟨Z2830,(R Z7821 u116 116),Z2830,Z2830⟩,(R Z4731 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5647 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6468,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u126 Z3197 126),Z5039⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5792 u109 109) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u36 Z2253 36),Z6725,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3645,Z5163⟩⟩,⟨⟨⟨Z269,(R Z5374 u109 109),Z269,Z269⟩,⟨(R u28 Z1409 28),Z6038,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2634,(R Z7425 u80 80),Z2634,Z2634⟩,Z4291⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5576 u127 127),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u36 Z1819 36),(R Z6300 u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2925 u116 116) u128 128),Z4941⟩,⟨⟨Z899,(R (R Z5728 u109 109) u117 117),Z899,Z899⟩,⟨(R u36 Z2049 36),Z6532,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3352,Z5063⟩,⟨⟨Z1114,(R Z5821 u109 109),Z1114,Z1114⟩,⟨(R u46 Z2297 46),Z6824,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3778,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5246 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1197,Z5845,Z1197,Z1197⟩,⟨Z2407,Z6905,Z2407,Z2407⟩,Z3833⟩,⟨⟨(R u7 Z344 7),Z5398,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z6108,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2675,(R Z7625 u116 116),Z2675,Z2675⟩,(R Z4523 u109 109)⟩,⟨⟨Z657,(R Z5613 u117 117),Z657,Z657⟩,⟨(R u36 Z1839 36),Z6376,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u121 Z2960 121),Z4984⟩,⟨⟨Z947,Z5754,Z947,Z947⟩,⟨Z2177,Z6644,Z2177,Z2177⟩,Z3447,(R Z5111 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5290 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R Z5872 u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z7026,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3882⟩,⟨⟨Z459,Z5510,Z459,Z459⟩,⟨(R u65 Z1694 65),Z6182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7792 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4675⟩,⟨⟨(R u7 Z725 7),(R (R Z5631 u109 109) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,Z6428,Z1937,Z1937⟩,(R u57 Z3032 57),Z5018⟩,⟨⟨Z999,Z5774,Z999,Z999⟩,⟨Z2236,Z6688,Z2236,Z2236⟩,Z3550,Z5142⟩⟩,⟨⟨⟨Z141,Z5347,Z141,Z141⟩,⟨(R (R Z1340 u92 92) u94 94),Z6004,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7288 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4175 u117 117)⟩,⟨⟨Z483,(R Z5550 u127 127),Z483,Z483⟩,⟨Z1758,Z6248,Z1758,Z1758⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7828 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4913 u109 109)⟩,⟨⟨(R u65 Z853 65),(R Z5652 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6480,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R (R Z3232 u61 61) u64 64),Z5044⟩,⟨⟨Z1076,Z5796,Z1076,Z1076⟩,⟨Z2269,Z6759,Z2269,Z2269⟩,Z3663,(R Z5169 u109 109)⟩⟩,⟨⟨⟨Z293,Z5380,Z293,Z293⟩,⟨(R (R Z1469 u30 30) u61 61),Z6046,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2655,(R Z7469 u80 80),Z2655,Z2655⟩,(R Z4311 u127 127)⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5582 u117 117),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u36 Z1823 36),(R Z6316 u80 80),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2930 u116 116) u128 128),Z4946⟩,⟨⟨Z904,Z5732,Z904,Z904⟩,⟨(R u103 Z2064 103),Z6588,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3375,Z5075⟩,⟨⟨(R Z1124 u94 94),(R Z5825 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2310,Z6858,Z2310,Z2310⟩,Z3786,(R Z5192 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5262,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1205,Z5850,Z1205,Z1205⟩,⟨(R Z2427 u39 39),Z6929,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3854⟩,⟨⟨(R u1 Z398 1),(R Z5402 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,Z6138,Z1614,Z1614⟩,⟨Z2679,Z7657,Z2679,Z2679⟩,Z4595⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5617 u109 109),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1888,Z6386,Z1888,Z1888⟩,(R u121 Z2964 121),Z4988⟩,⟨⟨Z970,(R Z5762 u109 109),Z970,Z970⟩,⟨(R Z2187 u110 110),Z6652,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3500,Z5118⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5307 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1268 121),Z5968,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2518 57),Z7160,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3886⟩,⟨⟨(R u76 Z467 76),Z5514,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1704 65),Z6198,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),(R Z7801 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4695 u117 117)⟩,⟨⟨(R Z783 u12 12),Z5635,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1963,Z6440,Z1963,Z1963⟩,(R u121 Z3058 121),Z5027⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5781,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2240,(R Z6696 u116 116),Z2240,Z2240⟩,Z3568,Z5150⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5351 u127 127),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u27 Z1358 27),Z6012,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2610 u116 116),Z7338,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4223 u109 109)⟩,⟨⟨Z491,(R Z5560 u109 109),Z491,Z491⟩,⟨(R Z1762 u100 100),Z6272,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2888,(R Z7840 u116 116),Z2888,Z2888⟩,Z4919⟩,⟨⟨Z875,Z5712,Z875,Z875⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6492,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z3319,Z5048⟩,⟨⟨Z1088,(R Z5801 u127 127),Z1088,Z1088⟩,⟨(R u76 Z2275 76),(R (R Z6791 u80 80) u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3722,Z5175⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5384,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1487,Z6060,Z1487,Z1487⟩,⟨(R Z2661 u116 116),(R (R Z7481 u80 80) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4391 u109 109)⟩,⟨⟨Z620,Z5598,Z620,Z620⟩,⟨(R u36 Z1827 36),(R Z6332 u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4951 u127 127)⟩,⟨⟨Z908,Z5736,Z908,Z908⟩,⟨(R u57 Z2086 57),Z6602,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3384,(R Z5080 u109 109)⟩,⟨⟨(R u7 Z1132 7),(R Z5829 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6864,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3801,Z5202⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5269 u109 109),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1221,Z5855,Z1221,Z1221⟩,⟨(R u46 Z2456 46),Z6975,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3861⟩,⟨⟨(R u65 Z422 65),(R Z5407 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6154,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u36 Z2683 36),Z7699,(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4631 u109 109)⟩,⟨⟨(R u7 Z710 7),Z5622,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6400,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u126 (R u121 Z2998 121) 126),Z5006⟩,⟨⟨Z976,(R Z5766 u109 109),Z976,Z976⟩,⟨Z2207,Z6664,Z2207,Z2207⟩,Z3524,Z5122⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5336 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1280 121),Z5980,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2547 121),(R Z7172 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4103⟩,⟨⟨Z473,Z5519,Z473,Z473⟩,⟨(R u36 Z1724 36),Z6216,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2821 u117 117),Z7812,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4715 u117 117)⟩,⟨⟨(R u1 Z817 1),Z5640,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1972 u110 110),Z6452,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z5034 u109 109)⟩,⟨⟨Z1032,Z5786,Z1032,Z1032⟩,⟨Z2245,Z6708,Z2245,Z2245⟩,Z3593,Z5155⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5370,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z6026,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2619,Z7388,Z2619,Z2619⟩,Z4247⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R Z5564 u109 109),(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨(R Z1791 u39 39),(R Z6288 u116 116),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7848 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4933 u117 117)⟩,⟨⟨Z892,Z5718,Z892,Z892⟩,⟨(R u36 Z2041 36),Z6516,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3324,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5817 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u76 Z2284 76),Z6813,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3756,Z5180⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5390 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u27 Z1554 27),Z6076,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2665,(R Z7544 u116 116),Z2665,Z2665⟩,Z4435⟩,⟨⟨Z631,(R Z5604 u117 117),Z631,Z631⟩,⟨(R u36 Z1831 36),(R Z6348 u80 80),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2952 121),Z4972⟩,⟨⟨Z912,(R Z5742 u127 127),Z912,Z912⟩,⟨(R u121 Z2117 121),Z6614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3413,(R Z5084 u117 117)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6869,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3809,(R Z5231 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5240,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1149 7),(R Z5839 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2401,(R Z6879 u116 116),Z2401,Z2401⟩,Z3828⟩,⟨⟨(R u7 Z341 7),(R Z5395 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z6092,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2671,(R Z7566 u116 116),Z2671,Z2671⟩,Z4457⟩,⟨⟨Z652,Z5610,Z652,Z652⟩,⟨(R u36 Z1836 36),Z6368,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z2957 121),Z4981⟩,⟨⟨Z917,Z5750,Z917,Z917⟩,⟨Z2151,Z6634,Z2151,Z2151⟩,Z3443,(R Z5107 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5279,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5868 u127 127),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7016,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3875⟩,⟨⟨(R u65 Z431 65),(R Z5413 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R Z6176 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z7782,Z2735,Z2735⟩,(R Z4659 u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R Z5628 u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u46 Z1929 46),Z6418,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u57 Z3029 57),(R Z5013 u109 109)⟩,⟨⟨(R u28 Z987 28),Z5771,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2223,Z6680,Z2223,Z2223⟩,Z3534,Z5138⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5344 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5998,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7273,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R Z4159 u109 109)⟩,⟨⟨(R u76 Z480 76),(R Z5541 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1755,(R Z6236 u80 80),Z1755,Z1755⟩,⟨Z2836,Z7823,Z2836,Z2836⟩,Z4905⟩,⟨⟨(R u65 Z847 65),(R Z5648 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6472,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u126 Z3204 126),Z5040⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5793 u109 109),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2254,Z6726,Z2254,Z2254⟩,Z3656,(R Z5165 u109 109)⟩⟩,⟨⟨⟨Z270,Z5375,Z270,Z270⟩,⟨(R u28 Z1412 28),Z6040,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2635,(R Z7455 u80 80),Z2635,Z2635⟩,Z4295⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5577 u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u36 Z1820 36),(R Z6304 u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2926 u116 116) u128 128),Z4942⟩,⟨⟨Z901,(R Z5729 u109 109),Z901,Z901⟩,⟨(R Z2054 u39 39),Z6576,(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z3353,(R Z5065 u109 109)⟩,⟨⟨Z1115,(R (R Z5822 u109 109) u127 127),Z1115,Z1115⟩,⟨(R u46 Z2299 46),(R Z6827 u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3780,(R Z5188 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5258,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1198,(R Z5847 u117 117),Z1198,Z1198⟩,⟨Z2413,Z6920,Z2413,Z2413⟩,Z3835⟩,⟨⟨Z387,(R Z5399 u117 117),Z387,Z387⟩,⟨Z1606,(R Z6112 u80 80),Z1606,Z1606⟩,⟨(R u36 Z2676 36),(R Z7628 u116 116),(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z4527⟩,⟨⟨Z663,Z5614,Z663,Z663⟩,⟨(R u36 Z1843 36),Z6380,(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R u121 Z2961 121),Z4985⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z5759,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨(R Z2183 u110 110),(R Z6646 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3469,Z5113⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5296,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5954,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2507,Z7028,Z2507,Z2507⟩,Z3883⟩,⟨⟨Z460,Z5511,Z460,Z460⟩,⟨(R u65 Z1695 65),Z6184,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7795,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4679 u117 117)⟩,⟨⟨Z774,Z5632,Z774,Z774⟩,⟨Z1951,Z6430,Z1951,Z1951⟩,(R u57 (R u27 Z3034 27) 57),Z5019⟩,⟨⟨Z1002,Z5776,Z1002,Z1002⟩,⟨Z2237,Z6690,Z2237,Z2237⟩,Z3563,Z5146⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5348 u117 117),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z6006,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2605,(R Z7295 u80 80),Z2605,Z2605⟩,Z4183⟩,⟨⟨Z484,(R Z5551 u109 109),Z484,Z484⟩,⟨(R Z1759 u100 100),Z6252,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2878,(R Z7832 u116 116),Z2878,Z2878⟩,Z4914⟩,⟨⟨(R u65 Z854 65),(R Z5709 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6484,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R (R Z3233 u61 61) u64 64),Z5045⟩,⟨⟨Z1077,(R Z5798 u117 117),Z1077,Z1077⟩,⟨Z2271,(R Z6762 u116 116),Z2271,Z2271⟩,Z3666,(R Z5170 u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5381 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6048,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2658,(R Z7470 u80 80),Z2658,Z2658⟩,Z4371⟩,⟨⟨Z599,(R (R Z5583 u117 117) u127 127),Z599,Z599⟩,⟨(R u36 Z1824 36),(R Z6318 u80 80),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u57 Z2939 57),Z4947⟩,⟨⟨Z905,Z5733,Z905,Z905⟩,⟨Z2070,Z6592,Z2070,Z2070⟩,Z3376,Z5077⟩,⟨⟨(R Z1126 u94 94),(R Z5826 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2321 u61 61),Z6859,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3787,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5263,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1206,(R Z5851 u127 127),Z1206,Z1206⟩,⟨(R u103 Z2432 103),Z6931,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3858⟩,⟨⟨(R u65 Z415 65),Z5403,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1623 28),Z6144,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u36 Z2680 36),(R Z7665 u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4603⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5618,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1893 u39 39),Z6390,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 (R u121 Z2992 121) 126),Z4989⟩,⟨⟨Z971,(R Z5763 u109 109),Z971,Z971⟩,⟨(R Z2188 u110 110),Z6656,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3501,(R Z5119 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5309 u117 117) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1270 121),(R Z5972 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2535 121),Z7163,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4051⟩,⟨⟨(R u76 Z469 76),Z5515,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z7806 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4699⟩,⟨⟨(R Z784 u12 12),Z5636,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1966,(R Z6442 u116 116),Z1966,Z1966⟩,(R (R Z3069 u91 91) u127 127),(R Z5029 u109 109)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R Z5783 u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2241,Z6698,Z2241,Z2241⟩,Z3570,Z5151⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5363,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z6020,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2611,Z7340,Z2611,Z2611⟩,Z4227⟩,⟨⟨Z493,(R Z5561 u109 109),Z493,Z493⟩,⟨(R Z1764 u100 100),Z6276,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2897,Z7843,Z2897,Z2897⟩,Z4924⟩,⟨⟨Z877,Z5714,Z877,Z877⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6500,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,Z3320,Z5049⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5810 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u76 Z2278 76),Z6799,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3735,Z5176⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5387,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1495 u94 94),Z6068,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2662 u116 116),(R (R Z7484 u80 80) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4393⟩,⟨⟨Z621,(R Z5600 u109 109),Z621,Z621⟩,⟨(R u36 Z1828 36),(R Z6334 u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u121 Z2949 121),Z4966⟩,⟨⟨Z909,(R Z5737 u127 127),Z909,Z909⟩,⟨(R u57 Z2089 57),Z6604,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385,Z5081⟩,⟨⟨(R u7 Z1135 7),(R Z5830 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6865,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3803,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5270,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1223,(R Z5858 u117 117),Z1223,Z1223⟩,⟨Z2463,Z6976,Z2463,Z2463⟩,Z3862⟩,⟨⟨(R u65 Z424 65),(R Z5408 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6162 u116 116),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2684,Z7708,Z2684,Z2684⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨(R u7 Z713 7),Z5623,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,Z6404,Z1924,Z1924⟩,(R u57 Z3019 57),Z5007⟩,⟨⟨(R u28 Z978 28),(R (R Z5767 u109 109) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2210,(R Z6666 u116 116),Z2210,Z2210⟩,Z3527,(R Z5123 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5338,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1288,Z5982,Z1288,Z1288⟩,⟨(R u121 Z2548 121),(R Z7173 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4113⟩,⟨⟨Z476,(R Z5520 u127 127),Z476,Z476⟩,⟨(R u36 Z1726 36),Z6224,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2825,(R Z7813 u116 116),Z2825,Z2825⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u1 Z823 1),Z5641,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1974 u110 110),Z6460,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z3120 u92 92) u128 128),Z5036⟩,⟨⟨Z1038,(R Z5788 u127 127),Z1038,Z1038⟩,⟨(R u36 Z2247 36),(R Z6710 u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3594,(R Z5156 u127 127)⟩⟩,⟨⟨⟨Z247,Z5371,Z247,Z247⟩,⟨(R u28 (R u27 Z1401 27) 28),Z6028,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2620,Z7389,Z2620,Z2620⟩,(R Z4251 u127 127)⟩,⟨⟨(R u76 Z574 76),(R (R Z5565 u109 109) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1805,Z6292,Z1805,Z1805⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7849 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4934⟩,⟨⟨Z894,Z5723,Z894,Z894⟩,⟨(R u36 Z2042 36),Z6518,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3326,Z5054⟩,⟨⟨Z1103,(R Z5818 u109 109),Z1103,Z1103⟩,⟨(R u76 Z2287 76),(R Z6816 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3763,Z5181⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5391 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1557,Z6080,Z1557,Z1557⟩,⟨Z2667,(R Z7550 u116 116),Z2667,Z2667⟩,(R Z4439 u109 109)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5606,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1832 36),Z6350,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u121 Z2953 121),(R Z4975 u117 117)⟩,⟨⟨Z913,Z5744,Z913,Z913⟩,⟨(R u121 Z2119 121),(R Z6622 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3415,Z5085⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6872 u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3823,(R Z5234 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21709 ok21709)
