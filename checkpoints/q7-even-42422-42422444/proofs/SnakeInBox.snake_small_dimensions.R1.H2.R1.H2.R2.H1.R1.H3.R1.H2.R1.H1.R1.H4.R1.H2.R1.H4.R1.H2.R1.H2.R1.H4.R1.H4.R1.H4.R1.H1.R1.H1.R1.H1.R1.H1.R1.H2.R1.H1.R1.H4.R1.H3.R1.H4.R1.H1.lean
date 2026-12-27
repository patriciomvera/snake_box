import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s28717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 864785693166534700) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007486189767) (lf 134702523793446) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394310) (lf 8560081977201117233194) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 14630469718) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 828747003226963980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144045712428351662)) (node (node (lf 12013723795) (lf 981894679258415176) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 918844281857867848) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 7674539170375017906196) (lf 52232641372183) (lf 52232641372183)) (lf 2105589)) (node (node (lf 88521223397525) (lf 1116976278525345816) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551866543) (lf 1117012562409193562) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 999900282681540634) (lf 140202833862875) (lf 140202833862875)) (lf 3293463))) (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 981879283478380588) (lf 6644097059) (lf 6644097059)) (node (lf 7047094345) (lf 134705074077790) (lf 7047094345) (lf 7047094345)) (node (lf 860261) (lf 891817192172601406) (lf 860261) (lf 860261))) (node (node (lf 253969) (lf 837755296490422283) (lf 253969) (lf 253969)) (node (lf 8707709976289488486540) (lf 16643981412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 7674566187574735667212) (lf 14027448523) (lf 14027448523)) (lf 974947)) (node (node (lf 10256524826167014998022) (lf 6711590923) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989974287171734) (lf 981894676641169480) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120868937) (lf 7674755343157132083220) (lf 8120868937) (lf 8120868937)) (lf 141304358887647)) (node (node (lf 8117414155484147122316) (lf 102265050841116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 134702523580428) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510223393) (lf 828755800662294560) (lf 6510223393) (lf 6510223393)) (lf 3326241))) (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (node (lf 11544076450) (lf 112163071557696) (lf 11544076450) (lf 11544076450)) (node (lf 12175256455500754599946) (lf 1071971068376105040) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 999913478834339920) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433759) (lf 12482723851) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 102261292974138) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 8560054939110678544396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1728691)) (node (node (lf 101715631349911) (lf 9371720692151699734552) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276699) (lf 9150593979034708475980) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 936849887629803542) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1157564758855778496)) (node (node (lf 14966595743) (lf 900805693018800156) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 1044916485665652756) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 828753601907441700) (lf 15504007363) (lf 15504007363)) (lf 3457325))) (node (node (node (lf 109961364504708) (lf 3359091) (lf 109961364504708) (lf 109961364504708)) (node (lf 90067113590792198824411146) (lf 136352864600136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531386436) (lf 7674512144379207122956) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941709) (lf 8560289158177139441734) (lf 1941709) (lf 1941709))) (node (node (lf 1450129) (lf 918836583665713163) (lf 1450129) (lf 1450129)) (node (lf 401425) (lf 1144019866924777536) (lf 401425) (lf 401425)) (node (lf 6107603027) (lf 8191246158425383026700) (lf 6107603027) (lf 6107603027)) (lf 17114783975)) (node (node (lf 120409073885339) (lf 864774696976515096) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956063) (lf 139646433263700) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853149) (lf 828753601236353050) (lf 14832853149) (lf 14832853149)) (lf 3162383)) (node (node (lf 87046200935750735069642768) (lf 9150566931048665137180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681115943860034904068) (lf 101165808181280) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 7674737337554715590692) (lf 61029808136231) (lf 61029808136231)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 8043681230626878980140) (lf 123708011454609) (lf 123708011454609)) (node (lf 126457663258823) (lf 134702523875376) (lf 126457663258823) (lf 126457663258823)) (node (lf 9076870068535266164902) (lf 999900283755282474) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 16643981398) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 7453178237092054122508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449944145)) (node (node (lf 7748434236364146507923) (lf 112156897542155) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308695) (lf 981894675970031688) (lf 12819308695) (lf 12819308695)) (node (lf 5839167561) (lf 7305631310497920057364) (lf 5839167561) (lf 5839167561)) (lf 2007277)) (node (node (lf 103914386186389) (lf 1116976278525362200) (lf 103914386186389) (lf 103914386186389)) (node (lf 9371810785588751483038) (lf 1117015860944076896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612367) (lf 7674728324857902694426) (lf 140202699612367) (lf 140202699612367)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 1144008871808630828) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 1103490773510832196) (lf 128107132035271) (lf 128107132035271)) (node (lf 860233) (lf 936856486981271620) (lf 860233) (lf 860233))) (node (node (lf 253963) (lf 85767678558219) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 139654620758136) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 7674584201973245181964) (lf 13893198023) (lf 13893198023)) (lf 811091)) (node (node (lf 10256777031044682629126) (lf 1008926169741606923) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622809) (lf 9150593976835685220424) (lf 16711622809) (lf 16711622809)) (node (lf 6510157849) (lf 7674539171474529533974) (lf 6510157849) (lf 6510157849)) (lf 140204310388927)) (node (node (lf 2214846487) (lf 10469670940) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545760) (lf 1103472078591655956) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490641) (lf 7305703374689027883040) (lf 141302345490641) (lf 141302345490641)) (lf 3375401))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 123158187999296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980291) (lf 5534689831825006821388) (lf 13758980291) (lf 13758980291)) (node (lf 130857723248842) (lf 1071978769453793374) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187857) (lf 688139) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 900825484362317888) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 7674638245168773726220) (lf 123709085556937) (lf 123709085556937)) (lf 958549)) (node (node (lf 12416458905) (lf 112160387203096) (lf 12416458905) (lf 12416458905)) (node (lf 855787295844221082) (lf 119852807929940) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 7674737329858134196246) (lf 121510733373595) (lf 121510733373595)) (lf 3227907)) (node (node (lf 12819095703) (lf 8043699236229295472668) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1103489670912180246) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 8560054952304818077732) (lf 59930162274341) (lf 59930162274341)) (lf 3391803))) (node (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 123158993305676) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 6272568601973985820684) (lf 114912724082885) (lf 114912724082885)) (lf 8523735143)) (node (node (lf 14027202705) (lf 1144016568389681163) (lf 14027202705) (lf 14027202705)) (node (lf 105564995961004) (lf 1035933474257289280) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586627) (lf 8560199054298754662412) (lf 6107586627) (lf 6107586627)) (lf 1693419988264583272)) (node (node (lf 6862900449933387776138) (lf 900803493995544600) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 1117012562409111638) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 7010528444612839030810) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 87046201075363972785569808) (lf 109962706092076) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 918844288368394372) (lf 1103496268653133856) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643239) (lf 828759099599880230) (lf 128108608643239) (lf 128108608643239)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 94563772039212) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899528773) (lf 891809491497566256) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 882806693846089776) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8781343810401557757964) (lf 6376005711) (lf 6376005711)) (lf 7047094321)) (node (node (lf 10182981044251920580612) (lf 9328836692) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819259559) (lf 1117002666804412488) (lf 12819259559) (lf 12819259559)) (node (lf 8120967255) (lf 8560027921910960783380) (lf 8120967255) (lf 8120967255)) (lf 1941693)) (node (node (lf 103914654638229) (lf 9371954879332323426328) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028256) (lf 1117019159478976612) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621479582) (lf 7674755346455666966554) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 12482953274) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 999907976779907142) (lf 14027399365) (lf 14027399365)) (node (lf 15638249672) (lf 909835988728627270) (lf 15638249672) (lf 15638249672))) (node (node (lf 81605370723245044590002182) (lf 864785690750451723) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8265042167208377647162) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 7453232280287582666764) (lf 16040714439) (lf 16040714439)) (lf 2007267)) (node (node (lf 1253401) (lf 1117015860944044039) (lf 1253401) (lf 1253401)) (node (lf 34638576115739) (lf 9150620998433449492552) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900401952093700120) (lf 7231862349700968775702) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 1153061708849987774)) (node (node (lf 4228112411) (lf 10469802012) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1103486372243030036) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 909828290536620064) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522857))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 3288653861) (lf 139650862661696) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 6124985642184786214924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 7674737355146901635140) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288604689) (lf 14630871130) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 9150485886046581620800) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 936849886958714892) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8121147495)) (node (node (lf 85231410240267290920763402) (lf 123155503644696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559227) (lf 139646433149012) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 6051252716781923729434) (lf 120410684874907) (lf 120410684874907)) (lf 3482023)) (node (node (lf 53328528793629) (lf 1116978477548601372) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 1103503964563554326) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 7674638258362913259556) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277119))) (node (node (node (lf 614411) (lf 3539321) (lf 614411) (lf 614411)) (node (lf 12550791339) (lf 139651667968076) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 7674521151578461880332) (lf 121509793849541) (lf 121509793849541)) (lf 13503584176538181550126)) (node (node (lf 1812127763) (lf 981890277923356683) (lf 1812127763) (lf 1812127763)) (node (lf 105564995944592) (lf 981890278594658368) (lf 105564995944592) (lf 105564995944592)) (node (lf 119860928987282) (lf 8560289126291302236172) (lf 119860928987282) (lf 119860928987282)) (lf 1153058410315284664)) (node (node (lf 8043618172539877081226) (lf 900803495069286424) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 1144037459110920278) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 8191120065332397817882) (lf 69825364451415) (lf 69825364451415)) (lf 3195157)) (node (node (lf 106113677910169) (lf 123156845821996) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 1103475378200330276) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 909828290939273254) (lf 128108608413863) (lf 128108608413863)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1144008871808499756) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 134703329247300) (lf 7047028807) (lf 7047028807)) (node (lf 7047274569) (lf 999900284157935664) (lf 7047274569) (lf 7047274569))) (node (node (lf 7526974222789667537028) (lf 837753097467133963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 126458870415456) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 828750301761896460) (lf 7449731147) (lf 7449731147)) (lf 1657384043480219696)) (node (node (lf 83572884127876) (lf 9328951380) (lf 83572884127876) (lf 83572884127876)) (node (lf 855785096216887446) (lf 109957874368584) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120885273) (lf 7305703368091958116372) (lf 8120885273) (lf 8120885273)) (lf 69826438225983)) (node (node (lf 6936696433977169445004) (lf 7527046286976412385308) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389105) (lf 666609718919331852) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 8781650062872800903194) (lf 1843297) (lf 1843297)) (lf 3178785))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 6778298403) (lf 126456320278586) (lf 6778298403) (lf 6778298403)) (node (lf 1663051) (lf 999910175803162698) (lf 1663051) (lf 1663051)) (node (lf 16040960227) (lf 1071965575314260038) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695889) (lf 1008900880973791243) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 918836585276473402) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 7305676342096147333132) (lf 5436448841) (lf 5436448841)) (lf 2023635)) (node (node (lf 2214797333) (lf 94568200896536) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751532957909018) (lf 112156897607756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 7231916392896497319958) (lf 52232909840411) (lf 52232909840411)) (lf 17249067201)) (node (node (lf 6375858207) (lf 8043618171436002656284) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 936830094205911060) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214430625952) (lf 8781505950983259668512) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3309867))) (node (node (node (lf 10268844165) (lf 3441009) (lf 10268844165) (lf 10268844165)) (node (lf 1333122667527847972) (lf 119860189937736) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388921869) (lf 7010429357724455305228) (lf 44535388921869) (lf 44535388921869)) (node (lf 892973) (lf 8560289157077627813956) (lf 892973) (lf 892973))) (node (node (lf 10805715085) (lf 16644137080) (lf 10805715085) (lf 10805715085)) (node (lf 4362477613) (lf 105558888316992) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 7674701295563557027852) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7986798679)) (node (node (lf 102815008792731) (lf 139648178307096) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559197) (lf 1117015860944044116) (lf 12953559197) (lf 12953559197)) (node (lf 990912328639266970) (lf 7305631313796454940698) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244301)) (node (node (lf 53328528777233) (lf 1035913683047989276) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 936833392740794394) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 936849888569327652) (lf 61029942616103) (lf 61029942616103)) (lf 3440961))) (node (node (node (lf 1663115) (lf 3391869) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 819284) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 6051225687487578062860) (lf 114912724033677) (lf 114912724033677)) (lf 17114718415)) (node (node (lf 10403094675) (lf 918844280247222279) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 1116998268758032448) (lf 1532083) (lf 1532083)) (node (lf 6376054855) (lf 6051225691885624573972) (lf 6376054855) (lf 6376054855)) (lf 1007707)) (node (node (lf 15944730714125) (lf 9150503878454858579992) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 1144050653250650198) (lf 140200686117023) (lf 140200686117023)) (node (lf 105784551419033653416149022) (lf 7674638252865355120666) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162391)) (node (node (lf 106113677893785) (lf 139649520484396) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217821735768226848774) (lf 1103490771363348516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 1071957877524906022) (lf 135805726941383) (lf 135805726941383)) (lf 3195211))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 106113677861009) (lf 9150449846254446313516) (lf 106113677861009) (lf 106113677861009)) (node (lf 113263121064130) (lf 101166210834470) (lf 113263121064130) (lf 113263121064130)) (node (lf 9076870068535266394278) (lf 891813892698193962) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421184014633310388236) (lf 15033172054) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 7010456379322219577356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449976937)) (node (node (lf 14161207443) (lf 112155958018059) (lf 14161207443) (lf 14161207443)) (node (lf 12819308723) (lf 8486421118188385828936) (lf 12819308723) (lf 12819308723)) (node (lf 65426780905495) (lf 6051252713483388846100) (lf 65426780905495) (lf 65426780905495)) (lf 2105581)) (node (node (lf 88521223397517) (lf 1008889885857857560) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866527) (lf 1144034160576069722) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025195679) (lf 1044936278955327514) (lf 123710025195679) (lf 123710025195679)) (lf 3326231))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 3422904355) (lf 1008900881242652716) (lf 3422904355) (lf 3422904355)) (node (lf 114912455614661) (lf 134705745166440) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258185) (lf 909831590682116158) (lf 7047258185) (lf 7047258185))) (node (node (lf 385041) (lf 864776894657298443) (lf 385041) (lf 385041)) (node (lf 8707709974640019669132) (lf 17046683748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 6272631652368769122316) (lf 14027448519) (lf 14027448519)) (lf 974931)) (node (node (lf 84023517438318590189256710) (lf 9328951382) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989973884518550) (lf 8486484168583169130568) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5704851481) (lf 8560289130689348747284) (lf 5704851481) (lf 5704851481)) (lf 141304358887615)) (node (node (lf 8117414157133615890572) (lf 105563585773596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197695649) (lf 936825696159399948) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457250336) (lf 8191120068630932701216) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (node (lf 11074289796) (lf 12885590080) (lf 11074289796) (lf 11074289796)) (node (lf 120410416455883) (lf 1103509466953613406) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878251) (lf 1044949475108126800) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 981886980059775034) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 8781415867995595816972) (lf 114912858317001) (lf 114912858317001)) (lf 1108019663920054450)) (node (node (lf 12416393367) (lf 102264782405656) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 1117004865827799116) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350219) (lf 999900282413105174) (lf 122610379350219) (lf 122610379350219)) (lf 3162371)) (node (node (lf 10671579287) (lf 900805693153017884) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1103512760522489876) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 7231871364596804927524) (lf 1859779) (lf 1859779)) (lf 3506477))) (node (node (node (lf 13422952580) (lf 3424627) (lf 13422952580) (lf 13422952580)) (node (lf 10994466657705893576714) (lf 13690896460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124497688531386380) (lf 8191020978444014092300) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941677) (lf 8781650087062056714310) (lf 1941677) (lf 1941677))) (node (node (lf 1712273) (lf 102260353220619) (lf 1712273) (lf 1712273)) (node (lf 106114751783085) (lf 981890277923536960) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 8781541968785162420236) (lf 6107619411) (lf 6107619411)) (lf 2089207)) (node (node (lf 120407194820755) (lf 864774697110732824) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705567) (lf 1144050653250650196) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 7453232287984164061210) (lf 15101305037) (lf 15101305037)) (lf 3211535)) (node (node (lf 87046201075363972919820312) (lf 9150593952646429409308) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 112713432342723) (lf 1103489671583268896) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798918) (lf 8560289139485441769508) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 7084274890716363292816) (lf 900814490185564204) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 126457663250626) (lf 101166881923120) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076870067985174806694) (lf 1044936280029069354) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 17046683734) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 7674539165976971395084) (lf 1695823) (lf 1695823)) (lf 7449944113)) (node (node (lf 1220629) (lf 112159514984524) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 1008916274136907848) (lf 12416508055) (lf 12416508055)) (node (lf 8120885333) (lf 7674566191972782178324) (lf 8120885333) (lf 8120885333)) (lf 2007261)) (node (node (lf 103914386186381) (lf 1143997876692238360) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 1144037459110953056) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 8560172040397571784730) (lf 140202699612319) (lf 140202699612319)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 109963645616186) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 1103496271069052996) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 999906881764573252) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385035) (lf 85768618082315) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 900822185693216826) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 8560027917512914272268) (lf 14966972619) (lf 14966972619)) (lf 679987)) (node (node (lf 10671562903) (lf 119853479051275) (lf 10671562903) (lf 10671562903)) (node (lf 136902151184537) (lf 9371954905720602493000) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120967193) (lf 7674566193072293806102) (lf 8120967193) (lf 8120967193)) (lf 140203773386943)) (node (node (lf 4228128799) (lf 10469687324) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 1103478675661520916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 7674638256163890004000) (lf 123710025113761) (lf 123710025113761)) (lf 3408169))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (node (lf 11745419427) (lf 12885721152) (lf 11745419427) (lf 11745419427)) (node (lf 14698520779) (lf 5682263784414951669772) (lf 14698520779) (lf 14698520779)) (node (lf 130857723248810) (lf 1071984267011932264) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 2214731789) (lf 704523) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 8043681241621995257920) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 8191147079233580695564) (lf 114912724066449) (lf 114912724066449)) (lf 2040053)) (node (node (lf 828750302635278484) (lf 10201235480) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 855787295844155546) (lf 123151745466452) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 8191246163922941165590) (lf 122610245066955) (lf 122610245066955)) (lf 3260675)) (node (node (lf 14966579351) (lf 85767679016988) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1103490770423824406) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280644) (lf 828759099465662500) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473723))) (node (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 13691027532) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301387) (lf 6493929530858903093260) (lf 121510062301387) (lf 121510062301387)) (lf 7449927727)) (node (node (lf 1204243) (lf 918839882200645643) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 1116998268757917760) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586579) (lf 8781559983183671934988) (lf 6107586579) (lf 6107586579)) (lf 141303956185273)) (node (node (lf 8043492070650799079562) (lf 900803494129762328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 123152013983830) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 7305676349792728727578) (lf 53332690034775) (lf 53332690034775)) (lf 3326223)) (node (node (lf 88521357631641) (lf 11543412780) (lf 88521357631641) (lf 88521357631641)) (node (lf 109964384813188) (lf 999887086058979360) (lf 109964384813188) (lf 109964384813188)) (node (lf 135805726957799) (lf 855785095410728998) (lf 135805726957799) (lf 135805726957799)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 8265006124671624741008) (lf 981879282807242796) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57729259987013) (lf 936845487771353136) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 891813893100847152) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552835717) (lf 85771235328007) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 136354072559706) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 6051252709085342334988) (lf 7449747535) (lf 7449747535)) (lf 1657385143260479568)) (node (node (lf 86321931657349) (lf 119852807913479) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819161239) (lf 1144024264971288648) (lf 12819161239) (lf 12819161239)) (node (lf 6510272537) (lf 828753600833699860) (lf 6510272537) (lf 6510272537)) (lf 1810621)) (node (node (lf 103914654638221) (lf 1116976278525476888) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 1144050653250650212) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371954918371161129118) (lf 8191291202118238208026) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473693))) (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 1103503967784779846) (lf 15638012101) (lf 15638012101)) (node (lf 136355080093896) (lf 936857586492899398) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 918828887084204043) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 8486403096093294919738) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 8191102043237306908684) (lf 16040845519) (lf 16040845519)) (lf 2007251)) (node (node (lf 18143619768341) (lf 1144037459110920203) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 9372062992111659581512) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449786056728) (lf 7674584207470803320854) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 1153061708313116862)) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1103490770289606676) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564941984) (lf 936849888300892192) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162411))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 7046750245) (lf 112163608428616) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 6272559594774731063308) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8560181070686570725444) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 819211) (lf 5436088337) (lf 5436088337)) (node (lf 4362477615) (lf 8265060184905422045248) (lf 4362477615) (lf 4362477615)) (node (lf 8265082710607389065360) (lf 1044936278015803404) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121147479)) (node (node (lf 85232590831888008332066826) (lf 10201366552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107373) (lf 119853479051348) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 6272613645666841002010) (lf 999920078253867210) (lf 999920078253867210)) (lf 3383707)) (node (node (lf 53328528793625) (lf 981870486714236956) (lf 53328528793625) (lf 53328528793625)) (node (lf 46734412161093) (lf 1103509462121775126) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304034852) (lf 8191147092427720228900) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3309887))) (node (node (node (lf 1155211) (lf 3187075) (lf 1155211) (lf 1155211)) (node (lf 12550758563) (lf 704596) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 8191029985643268849676) (lf 112713566560397) (lf 112713566560397)) (lf 17114718439)) (node (node (lf 3422740499) (lf 1008911876090232843) (lf 3422740499) (lf 3422740499)) (node (lf 1466419) (lf 8486484164185122619456) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 8781650055176219508748) (lf 5704818709) (lf 5704818709)) (lf 1121531563521933496)) (node (node (lf 1286173) (lf 9150485864056349065240) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 136347495727190) (lf 12953575583) (lf 12953575583)) (node (lf 69825364451407) (lf 8781415875692177211418) (lf 69825364451407) (lf 69825364451407)) (lf 3227925)) (node (node (lf 123705863954585) (lf 11543543852) (lf 123705863954585) (lf 123705863954585)) (node (lf 98530627489893313900199942) (lf 1103478676735262756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 936849888703545382) (lf 131407143526599) (lf 131407143526599)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 94564711579692) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 134703463465030) (lf 5436416069) (lf 5436416069)) (node (lf 860263) (lf 1044936280431722544) (lf 860263) (lf 860263))) (node (node (lf 7527046280383705464964) (lf 864774695634010123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 136354475212896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 7231844329804901122060) (lf 6375989319) (lf 6375989319)) (lf 958547)) (node (node (lf 85771907383428) (lf 119852807929867) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989974287270054) (lf 1117002666804428872) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510256201) (lf 7674638249566820237332) (lf 6510256201) (lf 6510256201)) (lf 14093884496544902529118)) (node (node (lf 8117288054694580748428) (lf 774704903452196892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 1103472078054785036) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338129) (lf 6493992592248802672672) (lf 6510338129) (lf 6510338129)) (lf 3211553))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 6778363941) (lf 136351925076026) (lf 6778363941) (lf 6778363941)) (node (lf 50033081294923) (lf 999913474338046032) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960203) (lf 999910180299456586) (lf 16040960203) (lf 16040960203))) (node (node (lf 1302667) (lf 94564711235591) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 9371864826031473524794) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 7453250294686092181516) (lf 6510223437) (lf 6510223437)) (lf 2023603)) (node (node (lf 88520954929301) (lf 774702704428941336) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104751532957843482) (lf 1117004865827668044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696389844703002698) (lf 7305703369191469744150) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 17249018081)) (node (node (lf 10805829787) (lf 864776895999770652) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 1103496267847827476) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 8560226086891635212320) (lf 1859683) (lf 1859683)) (lf 3326251))) (node (node (node (lf 13490135173) (lf 3457393) (lf 13490135173) (lf 13490135173)) (node (lf 162734700625958) (lf 123158724870216) (lf 162734700625958) (lf 162734700625958)) (node (lf 42336231399437) (lf 7231790286609372577804) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 8781695121958818873412) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 17046683659) (lf 11879456909) (lf 11879456909)) (node (lf 401453) (lf 105559827841088) (lf 401453) (lf 401453)) (node (lf 1008921229187940496) (lf 8191210129628363997196) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114800375)) (node (node (lf 120407194837147) (lf 7379535382582227583000) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 1144037459110920276) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 7674566195271317061658) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260685)) (node (node (lf 53330676293661) (lf 1116978477548617756) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 1103472079396962336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1044936279626416164) (lf 57731273252903) (lf 57731273252903)) (lf 3473729))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 15435874388) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 6125012663782550487052) (lf 130306155323533) (lf 130306155323533)) (lf 17114718383)) (node (node (lf 12013707411) (lf 109956800512007) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 918844280784126024) (lf 1466531) (lf 1466531)) (node (lf 6376054807) (lf 828747003763834900) (lf 6376054807) (lf 6376054807)) (lf 1007675)) (node (node (lf 18143888187405) (lf 83568655761432) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 1008926170010091610) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424395685918) (lf 8191147086930162090010) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211543)) (node (node (lf 123705863938201) (lf 9150422824656682041388) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768159698950) (lf 1103496268921569316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 8191246172719034187814) (lf 135805726941351) (lf 135805726941351)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 9371810775139363586092) (lf 123705863905425) (lf 123705863905425)) (node (lf 1035941177416278210) (lf 1103509463195516966) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8781695141208057757862) (lf 909828291207708714) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786292748) (lf 819286) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898132620) (lf 7231817308207136849932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449976913)) (node (node (lf 12013756563) (lf 981896874993221643) (lf 12013756563) (lf 12013756563)) (node (lf 12416606375) (lf 9150503904843137646664) (lf 12416606375) (lf 12416606375)) (node (lf 103367511432038389123694614) (lf 828750302298767380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2105565)) (node (node (lf 121506840682651) (lf 83569595301912) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325167) (lf 9371981937213971415130) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 1071957876719599642) (lf 140202833862863) (lf 140202833862863)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 134706147819630) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 936853188446388286) (lf 8121032777) (lf 8121032777))) (node (node (lf 647185) (lf 918820090991050763) (lf 647185) (lf 647185)) (node (lf 8707709976289488437388) (lf 136354877866086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 7231862344203410636812) (lf 14966989007) (lf 14966989007)) (lf 974899)) (node (node (lf 10256777027746147745798) (lf 139646433148939) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953526425) (lf 9150566955237920948296) (lf 12953526425) (lf 12953526425)) (node (lf 8120868889) (lf 6272586621870053474326) (lf 8120868889) (lf 8120868889)) (lf 141304358756543)) (node (node (lf 1302559) (lf 109961632350236) (lf 1302559) (lf 1302559)) (node (lf 7121298999747529801888) (lf 1071933684980760588) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025212113) (lf 828759099197227040) (lf 123710025212113) (lf 123710025212113)) (lf 3260711))) (node (node (node (lf 1613957) (lf 3506533) (lf 1613957) (lf 1613957)) (node (lf 11544076420) (lf 12885606464) (lf 11544076420) (lf 11544076420)) (node (lf 13893214411) (lf 1071978764957499486) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 1071971072872398928) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 13422362631) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1008908577824047162) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 828759097855049740) (lf 123709085573325) (lf 123709085573325)) (lf 991349)) (node (node (lf 10805780629) (lf 105563317338136) (lf 10805780629) (lf 10805780629)) (node (lf 102816351084699) (lf 9150621000632472748108) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350171) (lf 1044936278686892054) (lf 122610379350171) (lf 122610379350171)) (lf 3187075)) (node (node (lf 12819095707) (lf 8043681221830785957916) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1103472078725873686) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 7231889378995314442276) (lf 1859747) (lf 1859747)) (lf 3522861))) (node (node (node (lf 13423018116) (lf 3252619) (lf 13423018116) (lf 13423018116)) (node (lf 10994520702000933650442) (lf 13690912844) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124496039062568972) (lf 8559955859918876213260) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906480301) (lf 8560289163674697580624) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 981886979388424203) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 1008911876090413120) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 7674755338759085572108) (lf 5839151171) (lf 5839151171)) (lf 2023655)) (node (node (lf 120409073901723) (lf 8043645190834743672856) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893935505438) (lf 119853479051350) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101304989) (lf 6494019610548032061466) (lf 15101304989) (lf 15101304989)) (lf 3244303)) (node (node (lf 87046201075363972919820304) (lf 102266124582956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 909815093511405600) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 8781695104366632828964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 8264866511433774596240) (lf 918828888695078956) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1646665) (lf 1103489672657010736) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8560172049193664806954) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 123159932829786) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8191048000041778364428) (lf 5436465227) (lf 5436465227)) (lf 7449747505)) (node (node (lf 46731190542357) (lf 1144026463994478603) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577405095) (lf 109957874352200) (lf 16577405095) (lf 16577405095)) (node (lf 5839167513) (lf 6493992585651732906004) (lf 5839167513) (lf 5839167513)) (lf 2007229)) (node (node (lf 121506572230797) (lf 1008889886126374936) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356162593) (lf 9371981940512506298464) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479630) (lf 7674737332057157451802) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3293467))) (node (node (node (lf 1597603) (lf 3211615) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 112162668904506) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 1103509465208782916) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093896) (lf 1044942878038360132) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647199) (lf 11543085067) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 900822185827434554) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 6272640659568023879692) (lf 16040714443) (lf 16040714443)) (lf 111830139851395718072385586)) (node (node (lf 10671546515) (lf 1144034160575987723) (lf 10671546515) (lf 10671546515)) (node (lf 136352328261784) (lf 1035937872303915080) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120770585) (lf 8191075027137100775446) (lf 8120770585) (lf 8120770585)) (lf 1153061708850118878)) (node (node (lf 6375612447) (lf 119857237147676) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933327044768) (lf 792714906532446228) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345490593) (lf 8560081971703559094304) (lf 141302345490593) (lf 141302345490593)) (lf 3424553))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 126456722931776) (lf 15503515811) (lf 15503515811)) (node (lf 14698537163) (lf 5903624713299868942348) (lf 14698537163) (lf 14698537163)) (node (lf 130857723052202) (lf 8560172060188781084734) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3288473613) (lf 1138774) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 8265042170506912530496) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 8560081960708442816524) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 1269787) (lf 10201251864) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 6711590996) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 7674755344256643710998) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 14966841503) (lf 981870486714220572) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 909809595953266710) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 7231916400593078714404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506491))) (node (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 126457528238156) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323595) (lf 7010438364923710062604) (lf 130306155323595) (lf 130306155323595)) (lf 8523735119)) (node (node (lf 1543675923) (lf 105558753935371) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 1144019866924793920) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 8191291194421656813580) (lf 14698569923) (lf 14698569923)) (lf 1153058410315284712)) (node (node (lf 8043618172539944263818) (lf 8043681219631762702360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 1035951066443415638) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701915) (lf 7453250302382673575962) (lf 69825498701915) (lf 69825498701915)) (lf 3424531)) (node (node (lf 106113677910173) (lf 11543429164) (lf 106113677910173) (lf 106113677910173)) (node (lf 112163408068740) (lf 1103503965234642976) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777095) (lf 882806693175001126) (lf 131407277777095) (lf 131407277777095)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 8265006124671490523280) (lf 1008900880974118956) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5436416071) (lf 1103509463866605616) (lf 5436416071) (lf 5436416071)) (node (lf 7047274597) (lf 909828291610361904) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552966797) (lf 702645106632753163) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 139652607492186) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 6272613637970259607564) (lf 5302214727) (lf 5302214727)) (lf 1657385143260479536)) (node (node (lf 702645114753925252) (lf 119852807913483) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16577454247) (lf 981894675970048072) (lf 16577454247) (lf 16577454247)) (node (lf 8120885321) (lf 828759098391920660) (lf 8120885321) (lf 8120885321)) (lf 1153055660864929980)) (node (node (lf 121506840682637) (lf 9372062965723380514840) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926222913568) (lf 666609718516678668) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144037465621381278) (lf 8560226083593100328986) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 123157785346106) (lf 15235113123) (lf 15235113123)) (node (lf 15638077641) (lf 1103509465343000646) (lf 15638077641) (lf 15638077641)) (node (lf 136355080093896) (lf 999907981276201030) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302673) (lf 94563771711499) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 9150485882748046737466) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 828755799320117260) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007219)) (node (node (lf 1677910037) (lf 136348770959460) (lf 1677910037) (lf 1677910037)) (node (lf 32439015923739) (lf 981896874993287244) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900407449651839000) (lf 828753600967917590) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 17249067257)) (node (node (lf 4228112407) (lf 136349911810076) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 909808496441638932) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005126304) (lf 999900283084193824) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195179))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 7046832167) (lf 13422461000) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921925) (lf 6493920523659648335884) (lf 44535388921925) (lf 44535388921925)) (node (lf 893029) (lf 8560199085085080240196) (lf 893029) (lf 893029))) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 401455) (lf 918839883811356736) (lf 401455) (lf 401455)) (node (lf 941365585509941392) (lf 7305766414088694906892) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800679)) (node (node (lf 85232590957989897410068490) (lf 126454038577176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107357) (lf 1035947767908483156) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 828750302701420570) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178765)) (node (node (lf 35736342732825) (lf 1008892084881113116) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505183301) (lf 765696606900404250) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 8560081973902582349860) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 14630469716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 8781325796003048243212) (lf 121509793849485) (lf 121509793849485)) (lf 16040911055)) (node (node (lf 82814444134824463330082835) (lf 105559827677195) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959840803) (lf 9150593972437638709312) (lf 3959840803) (lf 3959840803)) (node (lf 12544308434414017740820) (lf 6493929535256949604372) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1153058410180968632)) (node (node (lf 18143888236565) (lf 9371846792941266337816) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 139646433263702) (lf 17114341567) (lf 17114341567)) (node (lf 69825364418639) (lf 828759098794573850) (lf 69825364418639) (lf 69825364418639)) (lf 3277077)) (node (node (lf 123708011454623) (lf 126455380754476) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 792723702625468452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 999900283486847014) (lf 131407143526567) (lf 131407143526567)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1116987273641639980) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 134704134553680) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032805) (lf 1071957878195994672) (lf 8121032805) (lf 8121032805))) (node (node (lf 139275) (lf 83568521052171) (lf 139275) (lf 139275)) (node (lf 8707709976289488486564) (lf 139653010145376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 7305631306099873546252) (lf 7449731143) (lf 7449731143)) (lf 958515)) (node (node (lf 85772108734596) (lf 123151745466379) (lf 85772108734596) (lf 85772108734596)) (node (lf 1107989974287270038) (lf 1144024264971305032) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8120967253) (lf 936849887495585812) (lf 8120967253) (lf 8120967253)) (lf 14093884496544902529086)) (node (node (lf 8117414157133615939732) (lf 774704904525938716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744817) (lf 1103475376589717516) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338081) (lf 8191093047033168429088) (lf 6510338081) (lf 6510338081)) (lf 3244321))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (node (lf 6778298373) (lf 139650460008506) (lf 6778298373) (lf 6778298373)) (node (lf 99739700883462732043010058) (lf 1103503968455868496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960171) (lf 1044946176573243466) (lf 16040960171) (lf 16040960171))) (node (node (lf 1433739) (lf 94564711235595) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 102261292957754) (lf 11879702699) (lf 11879702699)) (node (lf 6510223433) (lf 7674611223571009454092) (lf 6510223433) (lf 6510223433)) (lf 1859795)) (node (node (lf 10268893333) (lf 8264916047727113371672) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 112156897624140) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844703002650) (lf 7674638250666331865110) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 17249018049)) (node (node (lf 10805829783) (lf 8043645193033766928412) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 1103503964429336596) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 8781587015776552484896) (lf 6913040483) (lf 6913040483)) (lf 3391789))) (node (node (node (lf 13490135185) (lf 3482023) (lf 13490135185) (lf 13490135185)) (node (lf 162734700625956) (lf 13422592072) (lf 162734700625956) (lf 162734700625956)) (node (lf 44535388872717) (lf 7305577262904345001996) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 7674755370644922777670) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 864793387331960843) (lf 14026940557) (lf 14026940557)) (node (lf 4362477613) (lf 1035933474257272896) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 7453376395475658784780) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 102814874558611) (lf 7379562404179991855128) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 126450683117652) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 7453223280784909303834) (lf 15101305051) (lf 15101305051)) (lf 3293453)) (node (node (lf 53330676293657) (lf 981870487385358364) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 792721503602212896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 56631493189671) (lf 7305793448880598712356) (lf 56631493189671) (lf 56631493189671)) (lf 3522881))) (node (node (node (lf 42333143932933) (lf 3441021) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741897609229) (lf 16643981396) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 6272586616372495335436) (lf 121509793800333) (lf 121509793800333)) (lf 140203773452495)) (node (node (lf 14161191059) (lf 981894675969933319) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 918844280918343752) (lf 1466515) (lf 1466515)) (node (lf 7986667591) (lf 7231817312605183361044) (lf 7986667591) (lf 7986667591)) (lf 1007725)) (node (node (lf 1279039888305635340) (lf 1008889885857841176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325087) (lf 8486511200076538052698) (lf 12819325087) (lf 12819325087)) (node (lf 105785658223678075989245982) (lf 909828290133966874) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227927)) (node (node (lf 106113677893777) (lf 864785692227010604) (lf 106113677893777) (lf 106113677893777)) (node (lf 113812943986883) (lf 1103509463061299236) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 8560289140584953397286) (lf 131407143297191) (lf 131407143297191)) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 123708011454617) (lf 7527172396562072010796) (lf 123708011454617) (lf 123708011454617)) (node (lf 126457260597442) (lf 1103478677137915946) (lf 126457260597442) (lf 126457260597442)) (node (lf 9076843046387410583718) (lf 936849888971980842) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068532859376786243596) (lf 15435874390) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854107422429315212) (lf 7305604284502109274124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449976881)) (node (node (lf 14161240211) (lf 1008918473160097803) (lf 14161240211) (lf 14161240211)) (node (lf 12819308711) (lf 109956934828104) (lf 12819308711) (lf 12819308711)) (node (lf 6510272597) (lf 7231844334202947633172) (lf 6510272597) (lf 6510272597)) (lf 2105533)) (node (node (lf 86322065875085) (lf 1035911484024733720) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325151) (lf 9372063002007264231514) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 7674701303260138422298) (lf 140202833862815) (lf 140202833862815)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 1116987273641754668) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1103509464806129726) (lf 13490512069) (lf 13490512069)) (node (lf 991337) (lf 891820490707484740) (lf 991337) (lf 991337))) (node (node (lf 90119) (lf 85767544340491) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 7453223273088327909388) (lf 16040730831) (lf 16040730831)) (lf 1007715)) (node (node (lf 10256777031044749778950) (lf 1008926169741606919) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16711688377) (lf 8486511190180933402696) (lf 16711688377) (lf 16711688377)) (node (lf 8120967241) (lf 828747003898052630) (lf 8120967241) (lf 8120967241)) (lf 140204310388959)) (node (node (lf 2214846491) (lf 112160655638556) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545776) (lf 1071933685383413772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212065) (lf 7231916398394055458848) (lf 123710025212065) (lf 123710025212065)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1103512766159634536) (lf 120410282221763) (lf 120410282221763)) (node (lf 15235375275) (lf 1044957171689521246) (lf 15235375275) (lf 15235375275))) (node (node (lf 927837191354318986) (lf 13690830859) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819226795) (lf 1116994970223149114) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 7453277316283856453644) (lf 123709085573321) (lf 123709085573321)) (lf 958565)) (node (node (lf 12416393365) (lf 109961363914776) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221098) (lf 9372062994310682837068) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733439131) (lf 1071957876451164182) (lf 121510733439131) (lf 121510733439131)) (lf 3195139)) (node (node (lf 14966579355) (lf 8486403079600620503068) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 134702523662358) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7674611236765148987428) (lf 57731139018789) (lf 57731139018789)) (lf 3359035))) (node (node (node (lf 13423018128) (lf 3375481) (lf 13423018128) (lf 13423018128)) (node (lf 102816082665643) (lf 119860458373196) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124497688531337228) (lf 8781316788803793485836) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1957999) (lf 8781695136252470034526) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 102261292744715) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 105559827857472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 8191264172823892541452) (lf 5839151123) (lf 5839151123)) (lf 2039929)) (node (node (lf 120409073868947) (lf 9150449835259330035736) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719070832476190) (lf 1035947767908483158) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832738461) (lf 828755800259641370) (lf 14832738461) (lf 14832738461)) (lf 3260687)) (node (node (lf 87046201075363972919787536) (lf 105564659515436) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112163609419970) (lf 936836691275677728) (lf 112163609419970) (lf 112163609419970)) (node (lf 131407277777123) (lf 828755801064947750) (lf 131407277777123) (lf 131407277777123)) (lf 3260741)))) (node (node (node (node (lf 286731) (lf 3342673) (lf 286731) (lf 286731)) (node (lf 8265006124671624773784) (lf 9150503889449974857772) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 44535120453701) (lf 882802292242808880) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274597) (lf 855785096081817648) (lf 7047274597) (lf 7047274597))) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 14630551642) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 8559982881516640485388) (lf 5436465223) (lf 5436465223)) (lf 7315726417)) (node (node (lf 83418980732527781374738436) (lf 5772050443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577405079) (lf 1035937872303784008) (lf 16577405079) (lf 16577405079)) (node (lf 6510272585) (lf 7231862348601457147924) (lf 6510272585) (lf 6510272585)) (lf 1941725)) (node (node (lf 88521223348365) (lf 9150593950447406153752) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 9372063005305799114848) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 8191246166121964421146) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326235))) (node (node (node (lf 873787397950750852) (lf 3277151) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12013854883) (lf 12482936890) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 936857581996605510) (lf 128107132035269) (lf 128107132035269)) (node (lf 16644907238) (lf 1071964475802632260) (lf 16644907238) (lf 16644907238))) (node (node (lf 647215) (lf 837764092583575563) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 8043681238323460374586) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 828753600296828940) (lf 14966972615) (lf 14966972615)) (lf 2023669)) (node (node (lf 86871620378770) (lf 123152013983755) (lf 86871620378770) (lf 86871620378770)) (node (lf 1531963) (lf 1117002666804543560) (lf 1531963) (lf 1531963)) (node (lf 12691792315561036808216) (lf 6493992586751244533782) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 1153061708850118846)) (node (node (lf 2080595991) (lf 123155772080156) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 134702523645972) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564942032) (lf 891813892027105312) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (node (lf 126455515504802) (lf 136352327729216) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698504387) (lf 6051198665889813790732) (lf 14698504387) (lf 14698504387)) (node (lf 129757540335786) (lf 8560289153779092930622) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5435957261) (lf 14630469643) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 8486403099391829803072) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 909828289194442764) (lf 123709085524113) (lf 123709085524113)) (lf 8523817079)) (node (node (lf 50031738724379) (lf 119856968712216) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 136347495612500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 8191291199919214952470) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 1318945) (lf 1008892084881096732) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 936831193717538838) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 7305703376888051138596) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522875))) (node (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 12550774955) (lf 136353133035596) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 7453160222693544607756) (lf 114912724082829) (lf 114912724082829)) (lf 8523735087)) (node (node (lf 1812111379) (lf 105558888153099) (lf 1812111379) (lf 1812111379)) (node (lf 105564995960976) (lf 8265123235300205346880) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 8781587004781436207116) (lf 14698569875) (lf 14698569875)) (lf 9445854497302812360888)) (node (node (lf 8043618171440365453450) (lf 8265042148516679974936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200686117051) (lf 1117015860944044118) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701911) (lf 7674611231267590848538) (lf 69825498701911) (lf 69825498701911)) (lf 3178773)) (node (node (lf 123705863954589) (lf 119858310889516) (lf 123705863954589) (lf 123705863954589)) (node (lf 112163609419908) (lf 1103509462792863776) (lf 112163609419908) (lf 112163609419908)) (node (lf 131407277777063) (lf 891813892429758502) (lf 131407277777063) (lf 131407277777063)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3211609) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1116987273641623596) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 1044931878828441648) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032807) (lf 936849889374634032) (lf 8121032807) (lf 8121032807))) (node (node (lf 6346382602072256233604) (lf 774702701744422923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 15033204832) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 6493974566855176880140) (lf 6375989323) (lf 6375989323)) (lf 1657385143260282928)) (node (node (lf 85772108734610) (lf 123154631229524) (lf 85772108734610) (lf 85772108734610)) (node (lf 16577454231) (lf 1008916274136924232) (lf 16577454231) (lf 16577454231)) (node (lf 5839069209) (lf 7231916391796985692180) (lf 5839069209) (lf 5839069209)) (lf 2089087)) (node (node (lf 103914386137229) (lf 94568469331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421873) (lf 1103463281961631756) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144036915530023070) (lf 8781587012478017601562) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522845))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 12483067962) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 936859781019861066) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16644907208) (lf 1044943977549987910) (lf 16644907208) (lf 16644907208))) (node (node (lf 1433745) (lf 981879282806915083) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 9371846811632964010042) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 7010528436916257636364) (lf 1712209) (lf 1712209)) (lf 2023651)) (node (node (lf 2214797335) (lf 139646433263627) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909034) (lf 1008918473160163404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794139) (lf 828759098526138390) (lf 1794139) (lf 1794139)) (lf 17249067233)) (node (node (lf 6375596055) (lf 139648446742556) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 1103492969312894996) (lf 5570601027) (lf 5570601027)) (node (lf 1153045214564843680) (lf 1044936279357980704) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244331))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 7046832165) (lf 13422477384) (lf 7046832165) (lf 7046832165)) (node (lf 59928820162635) (lf 828743704692031500) (lf 59928820162635) (lf 59928820162635)) (node (lf 893005) (lf 8560226106682844512324) (lf 893005) (lf 893005))) (node (node (lf 1187981) (lf 16643981323) (lf 1187981) (lf 1187981)) (node (lf 4362477615) (lf 8486421113790339317824) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322190992) (lf 7453340366678639755276) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800663)) (node (node (lf 87421711769747) (lf 136349643374616) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559213) (lf 123152013983828) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253801626) (lf 7231844337501482516506) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195149)) (node (node (lf 53328528777241) (lf 85768618557468) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 909811794976522266) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 891813892295540772) (lf 61029942616135) (lf 61029942616135)) (lf 3408193))) (node (node (node (lf 1400971) (lf 3375485) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 15033172052) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 5903651734897633214476) (lf 130305886871693) (lf 130305886871693)) (lf 16040911023)) (node (node (lf 10134659219) (lf 1144019866924613643) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 1035933474257403968) (lf 3959840787) (lf 3959840787)) (node (lf 5839151175) (lf 7674521155976508391444) (lf 5839151175) (lf 5839151175)) (lf 1040507)) (node (node (lf 18143888236557) (lf 918817893578801176) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 1144040757645852758) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424664186958) (lf 7453277323980437848090) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3326229)) (node (node (lf 88521223381137) (lf 136350985551916) (lf 88521223381137) (lf 88521223381137)) (node (lf 98531217821732469624815622) (lf 134702523777060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 1044936279760633894) (lf 127008828350631) (lf 127008828350631)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 8265123224305089069100) (lf 3422871587) (lf 3422871587)) (node (lf 7047028805) (lf 122058139672670) (lf 7047028805) (lf 7047028805)) (node (lf 7047258185) (lf 8560289146082511536176) (lf 7047258185) (lf 7047258185))) (node (node (lf 139271) (lf 10469212171) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 15435874404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 7453205258689818394636) (lf 7449862223) (lf 7449862223)) (lf 1007735)) (node (node (lf 1237015) (lf 123154631229526) (lf 1237015) (lf 1237015)) (node (lf 1107986675349635222) (lf 8265123239698251857992) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510256153) (lf 1044936278552674324) (lf 6510256153) (lf 6510256153)) (lf 14093884496544902398014)) (node (node (lf 8117414157133615939724) (lf 9150359765465805717532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 1103478675124649996) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332689952801) (lf 828753601639006240) (lf 53332689952801) (lf 53332689952801)) (lf 3277089))) (node (node (node (lf 1155205) (lf 3391845) (lf 1155205) (lf 1155205)) (node (lf 94569074278532) (lf 109964048269376) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 1103509466014089296) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906463915) (lf 1071967774337515594) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695883) (lf 1144008871808172043) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 1144016568389894202) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 8191120057635816423436) (lf 5436416017) (lf 5436416017)) (lf 1859763)) (node (node (lf 10805780631) (lf 9150359763266782461976) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 1008918473428697164) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844702937114) (lf 8560081966206000955414) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 17248821441)) (node (node (lf 12819112095) (lf 864776897073512476) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 1103509461987557396) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 8560289137286418513952) (lf 1892579) (lf 1892579)) (lf 3440941))) (node (node (node (lf 10201727108) (lf 3539313) (lf 10201727108) (lf 10201727108)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 7453151215494289850380) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 8560226107782356140102) (lf 7315497005) (lf 7315497005))) (node (node (lf 1319057) (lf 900822189384204346) (lf 1319057) (lf 1319057)) (node (lf 532529) (lf 1116998268757901376) (lf 532529) (lf 532529)) (node (lf 5839167571) (lf 7674737324360576057356) (lf 5839167571) (lf 5839167571)) (lf 2040055)) (node (node (lf 120407060603027) (lf 7527136356769936703512) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 136347495727188) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 6272640667264605274138) (lf 14832853197) (lf 14832853197)) (lf 3326221)) (node (node (lf 87045020344130017658339344) (lf 8486484144393913319452) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926681115941660810297348) (lf 134702523744288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65428391780423) (lf 7674728330355460833316) (lf 65428391780423) (lf 65428391780423)) (lf 3547567))) (node (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 17046683732) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 6493947545257412608012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773452463)) (node (node (lf 10403111059) (lf 981894675969933323) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8043699260418551283784) (lf 12550824099) (lf 12550824099)) (node (lf 5839052823) (lf 7305604288900155785236) (lf 5839052823) (lf 5839052823)) (lf 208915397509228)) (node (node (lf 1279038238836817932) (lf 83569595285528) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325179) (lf 9150593986731289870426) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195727) (lf 936849887898239002) (lf 123710025195727) (lf 123710025195727)) (lf 3277079)) (node (node (lf 123705863938193) (lf 8043645201829859950636) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007083520195) (lf 101166210785318) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805189808295) (lf 8781650069469870669862) (lf 135805189808295) (lf 135805189808295)) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p28717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb636586ec813301cc04c409780e6025a377c6cb0ddd1bce36586f28de31b2c3784e6f80ea39ba0b5c07502d505a603a816882df01d40b74ec5878e3b127e9c0431d453c760718f1c9fa31cdc38a4fcf807e3d0a7e6c06d01de05d40a847c18b8600ba0cdc85d0f8106660cd871303313cee01f8f3a9ceb1cfc1ab8e749f97199423f4f0d807e035c7864f75836201547ba4fc98382165a7d6c1c10b29001600285948fa720c43e943ad8e0a1c4c1d343a5875a1c1c1d247fd8faa1ff2799c0431da91e160208fac8ec321cc3c2474581a201c479985a10e8a1d82090c0ed026604827e3c0e100be0afc7e04fc585463f0e06d82ee9f830c941774fbf80ea071c7d94fbd837a031a7ddc0b50172165a3dac7b504c93a460228e909f73010c0314767807e3ac2058c76701613cee0a18f3a9e6712347994fb780863ac27dac42d00c53ece0748fb1894a031a794cf2901093ebe09f812f003a3d0a7d6c13d00bd1dd642887749f570e340ef4fa980de3cd27d3c85f0fbe1f741ca414182820c8a7d2c45309a93e8e7b181e69f430ee42204f9f81d23e6a7cec7ed0ff321d43fc4f9b80ee0af4063457d8e3215f2789c0b11e26048a7ccc0db1f2f0afc0634f95817203141754f938966165a7c8c0b905dd1dae3b580b09f1f02d406082ea8fa302c43b388510fa20d9a7c6c76101613e2e19983669f13167c48e4f8787160bba7c2c0c105dd3e0e160831a9e1300640588f090e8d1ee641887b89f0303dc7bfc1cb025d1f9643287e49efb090c7bdc22705411fd63ea87f49e533ca40584f79844e08fa3b1c76301613a6e05884c11d361d827bbc0db05cd3dd6078812084c30ccc1304f7389c615ac29e4f718ad62e2a7b7c1c51edb0b041c44f6181823d827a5c6c51e953dae07c81a29ed30b641ca4f6786be0e3a7b2c8890f9321ec3e44f638efa1e727b0c0b505dd3d7e07282ee9ebb203c3ea875e9eb7128c7acc3bf08053d5e02681188ebb1ee4418875c9eab0afc1774f2f80e6036c1488f2e9ea7081c2dc4f518dd23d3e37f886910f621e23d7c85d0f5d3d3605a8f1a9e971b3c3744f499112208643d88209e8f0b7c1c7486b90da21aa3b4c76901611c7e36b856f0e3d3d163088e7c9e87037c09f805e9e83129c0634f3f8966164a793c0d71e4d3cf613187b581623c243da47b390e61eca79dc0d700bd3ce610e85e104911e8e43287a29e6f014c0904f3580a602c478981289e67035405847c7910e1f1a3abc8750ead3cc63a9871e907b39c441e474d8d5a1d3441e4f2f8092025a796c8750f693cae0d381770162020c794c76110e61d52793c073007e025a3a7c7f501621d3c3b547658eca02c2792c3b31e4702c41fa87650fdf21943f747a78f4e20c43f94f21877214041fd4f1f81e23c4278ec0431d5d3c6e020805e9e3301e478bc4a1018d3c5678980b09e233c44058477d90ca1df2789c77d10ca1d92788c7671d920482787c42b0c011de643987789e1b04c402f478b90a21e2a785c1af02411e1e43a87868fd721cc3f54f0990ea1d8a783c39b07111d163a287a58f3207820b6c07502d91dfe3bf88510f493c163cd877190ea1dc23a6c88710c109163a687a68483090400f824482e301d407f81709e070894127485b8d2a1d463a8885a9e030084016823e9d2f011474b48858e3a1d4e442875310ef21dc37f4eff80ea05c2739c6cf1ce53bf606183889df708bc11886c29dbf0d642b38ede9df30b441c74ef7839a0e2477ac0c50b293bb637f85a31dda21e2779c6df0d961cf419386f09de308a40174eef85be3a1a776c87b10693bae37b871e90c7218c356481190da204240fc81f110e1e42774c6db0e5d3b9e41388390f993b96443881e9dc7207c44388669dc308042dc4edf83fa022c0cf4edd86b21c523a1c2c704e913ae27084eb07b600643f088730e853b6e3308ed98abe112c23f44db8dee1c6c3498885110e2152268c4d10172136a76bc4af1d713b56070805e9d1f0f1c74746f58e761bd2769c35306993b4676186f29d9f1ce4766c3570e29001605c80c30419000600380050002123c20a84ff07e6048c765c7f11d9321443bf4ec7817e00ba115c6ff108221b443e4229845208ac3614ec58952100a761c6db0b193b0606f81bd027e082a75fc4b3018d3af607e84f09d77158c2424eb98382163a75bc73d0de93ad636e86f29d67037c0de813f04193ac606f814900bd20ae439882a827704ec07b8114842b158c244420f842a02d41074eaf886a018a756c6cb0de93aae36586db0de13aa62d58ea7894a1362752c2ef01820842751c0e100c53a8621980629d3f03941764e9d81ca0e841774e9b90e6201a74cc2c30d013a3e03c84a908a116a62d485a50e29164603c83c11d1d16362c880c30b193a262518e889d2f038c21880629d2b07042d584a50b253a4e251842b08093a46071843100c13a3e23484a108a13a362518e8b8856100a744c42b09b13a1e37f838f10f221ec3eb4e858ace0d6c38a4e838ace1c52740c53b0dfe207c44388769cff08b413a4e7d8d8a1ba42e68e7b90d220fe43d883e9cf30a0473bc6ff0f82217443f4e758cca158c38a44cf81fa041c0ce44c7898e133c0634e738dd21c744338e71910e2212737c10702d539b632c82dd0d3139ae32b84609cd339a42888515159939a6564852715c9) (ReplayFast.packedGroup 6 0x432e0df80c6a1930394863c1c1018d43162588408a1870af417550c18946135285fc0df1f1942f666980331a3d42ee32a908ca173138429e50b788b2115462d50b585ba3a1a859c69521631d444374f499e9214f2857c0e701b23182856c53908793f6e01d8fdaa15701dc16380c6a153198432550a781da03c462550a5820a3bfa789c0531e25428e028802ea1431cdc396509f8b821b94361509d8552086c13c8262a13712742eb83f4a133031405c824f003e018a1f7c4a907dd3c560d48f15024d425e1a1874285e3036c04d42e985e202dc174509586d20be41a350938ace02540d150918c4e1884550508f875e402c2dc508d8b7a1732845c5bd0d59047639e8714822f047400e8116a113195443b508786be1bfc3e7833aa10b09bc63e508389661a02840c0dd09ad41fe39e832b0de10fbe1e3840487cf0f9c01083eea0fb1db43a88698a0f7037404d43e987820fa283cc3d908c941de1af833aa0eb195c3a5505b8cae416a839c73f0b5d41c61378ed2a0df08041d450638abe418a29fc56d0a7d41b6355833ca0d70b1c1c450698fc62022231c4bb0cae118a0ffc3530e2907be0ff81ef018d419e16e8284a0cb12dc2d750638896154a830c26f0c95417e4138540a0bb09bc1a348259006209282dc07100d612ec231505980da01ac82bc1db02f941562708540a0a701c424c87f6a0a301cc06c80c6847f007411f4edf8ace3b7c1ac80c700e6067a827c7110e2611fa826c55f0ab1412e0ef8ff9010141260258098a08f1d5c3f650458382039c7d8486380a614044318ecb0251410e0bd8080a08316fc324503f8aca068a81ecceb0bc2337281dc55d0ac605ac00e8098a07300fc04c503780ea16140635035838603fc0b450338cca121a818c54d1cdd16de05c85bf1fb916c62db87050b6140be0408ff903c140b675b86f5042140ae0708ea1808a3a823aec2b1043a1d72814c0cf006e1174042502782d205b40838552a04b011c08c47c18b8a1f027c2c4a50b2917e601580fb01fa102c2f9c5f30bf21b0a79ccf8504150f2e1e583c90d851ed603782b306661ed214ac2951e71408e27d8122a04300fc79782910136159c0ce835905e1407e07482eea03b12443fb501b8392031a80cc5ab0425405e330864ea02b19e43964fd981c201047ec500d87120d54806501382863cca808c2c305cd403e3db877d1ee9054619982b30ec21ecc0a8801304c9054619981b102a1403617c834c86db0db4063500b858207347d95009839a3afa803c681200b16fc32750038b421302800c3b307e53ffe0978ffd8056100a7fdc1e101063fe63ab879a9fef0f141f54feb89663faa7fac4af08153afe1678ebe9fe712bc2044ff18ee61d627f7c3bf1fdb12bc2014feb8e563f727f4c45d01053abe0718eae9fcf128c2014fe58b42078200cc1231d9200627f1c77d1e153f863f1845307b93d8e2ce84fb03c23d8c0914fdf8a0204a23d2c7f70f493f7616786809fb713cc0874fd9828e017a7d0c5d508153e36021805e9e9b0ecc1fa4f3988f6026a14fc66305390a6e14f871105353cc632a88388e470b3c39183889e57201c26041938326025a794c6610e293c8606e847901353b461df83ea9d57198c150475d81021d741314ea58caa39ce37f8e6b8fba0e421e2c3c507861b0a443c1b30fed220e39a8eaa8ea71d4c38d488181be051478d487f9e9a04ba43ec42d1f7121ee4028878864303dc097431986321aec19047a78f4e0fd243ac06b1e5121ce37b8f3089d7032c79544e989d213aa130c06f04c121b60388fa08afb127c2be486580ae3ce2431c4971e41218637b8e7290bb1b2c768485381ca3a92090c1a9024114fe37c853e8a771be429d45cf8d8e173a2e8c6c70ba105460368150810b01ac042408780d6021a131c06f04c5054e036815282ab01b40aa43f780ae0fda1fac05707e902060358080887f01c421f43f380ae0fca1fdc05707f50fe602b83f884930154124412980a604a2091c053024504960298124824f014c093443d80e210f2041c06b0105214625d8e6a89eb1b2427a426580de0992220c07108811ba636286e88e371bdc38d43378df60cda2a0c6f90a8114f637c853c867b1bec19e433b8df60cea19cc6fb06711c7637b871c8ba71b1c2e945cb8d8e172a2e6c6c70b99213e436886281eb21b407a484d90da21323d6c86d0f5921064368840907321ec430480190f620023dec87b0f791d2643287489033219440c477390ca1dca3fbc8731f191f7e43987f68fbb1f7c3ee47cf8fbe1f3a3e2c7df0f891ec63ef87b08f2f1f7c3cb4837907220da413c839104d201641c88048f2b20e43ca484990ba213a401c85d1005210e42e88428d5b221c3564833910e21223eac7d5106520763ea881c901f1f5440747e98faa1fa2418c83110a520be428882e9037214440d479f90a21e7a3a3c8750e8d1f8e43a87e28dff220c37f487991021bfa430c8790dfd1db643f86fe8e9721f437f46ad90c21ab207ac76d01e900663a580188e931d2400c47478e8e00621b2c33303620acc1b24f0b81e2014c7854fcd834e3f327ebc0d7007e017a7b9c6f91ee51c7e37b871e8e8701dc3a146f58d961bd275ac6cb1d693ade3658eb69fab01447504e8981c63a22754c0e71d51114603c8450813701cc04d427580ee09d273fc0771cfd)) (q (ReplayFast.packedGroup 6 0x141c52b47338c8a1cca8fcc6db0e6147de28d850712d508460dd8210a3eb3d9438e4bed8b3616845f651f38a3a141c54451b78a361474530513d8aca44f2817c0cb205d3d8e0d68f628f6b06c43da502181b640823a7c49b0e9d44de30891369ff7032c7fd50ff8e1243fa2f1c6d50bc5457e1da915ea1bf129486f50d189224342431c1b710c53e2e1598f8aa06f071c81b45f9896217e275fc0731d7d463e33191b6a31303bc8c74035806a46228a6c1b3229921ee2af887aa1af127486b4fe9819e3fa281dc5652075410e019904284c30acc130457d837215f2432c2b510c92186362886090bb1bd442e51ed8ac247b28e2c48d238946f60e391bca3e3071c8cf5191806646428bac56722e93a761618e9ca22f158c88b50bb8c1e42ea870c0dd21c10a5606e82948243014c0904fb581c23ed28efc73923bd45460e39150a36717a48d951818e6a46028a0c03f228147be0e390309dd31cd47744e7f858a39fa354c6a90a8147b60b08556a3d712cc8f4c2c9018d479e37b86f91259479635d8346a3c70b441d551e190d61ba23dfc2f906350a0e141866305b622b2141c6530cc6198414188ad11a6231c3df823b0c4221048f085d28507194c035806f050547861ec88c88507198c45688d304760a0a8efc37522a5423630a823b0cba42328eec83f0f55476e014801d0485064e06c8192a3b319542e551d78d820c7a1fbc3b307ed475625981cd0e56164a8a1c21d2285474e39b8730a3a3013408d46198c3e18643128b90a39f038417751cd8c52189c5974b318c1e187c30e8b30a3972cbc30b8b2ca393449c34a5151820e454275fc0d71d7d40e601f84352281267606b90389337010407b813d022926664cc899d07b2266a8e3c2891ef147161da8455087945762f6915ca387041c2a88efea3830ba415e82a2a37f00f420e85c707b946f6255854f0b2546ee33085c3089219228dcc997047626c28dbc26f053946d60fc83590e720ea28d9c6b70d621af477d91b1857e093a8d7c04b012d41a620d845d006e033c24783b320d2458c3f687ef0fc6202c1ed851f098141a620d845d006e033c286851307b641a426051ad8a1a144c28c8b588e9f01b402b84f903661d3c8b151ab808a10cc03051a980ce019405c80210805469e32d85caa26f1b442de91370dd146962b381a2a347060c04c51a18caa1a4a7fdc0331ff5467e2a7816aa33b06a40688f12a09705ec065904aa3373b2c1fd51998d721b041915197836e140409151958caa1bfa8c9c55f090946460bd80cb0105463e0198179021d46363b987889ff705ec7fd518b88b6020a6acc033019635628c4c27f0109461e2bc87d50f05178e33485e2a30b0d540b551838f061f542bd439f873e407a8c0c6db0dd945fe09b81a903cd45f60b082f906913fc61228248843f088410f86ac8c131fc43f78ec90eca003409144eb80da13aa302c6090d6e18126acc17b1fe132768be8d5902f232728bec17b02ea321a8bdc6cf0e3545e62258648a2ef0adc78a51758cca0254244517386aa0e228b8c3b9087943560d790d49fe3020c7f8810ea24319748905047a08e020a377c6df064e1bba731c2df07293986124877f025137fe1098359041937ee7308dfd1bf6175c6ff4e61a2e239842ec8e62a2e3176c2f08e66a2df38d42f08e48a2db19a438d516b871e45a63ee8890a1270d6c84951678ac21c5287fc70d21fd45961a98348a2c70ecc20883f2a2c300fc06b8060a2bf123422a843d07b61f943fd515d896210128adc6750b7e18028acc47322af0f04228515581de05e40a951538dc61cba8a8c54d1dfd453e04b809b1d070d54741514d8a7205528a5c1af01e204a28a4c3cf0d85451e05983c1009e00ba8a2c54f1d1d450e1588248a283035c031513f841213342da513d86b6067c81f80f91dfd42561a89094a277254c4d8810d14f144e61278025018d44de434883f0b95207e40f817ca26b0d4438a51338dc21cb2766c73f1d9944c60208064a25f1b7c31886eca20f1b8c1ba910690f7112c2434845900a2112428c87b10a144b61ad8665012a0a82895c65d04760b64143500580f201dc802512985a21a52893c84110b1449636e86ef8e7a1bba705ce0b19a609ec70d512386ba1cba890c23b0ba5447e25c86929e130ee4784511d840e052a88dc4c90b71445e03c8073004e006c3309116a23301cc011801b00ea04640d04d058ace121267dcd0519f605dc62b51118aba444288bc487090a13241f5511580e601dc87d829aa2170d6403980752215444e6818177189d443e362910ea22301e403a85810aad443e7a7910d8c4e1ba2885c5650402067a884c0730046006c03a81190331441e39c87308bcf179c3614db983b636e2882c76d0ea21a4a881c357220301cc00d8077004a43fe12182a290b7216c3b650fd8eda210c2e550fb8036009412146978eda1d4434b490b8cae195448550f98df620e287bc65710f143d60fc83a8a1e701cc03a856503f6067a878c17b02ea322a877c0bd01660baa876c7510ed943ae41f88390d4e1732874c2c5045a093a873c2bf1e054396025809aa1c708cc11a86c2a1c341ec1ad8098a1bf165486ec0b509ad436e7ce8440a1b312641dc85e107f5435e2f083f8a1ab03c478950d380e2125c3fb50d18b3615ea867c0db0516026a866c6d50e39) (ReplayFast.packedGroup 6 0x4ae6372934f0d850a1e32f828686034ae41805355863e4d4e08186c2a6a302dc05a838892c7258c720534f85f64d3a790c04b1e414d3e17e802ea69b0b341274f6586be3bac7b2833a92c7391438c8e2492c325844b14e4f9c3e393c1c68dbea3eb02546824e698d820c6a57ac35f23ea0cea568ce6915a22b7c28d8af4a69707ec2d8433786be0cda971d1f725c54d260278118a68f072c18c53458aca48d207dc0fb01fa1b0a9a1c0b90186084a0fbc2fd063507ae0fb81eaa6830b7c528533f8ace40ca99ec5610aa54cee194831a8f6b08743da533986be433290fd21f14ed4cde044819ea27b07bc063808922794cd62778554977b2ef48bd4aeb8f661e621b6c26f21290dae1b5836c9593198c2b28ecc92cf0d6c04482e50541258e4b38ade92c3258428589610a4a258a4aec95d0a1a2b224bac50d12e92b66161872e92c32b6428c896092f74cdc99a85230a1a2c6a4b3caeb0a1a259a296c5210a5a25ea5a4cb490a42142c58a4b4996921454584446d88da1c5299bcb4f1302145c588533592e614244c45333a49a017a725ce4b1c361a34721533182c21562997c23b141d4b9e9738876a65b45a438e532b8dba1cec994c62b0dd93d2636b857109c63d2438d532791121c721c1c355070605641a4462387ae188c8904aff87b20f5c57f4a1189c22842262c4cd098a031a992c1610691264628c8990a64714444f6532182c2495a98fc7bd0fad4c767ae84c0a63714942858982a633211c41f87dd10ae0e3c9798694a62f1b5c27185711e923baa98ac73523f24c042c7531381224692988c84121754c3e3159180a61b0b7c3108694a6170ca43784fa79f4e1a62984c2dd1cda4be41c75307a24e1a62982c2dd216a4c0e41c926d86ba215c9368ee8a6031cd477484b323f14bfe255858e8997130c26552fd81be019a97dc4bb20f94b9625c8460a04b0674812819ea5c74b8c583851312d1487e90f8a5a92df4b9458b850d12dd4be63a887daa5ef18348c052f58dc21cba979c66706ba3ba2978c7d71ed1488632c86170cd24882977c1dd24cb499437f52ed85b61a52975c7710fd94ba616e885a8d2f0b7434b52e79dca14f2972c5090a46260a971c50f0a5225ea970c56f22d9284e16e8a12a5bf0ca437952dd860e0d1a964d2c90ab14b6e16e8694a5b300a401684f0a5af29f48f98a9aa5ab02e42ca52d3a0ae29da967c1dd0729488616d929c85030b6c14051b780ea4af25accb59236e488496752d185fe0d1a930cb59236e4ae44c091ad169d2d665ac926125a12d665a58b590a2a2c2a968cb290a122dba967cb4f0a1e2c42966c51115014b2e25584ad10894b262558594a58f4b1c54a856b15154b1e2b7856d15014b1696189510a322a0a961c52b258314444a652bf86aa4abc1a481bf03394af61a4834b00ee0bfa95dc07500ee0d2a95cc52b0a22149c4b54301860214642968b16860325bc28a898285ff0bfc180802ea56f01d403981a0a56b3e541d552b386de0ea2958c4bd1cd94abe0ce81a101b2084a956c2dd071d4aae381872ea5530d1c953c6430d854a960878f0503c14a8e39c836f0e613c7e0298f1ea54307f41d5529f8cd2136a93ec36905f249f294ed0b31e954a6e30386030962100a920c4e324814a6636b871ca52f0be41bf8348a52b0be41bf8346a52720e4948c7d7072949b63338694908b1cd4422473386a21ccc39c926ca51f011c04b528d904e4a2e32d887896cb15b45b252898ae215b45b752878842107c20c8e50a50b1afc1a352839d8a1812940c6cb05f249fe36f86c2a4fb1efc1918325025d28462718a10a4f7197441c52798d9220e293bc8310fe549d62b88b6aa4e7142c5b85271821a2562937c6af0d621802936c36f23c949ae2b7871a906720cc4334f458b7a1b447a24ef986ba3be2919d23316ad49a617c92678dca0c7a932c7dd1ed1498e2838b1ca4c3142c2908b16a4bf154436148458db61cb22e8c465108a1742308c6d10c2145261e69148a4bb142c28e8b6aa4b703a417352598d661c5292bc35105f20da41a452558a22272a929c4a10b5d415e2858a8287271e5c3ee81db06a63b4c1a3814d06ba415c1c9807b05a20a82308c6110dd144de32d9136a4a30dfc3718730a49f0be484f524d808a10da735ce6b112147968f2873093ab142c4ea524b85f20df41a352498d9e1b545c8524784561732922c4a109b1490e36e860aa48315c429d4ee39dc615025b2c56f16c904761ab811ca47f1cd48fc523d858e48ee0e28388a47300ac0108118a46f00a477f44cb8996031a91ac6cb0e761c52919c511169907ae0f580c6a2671cdc8994bbd977a222a918c31d245f070c07f816aa45b039c26c473386de1cca915c61d0d29481637b9204a45316f4307865521f945b636a916ca44f42ec34a922584a21792911c37d06390cae0f8832b075147de28f91f6a44314442938b06a43f47f42848a82a43b15c45b6521b8042090a90cc6af0e29485e0dd83aa8e671ce4399411d8d96047290ac0c104252b1e1af8ac6a427182c301862b0805484626485aea1171b64845520f8c56180a906c0510911482e1f28488977b21ac7a54bb1977a2ec438c8bc2a4131b143648a7ca19b19a486652078376031a902c83910d23d2a78ac0531e29480e16f907ca4030af417751ff8a0e2b228fec51b23f7))) (q (q (ReplayFast.packedGroup 6 0x6c96f805ea8cf05dc0f054658fde0fd2a31c07700ea51861a8834a926b188449a54238dc216fca11545f85de0a6a9f6c02b09da41349f685528887110c2bf8552a65b0d7c9969358a8bb1b1430b885aa36743a48d9864aa4571954915545b895a3f72a2cd45914f939ee73d90baa8b30f64537543b8a9e3ae261ecf970c050496076812497c72f8c61e943b0d9629cc54484f30a42295c0a48c190866308aa2bca97047627c25f1d43b0e161c0453984f317c651646168e970b72515c61f5459a87629cc2798be30e161c04a2a8433086a30ac2dc94578b422a0aa2ac6cb0c6d2f8e38587010d962fbc5f184331d2e16e45ac54538086090c11382410e1a1c248a08fd3054151463f58814a89f08ec4f5544d983a41a460d544b9fae068aa24c4f314f918467a78610a88308042d9474d8e9a172a61ec94d288214945394bed8eae46425f4cbed187a2fa2a23c7eb0fc130f62ce85a11879511623c9048a08f033c9d98459208d510e32a85bd21f951063658a88a87f0114768543d8d962362a1dc6cb0c4e50e63108b72930b14944c2543781b6068aa1ac2050b714ea601d93a8a8671c2c35980bf270a163a619c4ff09f630caa18c6630b7e192a9c6d10706f2477a980c36f260248fc77483510e724e34959542f81f247c2a16c6fb1d0d50ae1b783a6a2470e3c3339122a8531b0c188860aa84f09ac76954258cce1a4aa11c6730c01508633991dea83f1be43a5541d81be08321bcc4b306f1506e3398844a60f4c1c2e951ed889647b29b6c1c726d9506637086730c05505e0168025003e0d5496852a581da06a495254158aba15940b55381807e4e02a09c04920f5497e92f834ca823198c137834b068e1afc08291f10c9d3556364894a993350446aa8c9889b7183c33486d509b54e3e03b82c9271d50460bd8c989cd31ae4734533589fe4cd2a07c1ab01a61daaa06d40d1bb6386c1288df6a81b503412b82531bd150366e582551b81469e39c83770e61355e1ea91a6993716bc07385b2990b32140bc817519353216642817b1aad33fe67f8c5c9a133f9c683c02100c533f667e81771a0d33fe684817719fd326664c8175190135560bc8d54a813189ca04540b84762a82858d0b10d315026310861b17213fe6065817b23223fe40f45407849e0c3477d540581e2048aa01c0f102a550061ac819ea7ff438c13a53fd838a0d0c81353fb8956455a9fcc22d0bde093a9fbc57901d614dc0b553f5a1c61d0a9f9c6e70c6d4fc61dc849507e9282e32c865514154fbe05a80c309a94fb60e38168a7d701bc0368c7ca7d3124c24e8cde9f4706a47d153e783524f9c7d1cfa31e6d4f9e0998c56a7cb3a5c2dc53e38fd21d7a9f0c04304854f7e1ad86632689470637687030e0e470417753dd81be06f410953db8e7616e27f2c0d31fc93d560708f54a55f4abc0de819ca6cf03fc9b353d9808204629ebc0df04254f5625483c7081545ae86682df22d54f4e1618f911d31400e20a9002a7a3127c33852538896413250ac57f24a6154a49ec4ab08a124ee50a893d0a3a24ea9e7ca17144a147c49f4a158a56149450a53cd8af2054c3c3882c911b07c41b983a49093212444653cb889e154a41ed0cd107a42ea9e4c32503f20e92902c6c524094f1e0289360a10311bc84053c58e761bb2741c6611d053c5e0dd807501ce3c5a783c1bf1e0d4f0e0c3816aa7831bd426c53bf836e13ec5bf53bd8936458a9ddc48f09fe458a9dcc77b0ee204427d8c0e3039a3ec29dbc0df0b714ed603b82c5018d4ece24a83b907e54ec62118feea75f03bc0d38152a75b09d411a8648a75703fc8f84fdf836e3f7a9d4c3b308224e9e27983daa74b0374250846f0132008422853a389763bb29d0c5bf20c1214632b8850a73f45a49ac539d82c20d541a4539b88721922913c14f1ee51cce3998552845708ac8d350b1a1621ba282ec35320b921362de86551112222c446883f109a1d449135399a0c209bc94253978c4e0b6c32c929ca0c3198c830533f8bfa4d32195c73d065548462b192109f1706c47c5533582664e5a959c73925654cc604a933ea31f15849984ebf839a3afa066c353231d00d6066803490f7198443d50438196410a8fcc73523f14c2e2b09334a2ef1b7c39d930a9e2301548bb460980a63c42241c0530c111206241870f090100e601c84190766171c27983dea72f06a45bf527b8d8e49ea875c6c721d54e5617282e3018d4e4e1ae8f46a3f31b6c39682cf23f14e4602080608cff1b8433f872ea71f039c7a0538d874e0de616190c886ef0de41bb80c6a5670d44959538b808a01929c4d36905d54e1e0398079090d4e1603a80790ab14e0e35c86bb021146de1aa807500ee02ec05e900d236d4e0606b809a8bf717ec361537f86b2080481f537d839a0e229bdd06b037e07140cf5215816e485295ec02f02ba4af259bc52b166d4de618786c2a6ef1bec51e537580ea01dc1a653738e0e068a9b8c35f255948de91b8274a6c301e49b0536f8b2646f49b6c1cd06910ce61af8338a6d73e142ab533582be4cd29b4c2bd0586192a9b3c1c3025d4d9616c825c9fd300dc7f45363838a3bfa11fc029047d4d861e0802e9b7b166c6de4b7f81da048a1e6c3cd08a12da69448b690ade2dfa9afc2cb049d4d762578404a6b7140486a535986be0e429abc15b0aa9) (ReplayFast.packedGroup 6 0x3f0462a825727c2313aa6bc0b501823c0c1278c4f003e00b402f80630262535c632825718ae31541928f54a9af0c346268ea129ae10d462d8c5d18c2526476593baa9630bac62a474f861a313409b8c4918ae52c41868c4d026e31240e18c4b026202d402f8043189e0adc3a7825318c915ee27c93bd0af646ae41787f08e9f04c48d58c5b00ce10b421a8c5d18c2034c3a754c98a020fe2a62c1a50576127478a850118c6071c62590a700da182278ac4831e2a01bc1fdc01118a60fec2ea90e8a97f0a2417554b9926a031c16094b2a96f17f4a4351c1a9563162116c22d295a3f027e3c2a9056a315463380e9094e3e5a7e0c30d01c20afc1278fc100be3f1c0a54fc19892038415f804518ae47047e080e100ce318463284370bfa52e28e0c04518b617541868c4d01c2319420f81372382019c2158c5d09fe526476583f6a38303847e04fbd81ca3ef28cdc48d1f630ed421f4e9d8596038c1868c4d0352535474b80631f62316c00f8c630766093c28085d52336049a186d4a71d3a319406f8c5702923edc627825718aa0e8418691c106593a4e2158d071d2552d63448c60a9671a2c62a54a798a23a7463294b318ce529c62a94b51e66094c62754a79d3a529aa59cc512966532462a54b38586531274ed4b718ba52fc63394b31d3952de21694b69d3b315c74e8c54a96f037ca5b54e1859e45742588027018d39860da8053001e1d9479a87a300260922007c00d001e39828a5c2a7057e314410e82490efe452aa6ec1a929b9537ea5e8c60a6a704049a954dd989206ac1898c58a9b71a2463254d998be4f5462e54a38612315a74dce9718b6038c0318e9b18ba17ac3f88ec9024d3a6e0218c4f04a2315462b80e100ce0524626825318ca008474d8e8d18c13a6ea51848d00e2034c2168ea100ce018c62d90b70042457463394d718a2015415c8c57028631242d0841b03523a6aa6bc42d0be2426420254d5803601e4059893518be3194031843518c210b44068c5ca9a7038406354d183560ab43fb54cd80de0acc3b24f9f85560ac462a8f9f18a552ee1e38e8ca9630c2c62850a3878a428aa57d4af18ad3e1e3488c64901b105406981cf0772015c2468071101a31549fc94bb0ff61d940d281ab035a06a40d38c5918c63124625848d0d1a319c2208537245e05c48ea8355207d203606983b9091a038481590b72962318c40681ab0352069c62c8c49189601d4804900318ce202c3f783f50bc20c4c628480da99a04c481590b701c2034c02b848d00e216848018807101a1fdc3cf82a71f0e079aa66d4b118c640ac85b8c5b01c2034c246805f003a400c40587ef27763dfc62454b1a05642dc069848d0b3e130440587ef296152eea5d81a9034e3124625949d26cd52ee9fc805700e2123406987f7100e0ee43f783f50baa4ecc069848d200613fc85b868d189210cc9c585430c6a319c0a180b70172220c34053f9854e0aa415582af18a631449fc8c66a96313e49d954958d1a3152117c22d044a0a6c630848f00ae09dc63294bb189a034ca66835705461c0c38781a3045e0e6462b422f845a314c037822f042e00a462c8347075252c415981690ec6525462554cf8926319aa66c22d044a3d5414d54cb989e095c62a54b3a9663144a64cc571f6e094462754b3a97e319c16685ef049e007ca5954bfa97e3154a5a94c8a97f52d48158c5b093a52fc8b187f3048a3ccc62794cb057e5312a65cc510572178410c8248a993037c03384352981531e21a8066a98b3d7c1d08c56a9871a3463354c18d1a3182a5fc4ff18923ebe0de8faea97b1a4462a54bb98ae3a74a5cc68918cd52de03394b58292315aa59ceb118ad52c60da94af86163122a56c30b18ad52ae1838c56a953109c2a154a78d163192a52c25504a23194627868d1e3a3182a51cec518bd4fa63488c6090cb0d548d247a78f4e31941298c4f2026315a3d3d4a1081a40ac62d842d086a31749f485e107661e9c43254a181c2527e033949d8286315a2f5c5e1076612741fd45e78bd6179a6d0c42522b933ee2cf8da096af14942958b5695f3326467d4ac7958e2be29e7cadb06be2af2696cd2b0b3634b2769c3531da524ee49d93cea6af24e44cb810d13d534862b0935697f32fe4690845b18c12fe622e845518bd2f165e28bf929262ea2a4dc3b3213552660d484ff024d525e0768608a92b3cb4130549389fe2f8aa47c6cb291d5246365832d1741523e1968c18a91b011c08d548b901252263fc843ea9072f8c619c6cb1866141c2888a7c98671b2ca418a7697a313fc27c8bd0979713ec5f14bb397962ecc6198be2a90f12c420554858a162c62a41c50b15355206789848328ff00541f94ed39da607141a341f383e616caa3ec1c70a8a05b2938d271136d4e460719390a8f7171c5864ab78dee1bec55b54798cb620e2a3bc329063151d67f18758923f03842a1c04500c511c6238854327f5245e1af942c92232444285851d123d24464888511122d24d63138934a8e71b3c44254718ad2441aa37c65320094dd62789280a2270d449ba4e858cca3a1285ac6bb0d7e18026a8c6592169340e177911499f3444c67c4c93992635440bc8d02a8db401c3264f09892a3c22a35c4e30a7951a637d81db25254b7e17c937499ff01dc03a82f91da5327664e8cfe926b183449a86df0166)) (q (ReplayFast.packedGroup 6 0x319a18bd4ab01450ae62fa85fa814731441558c55034a008c15394d318a23e7c63082b118a60aac62a82b718b20ae463380a3054e03ac0d28b970966318c953878f1e0e0e2417e8c4d07160e64321859f26aa0c5c9f38c488f1f0ae463384ad18be12c462e83b90966318c1588c53056e316405780eb065e0d0c6258539229a1e3c9bcc7fd08814a9e15c867918cd3e7e15c8c67034a129c7cf4fc79f8e0ac462847298e524a9a993c4ef257146fe2148fe6a1af0b0c06382ef0966441a792c49305761d922bdc59f035a31742478f250cd215ea792c59f035a073c2b48c5d091e12dc3448c650b6213e42bd866f123a3c9286acc5b18ba0ecc247805700f2103441781a509564354633830d189a0384a698f971f360b046288c5318b217840d594652999435625581a521a30b0ca694f118fea316c20685a1105e06945cb8f1118ba015c24783b32776458c34683f5189213e463385d518c619043228feb18a6316403781ab071a53443cc81e7026204bc62b82fd02064de2788c6910d1a319463385ed27a92fe641784b718be2fe424684c08fab12c40d282c329a6006c49a8fb518c91d160388491105e12c41868c4d034a04dc27d8f1118b20b3c3a28c5501c2534ca70893518c91d1627d813700aa01c40d684910b4220bc0d282ab0e8a1dac86a8f1302e61f549fb8c4a9d370c34626843501d2019c0d294d51e82319c031802121a2314474d8fe718b93a6e1868c4d02621e9c63181ad294231242808e9aa1a303a421a80671eaa0c9462b4f4185863d02853c25104aa313c78e8c649f47529462a4f25905e015c186902b189a316c0d6840f1e4923e615a82628f4f038c25281a50f4e319449a80c71f46429c16688f8a14f3154632868b18cd3e8e25280e3034a319449a8f9711f3093462847a781c612943a78c5d061a31340d288f918aa3e6c62994d5018e3e5c80582c318a2316463381ab0f4e312427f8e9a91f33a5c78e80e3094a1d3c62e81a518b60ecc20888f918be01e40638c5727f20c3462680d1189e53ac62481a909fe341c24e8c67059a09446284d0789060fca47cc74f18ba316c20893f9061a313406880e300e2125462b94eb189206a427f94808e9f3fb4010874f18ca3abc40ec0211f6a31549fc830d189a03441e38c5f00e20efc62d83c900562e5c630848117f212342d0841b098223e440488070ff21fdca6891c5034e316429b8c4b1fe6493c9b1474f9fda0f1c62f83bf18b60ec43a78c6117f21234630841d105e0c3462685a10982202c3f291bf189e3f4ca5e474f9fda038c68343f7834a0a9c157832ba9a63152126c25304aa313c7e98c54839309148a141a5834a10341958c61016a150c20d8c5a834b0cac63081a50922318c0e68c59039631240e08c4d038e429c41785a1026e527c7d141a586563184417824d18a206945cc83f721ae3134a2e874f18b207240e281cd1892429c631859f026e13ec789812305721e0c407881d0faa1304299852f21a2195c93c86cf264d1d3e1958c61105e0fdca2e90d7189a09346288055034a0adc058879f291631240e58c630b3e527c3a781e6a94f0084030549f816a03041c5838d05de31523a7c1cb0e9e318aa45c24d18a201541958c61105e51740d282b70eca1e8c1248013026e1822a2ec32b18c220bc1268c5100da02ac62581c3038a071c6248c5918c613ec73053ef901e130286bc24d294d20be06994d687ef17541fb8c5d065631841868c4d105e109c62d85a107ee31749ea832b18c2317c5fc83b529161302417c3f718ba030c20443f7905e0fda809c40f20010fde1958c6107ee31240de8c4d0396318c2cf85b1082a13e458b482f8656318424783f71892070c625806d034a09346288055037a313406981c918b20adc058882f0eca1fbc0e58c630186030420684f921a20fe486b87170baa1a0463343f7849a0fdca538c4c87ef13fc1958c61082a123c1268c5100aa06945cc80d30b4204dc7ba87830efa1fd4407881d07e60fe486b84c10a66004432b876505565172195c24d18a202d41868c4d065631949f78c5504a6315c6278fb9202610ac1fb8c4918ba52663f88ec91eeb04dca4c43f7865631941268c51081a10ac2188c5d18b6176c1fb84f909fe3dd463153ef86563194126902384aa314273ac4ff18910cae1868c4d049a31445cb863518aa0aac068832a8c6b10d406180b501820bac80f84d91cea4fba195c435016a0cac1cfc13100cd0cae21a863518c60e7ca4f806d001a312c0e181c518920cac81146358c6a3dd60e58c488c6b071c62581cd18b209346288f7506571dfc195439f8936539c62e432b849a314478e8c4f043210d405a80c1049209442ea8c5700ce31541cf901f065618d2a4fc435049a314402a81a501623b24a4f8c4929d2318c0e681c718b23dd4625549f816a527aa75c14300cd53a61868c4d049a314481190a7038a316427d8f10a047069481154e7893e125c6338c5f078e4572a72c64518a5538e06894d7861a3132a62c30d026e3132a57d49d00bd093612694ae9d3b1e0c3fa83f8849b535c2ea830d189a09342f785f118ce317409b849d016a3a8462d830d189a0304a718c61086a019c74e8c59298a034462b8c55064a407aa71c49d0766034c20794c507ea31643f881c5039a3b248538fdf18c50936126811f18ca) (ReplayFast.packedGroup 6 0x140a0e4c155294a3142094c5e702aa31441958c5d02023124051812907f6319c2f08e6118b20b047d141298bce0554628832b18ba040462480eb0142538c62a82c3057a04a46338c530f0217840e443fb8bce040462480a301d60b3c1648c5918a606d47d44155820231241958c5d09fe0fec15f8c5529c6040462482cb18b206d41628c5300de028c0aa43fb862a318c0578c4b0202312405180eb0046069418b85e707f6319c10c84b3018e3cd40d481b5189a31643958fbb0b2a059c104838887f715f41fd45e7865631740808e748afb02bc6258107020200ac00e802300522e5c12792b90bd23f04a4a4425895650ea1fdc31518c6008c0d28c61094a17da18bc023034a032441780c7094a318218ac31718a20fec1658101189206dc1958c5d0a0202bc6258107020a028c0758b97084a3cd4037807118a6317c32383150d851096014842487f70c5c628802907f6538c62a82bf084b17fc2ea824e87f731641fd832b18ba03ac0808c49036e14040578c4b020a028c79a821918ce0c74371871912490fee1958c5d01d604046248fdf0f061fd43be831718a206dc28080530146109479a94cd07f510960578c4b020e2e5ca718c55057e501c2ea85fe862f0c5c62a832b18ba109463385e10afa040462481b70a02028c07585ff001e3cd22bec32b18ba040462480eb057a314c2be8fde8a07398462c8c5707323d7a212c31718aa040462481b70656317428080a301d60b0c21282191e690c5e0808c49036e0cac62e8501014603aca71830d189a52946338219043f04dc789421980de01c4629864518bd05560758f34815f02bc10c8c6700460694161842529a608646338101189206bc036832b18ba014c051848b095a12cc253876b18be318c63087f50772140420a83f2815f31540aa94e30bea0cac62e8023034a02ba0aad4e30432319c2f38c51020231240d7832b18ba03ac0d280c5059e0b2462c8c5306660c5c2fa8155093614dc631867b0b2d086610c8c5529c6087a10cc219065631742f38c510bc2040462482bd18a613fc8a5421f865617cc62e42198656317424e85e718a21784080814d189206bc0368053014603ac01181a5172a2e6417e810909ba17fc3b4876b1e6a09143fa85010a0652941248c6318aa005c10c821f1f660fd43d48c61082e09722ffc32b18ba040462480eb00460694064882f018e318425284a118c6218c62f45e78052179c2ff94e3236231522ffc5f50656317401181a5091612742478c6718c20b342fbc0e3018d179ea5585e718ca17dc41794e318c217ee74d8c548bef179c63285ef0656317463385f3893a17ca2fac32b18ba17ce0808c4900da06bc07580a309fe3cd22f3cc59029a0cac62e81010046069430685e7059a17cc057c48b091e02bc06345f382020cac0a6860d0bce0b3421285f50baa31240d7806d18ba014c05180eb0056007401181a5172e1da43b580b10fa61fd47648fdf18c612cc06380af082e0fd41dc8c5f0be61c5c99385968be73e2ca7245e7a70642d430086bd02110d9605c84028657040462480a301d60cac24584af0952128c6318c5f18c206dc038882f09f63cd2195c02b08060d943c1880f081a0c342158427189a318462d85a117f23c4462a832b0faa533a1b2c101189200ac0d28b970bce31641b280ad035206bc6268c4b020a041c20585f70be631848578c67085252e463245f7865631540158b97081617cca6143658202312407583648bcf040462480eb036a0d96a628f36865704046248053014600ac1b282bf05820af46288c5918a606d4037832b0eca20bc7458c608afb1dfc8a1436580460694a69432b8f463e848a143178f1a1f4c3dc821d04c20b641b241018202007405b94ae8363050c02f41018202528c62c4101a95a314402a80ff189601b405181b1062e1094080848b096212cc256876b18ba318c62f87fd0a7221b2080c317295a3144081810100462e5c2be85e718ca069412a832a8afb0c5c21280ff189652b46288103020200ac2be85f70bfe317a2fbc02b062e17dca438c5d084a03fc625806d014606c4a568c5100aa0404081857d0ed61ff41dc8055034a2e5c22085370f1e1b0c32185fa8f1f1c9c2cb45f7862e109407f8c4b00da028c0d894ad18a201540158101020615f43b587fd18c61e3c62f853908820ee42fb478f989617fe02a86450bf71ed4629457d8afa318c24d85f7a90e31722becb97290e31742be849518bd15f634086410e4e1b0a212c023034a032441780c7094e318218bc0ff189652b46288023034a319c18b80c9105e031c63084a3094a128462e8c6318be14e427c90d9235615f218bcc67062e03fc625806d014606c4a568c5100aa17dc3b587fd0ed220c401585fb18c617fc2f085d918ba31949ea8407237e317c2128c610a72471462d45ff8e32028c9e845fb8bee00ac7fa8c5d295a31442f0805501fe312c03680a303621da4122801d228609246298219294a313c8e38c548bef127424c94d8862f1b940818101172e16fc36142b98bee17fc36140af81c63182051c31718ce17ec62e80a3015e03ac01181a5172e0bf43c785d50bde19cc33a82b918ca040c2778c490b2e318c7ef88630f06317c3fa86452992314c20b8fc718c11e3e05182a70052093a18bc2bb062e31622fdc0a32382028c01582bb296e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c147f5835900ea1cac0e682cf09663eec2a78161200e3c441d793950c6e39fc84b802d25353c461838325247218dc94d45b79d360b3c0e6872b1df63c14784835909660da48a885ff0e7e3fac37285b70d860c0c1d780e90b713c2616781cd0e563bec78284b3071205842cb4f0783520782782c19f280245ca77dc5610aca475274dc72b039a0b3c2599009215601d480694012216158479f4e9582723f92749c1391fb519f637085850cfa1cb2745c73907520e9c1bc872e9cfb05a40b781c70aa539d624c8fb09c0300b41f54dc984fe09ec6e24da1936629ec08689549a13012c7fb4ccd8e7e44d2144c32521e909261448248998314bc40a88190fd61e741f980ad014a0782655c49b0b3a13e41f994510a5d319e25084508af3125c2ce857898cb04e47f28f051fb5318e24b90ac98c3030c86e4c5f833e011c0ce4c5d80e23c2262dc21d201e098262cc74b0d4e172a62bc0f902d5315607c81bb02d5314e02380988c332da45c744838c32120a628c66122f1313e2e285f6989b0d0c8a84c4b80860192624c6210cb219a48e4908c97f3198c137835305452e6625d8692972f195c9024b95951e27bc8468a9096fb495c84a836901fe43a41914b678dbe1bca5a7c12b05f2488a598c6a71cf92c5e3698a80931f0d6c0ce49358cca0a6c15287130c8a1212436d185068d20768d6881d0a4a14ac5a5486380f212ac863457b8af633346558279198120c63818711074d20768d6881d16dd20be2648214903b46b428f8b4e901b2d9c2b78b7c8fab0d441d447b5837650723c7c78f131e260428389888f53071c97f47a7838e3bfa3d1c2f921491e3e960931b12f91e3635c86c106391e069a6864a8eff1cfc1ac906e8e9f4d9c18e47458cca1352393c6550c1e16f434991270b9518063319431053a199c89445ff839a16522fdc66304de193a2fbc44b202d17d6382870308fe121c2f9c0dd012d17ae33291f48bd31afc35b831a8bcf0b3c86545c181f24f0a2bec359075515ee2bd8e0104fa37522bdc27f04f63722281c70526e5127e069901c89072cc48e543fb8d0212b4327431580e60d5418a432b81b60a2c861431581224af2186c44504ab1984820424588e64392117c329110508b62068ec4834b1f7c21f41559df6093a011c22f0baa0cac011830d18a9008e195802318ce05546328935034a091463084a7045909160aa8f86845f05546328315048a31740aa8c65045e31442ed830d04aa3152186c24518ba008c633815518ca24d41868c4d034a028c161831705de31840638c5f071620bc247841709660ee463183f5035a167c3f887ef0f3e202c0f384c1026242dc1fbc04500bd08be1228c5d0046319c0aa8c65126a0694166934d0656031c2538c61045e1a44a58432b82aa319418ac0e101c6537a122c15518ca008c63387d518aa091407193e88493010c7bc42458046319c3ea8c55096205546328935034a08b606382cd2045008e0aa8c65004617542eb8c5d296a038c7494023862a31841248c5d093a05546328e9718b6104c1d983f50fe609140118c5101c60554632914304aa094c6298c55189e0af4a5f4023804623541248c5d093a0554632831518c23a5c62d841307660fd43fa8057061a31348748c53056a53743b594e318aa439c1954023849205546328667126a008c302822d0086089401785c10dca1802116c66702aa09243028c65065608b4a59432b82aa319418a8c611d2e313c1248c5d093a316c20983b307ea1fb479680e318a6532c10d82bf05d609dc47c42498492128c630831582aa536a124c15518ca092462a825504ae3144627824d844a4f82124c15518ca24d41fb830d189a06940708f9b29a63e5c62982c118a201bc10e8c5900aa09340d5842b18c2092441787a31e4905560aa8c61062a31241fd8c670656317421685ed22ba0fbc016881d18be4cfc631874518a10cae1958c5527f20554630882f061a313418a8c49043f123c0d48137082a13fc10f801129010fee1958c5502aa530210fc137082a087a1cfc42d0be24264204432b861a3134a6a839f0656319a1cfc15518c20c3462681a50faa0c5c62e880d18bd0cae1868c4d29aa0cac8158c5b02aa31841868c4d085a31742bd880d18c6435462f432ba056316c070831518920e7c19584ff09f631743a78c6286570554630841b061a31342d08493105e0c5462481a9162e16c43a78c5d101a0ecc6838c5f09560fda0aac5fb02aa10d40718d0882ab4fe4a71860d02aa319c21a831518920c3462680e3073e1e9c631849f035231747578501008a120c62d85eb1e2a314218bc4ad21a10c5601181a5293a04ba10fc1a909fe341a10cc48f081e3d320aac0e318ca055462a84a7034a08648538c5084330b342f7913883930efc6d041559d363192094c4d50ac61362080c663054902be0d690d2814703a47a04023972e00ac0808c49065631740578c4b020a041c011848b093a126c24a848f18ce318c62f8c610a9e114432086c30e4e3a548de8c4d099204dc3d34023a9ae04a40118c6704320c5463183170bce040462480a301d606a410f4023862a318c09483170bce040462480a301d6007401181a5039231540aa8c4d0352534c07084ab00be317c09880711e250556094831518c6072462a85e7020231240aa8c51062e028c1958c5d0bc2) (ReplayFast.packedGroup 6 0x25433282a4a23f1cdc97a422b8cb616f41154f158b7a183c2e54ed183fa4cda72ec2f920e139463639228868b1b0c1a293fe9c970d441b792bb1e29348e324864f05924ffa67cc657223d1c468d285670e221222650c04100c50ebe1d78cf89927324c0bc81771a15324e0118175194131e603a9206875f324c0bd817518f10ae615c83af1ea91bbe963927515190ebe201839f0dde128c2578e510dde0eba5a5c7010e1616ba2bdce4f18450ae615c839f1d6a3a341cf85fd0572393c72543bf99a605ec6db43af840e2d62183c7010e1a0eba15cc3070292051c098832506520ae48a0824d077e0e7c7aa8e4f053615ec8a084031d1a12bc69185b11b7627c215cc5fd05721c4472e42b985722d2c2fe870f1cb92d2e1948307228205240a385fd16961c0c72e4e4f8c4247326dfcdbf0b4239925a5c6b30e2a2d2c0d186c1069247bc2d98b589a47393c69142b99da20c1415c4ed18e1217f472ecec520810efe02284271da10d961df842706c90f7622e8037081e0ecc10c944707b939462d88b589a0f13fc9c8812699bf337c72e845b1ca10046a4080111a0d3226035807119113c7e0368f1ea7c7152c25583cc9d3b3a7409140af8b3e02ba7aec49d07f10216246845909823d7404253dd80de01ac0388cbaa7a30ecc791478f903a1e3a89ac06d22693c8e02b849d1e454ebe9d7858e87bf13cc01d83dea7871cdc33f53bf8d864ef627784ed005d443e369910e905f199441753af8b2e1cdc3975391893a3a7243fc13d01ee21fa9c1c6fb260650b29b9c5b9038216ba2f3c73723a616cc2f385aea6df1be4a21447d88fa41229adc5fb095a41829aac04904854cfe10e82b104c54c9e33185c504da192a436c35304de3aaa1a7c86d069d47ae03b91ea910f01b4443531b89f6431a057c48d01a602bc7954dc7816a030c26c4ca99b8e32a413d8dd0a4eb2a742b88a82971749d45c54ff986de0d441a34dbb8b3a166c6dd4d239a4639646df8cf11cca168422e8ff8a60308ec4fc50cd808a0fb27ceca8b0a1629fa735cb630a3e2e3a594cecb218d25ce07484d886030c04594851312e532e6037806b19712c6e8b88f9d2765262673590cc8a530c044c48b1b0a522dba8d7c6bb0d7e180a507c485235e11fa32fca0f1686197c5134a0f8cba196c5075157895a455a971c65710ed4b6e30985bd1aad4196371858123a511862b4906508c14b062258254a57b1be437d8a32a54f1b1c32a90f8a543071c0b64ee79dce14fa948c4bb0d3149c63399040a4d7037c7dc5223895a1142909c1cf1ce54846039829aa3ef0b3c1c451f5a4e229fa8f4c6772081475e3ce877d218d475607194c68417036410551cb92ae26d40868a7c8d4b0d7c37b887710e61f1c3528338a393032c04251c783b64d6259bc525166d47069a683229937191c36142b3856e0acc6f34a15942a326a73ece7d0ab146de082816ea3632da45c350cb834e432a8d6c65925b53d462df8f508bcf039c2f345e38c1e178a5bec2fd16f9087e069821ea3571b5c9354447888e4fb28d1c3532821466e1ac92a089b7195426d50198382406250ac55d142945c624a9170a30f11548cd4f8b81d23e2a7e0c73f1f812d9e1948b66a027123c809431780f20c5a808c0e92021110e2ae84429f3301cc7cc51858b7e50628bcc0bb286545ce09f93dca10312848405169826a4efa8aac4f9277925ee0ba93ae911b0c944464027804e25ea892c5632249453639d92108cfb1cdc33e4c55830231528a5c06b27d505c60e18170a2870374a22513f89564dba89cc355257944d624d935aa2530bf49aa46978cb21a5a2e8c65b0ba1449e36e921292f7006c8db452d8a5a25ea88dc563223525be8fb896ea24b1cfc89f50f5a30e2dfa7adcec51eb6121286ec6490c9e12c48f450d981b2412286ac6c51525434e8aa918d2311434606c91a28f53153c3d44ef1809a3bc2865c0cb28cd431e0d79404a16f07c41d250b5828e4e42859c5630b721c0c23f50af80a606d43b4439d838a42aa1cbc397073a1c527b1c1371ec5104e209949aa15b1ae48eb50a79e7a0cf284cc2df2525425e33491049d171ce4745508f8c5644925cccea7094a02d42ca400583820012144c359051121d632b8b9883a7074c43a506f864e4c02811c669109a45b280ec6d706be3d9c8b48eeaa01f45dc097500d8e7e15941ac908f0efd401e2b18fd09fef053c9734fdfa1661ba2770c5651dc13f1e33488609f831594a204fb18d0e0e3a7d4c66503fd3e8e32c874a8bcf129c2f34fa18c563ad27cfc58110890a0632c82809937326c26a85ae9f2f0f9c1f5804b1d753e2e25384d89f0f05240334c4985b631227a8c673208219445a5c6631cfd2c2e36386c91619212632f88388bc716f48b688490bc525f6327864912d70b2434047278cd21c9a296c96b0a2a14b24b5c96b0a321494583496b92d2142c4b54517a5c625bc585897d0a2e2d2a79ec06f1e793d3602783ea9e8303941094f379bce0ccc6f54e8b9d161cc279ac9eb0a0e27b2792c6c51ea13c561b78e8b25453c4683e88390b424a42784c24117e93c1639c835128553bee01b83db27c6020a74dc1cb0b291c7e1af871e8b6f16dc38082cf039a1cac77d8f0500ea12cc74d85ff098e16e274dc5b70d621abc38086cb0e123a6c77d8f0906b2068c16781cd0e56)) (q (ReplayFast.packedGroup 6 0x2c62057c0af1de6064a057ca5503264bdc0c98311161628ac0578a3f141627a418093048667198493840af94b21cd452e845316160ccc0a7865509c20c043b688771fee1d4477287c70ad24154422923f0cce0d74882869506760aa451f88c5015e39ca199c6cb1d0a26920c9ca551c9e2c2c188833316262ab452c86550e720c04270876d0ea20dd488391df0ad2199c7fb8e81220a1a5421c84b705a20f3c2308611074e0e9441883ad209e121402581928c230c94930446186ea158c23083a510621dfc1048a0e88c30c9429643cf8bd62692199c33314a90cd6332809505450cce1998b4916490cce58986551c9e2c2c1888b13066613845858335159e19cc1e78ad0866b1384585833516b20f3e8dd86e30cc21cdc2b1911722a61cb41c283870ad2131474084391f2e11fa19ac3010eda1d4433382df0d290cce53083010c210c46188833527ce1b6c365941b0b7e45440e390a50d850c4618886b30d721af436083350e6a0ccc1e7941b0ce649c47a892f5079612bc89343cfa7ce0cd619a8637284646147478f50866b0c042418a5f16010cce35c83cd27c64052188c3330e1e0cd41e785bf24e23a3c18843cfa7ce0cd6199870b0e0a1c3c19a86e10b7e19cc938872f1d1e50a219ac30109062c0424183330cae2ccc316848307ce0c0458983d91b160f3c1ec8aad029e3e7c19a43cf9ca22c8a19ac9c70aca134459384bb1cad0cce1998e8f066a1cd49658451079e44bc188c6cb0db61b0c339924306223ba219acafd06663a3c19a863728450cd6199830115fe120c32b8301161e138432b843916160c0459083d910a23e7c593873710f23a0440284608667270c19a93e7066510ee33c88448667270c19a83011566120c1998b05140e2c0c32c8e5886670cd41f3830106662bfa19ac5bf0ce61942199c65716160c04241862d16422c3c38b830109c20f647068b151b16395421d8aad06660cd4726872b0ca2396c2dd85c3056a1d349ae8e530bbe19c49f84aad955a2ad2559c3010cc649c4326848315662c065828b0116061b4432a8f2495670c0457f86570c5a120c1f38b0b06022acc58783d91c1a2c546c5872b1c9a0ccc7254ab389060c045978e591659270e58e8f051eee1b2c39a86db1dd248fc871867b0c7a190c2b482750e2a1b0c1ad82f314a60c0457f8657161629744e18a5509c20f647cf83011fee2aca7cfc3011ca1270e18089c31382271c97184df21153dde7bb8afd960a2bec2858afc9eef2c7452f8f058dc219cc955927094bf195c18084831642297c587cb11161e39663688f248ce349dc3384e4ba6de2aca590cb1316192bfe5908b0916462bfc7284b3396222c3c36883011e492c7646f86cb0db64fd4331927114a6297452a8a5f87b20c047288a5e962b396472a85391b152c4e58c850b165d237e46f8a60941314e458a497584de4a142fd48ff8c8e0d32180c6f70602282437b8301163a2c4c47f8b3322ee25d247fc6f7060223fa595d3691eed2ac6557834324a52abe330844b0bee19342df8fea94132cac9318b12938b418c8f686bd141123fe58e850b1625145e259859486030c0447f89c50db61cd437883290a2d285639a86db0dda506c3184a098abe112c2fb93fd0aad271618088ff16b124069de93cb005d23fe2ae87370b021aec35c9063142923f63e086c28d77160488885e70d75237e52b850b14a91f4633993a08d77160485045298abe3ca2180c52911be0c041bf8ee886031be459286bb0d3e1ba443887dd0df20c0456588ff11fa1bec37e86f705be0e3c3e883948d771be497b8901164914a637c88df0a522c941bf86ba8a531be43398b230cce185c29446bb8df219cc591861b15621be433d86670d762c7c1808acb11be3c1405a81c1038e2abc1378e4b14120bb41c182dd17ba076c4e24aaf8df2237c1a5835527d227140ed8aae9e0b1aec98a4e4b85f2237a558c6f90ce6199c558923f0a522c9235dc6e30e6e237c72586bb0b0a4052725c3810cf61cba557cf6925f246b235dc6f90d762c9437c917712db2c54584850d12d91aee39b86f90d76240630e8b208d771be41808acb1202237c34f86e910e21f7429486670e5a1cbc0e6835d018e0e3c16882dd1412198c137886d20c2193404685c3127914a634f86f906022b2c37e82df1fbd0c0646f869f0dfa1be439c835106de518c55783010b02161c2c28f9f164a1b8c39786670ce619ec59180c70c2e3f7c10491e286031be41808f9f164a2c7c2888b1486032abc46f85890a520c9c180452986de518c7258f0525661aec86482711ff10c0619283010a513e7e46f8ab786de518c8374ab1a47e1be4592861716452abe46f873924a11cce95186b90aba1cca555c3752369256e2c087370b65237e37d88df15562ac4557851f12b52abe37d8ab7155e08bc55a48df8df62abc46f8ab4955f1bec55586fb155b142c55648df8df21bec557855d156e160446f86db0bce3e7a9f4c6fb0df228241a98aae8fa306ac7ef90b10576124c06987d0a7cf18c48c04e818df23a029c8c34302d94d4e372840a9da7198c436826f0bf6193435f8ed3014548060729200a66f4d4c09752f58b7e198c3288e7f24854b1e39f8207075149d622a853a83d3198c32541e38cc61c52050c1e90142078a914c2df245545f61aa917ca40f123c1f951cd86b6) (ReplayFast.packedGroup 6 0x1c8462849d389c2137c4e9422b87b208aa4f1cf9529a5276e4f189d10a0e276a95dc0b709b14ace32c92e89cd7131475d45f58e0617d49c38e6aa55f4c443a54555859e1552563cac717254aae371831d1efe1cc267eca17167601fc4e84c85990a33f401151ff8c9619342e1845095db47fc1a44555a4764df42aa4ab5a24601dc3e08ab5005d2b86576850b15c14a963508f70a54712cc4be52878cc2401a942c6590caa28025c3c6f70df22e1a93bc5bf215239fc301524581d24912939c445096949c632c8655144d498e28489d0a4bb10d424446398b8a18e292acb1d079d49169b482ec9cd745240174b279f0a2c9a72fd245090d18e63e0863900ee448a72bd3bd0aa92e3605b80b90d0118e63e086430c7202f473547538dee1d4a406c80d1719394e9438e5f1cae10547294e5f8836104472f5243878e0ff44be43d3a4860f4c5af52478cc2405c13a864887a70f4c1eb8b42a4870f541eb8b3aa46713243308214a463195c32a8b42a3631cec3784f718d8e491a561c6f90df62b0a5c1cf7117053b1e0db8d809cd7170c8918ec70d01399e255864c970b4e040cf4b77a59215524cace6b1329283632c86570caa2832406c80d170a15ac5bb4b8d901a2e325b4ce670c332da430c91b10ad62de2143c07f050d487607693b916fd484e01583eaa3ff4d9c18c51f7a6f21daa2edd1f70bb2176c71c51f79bde175c6fc51e39c8638b422e8cd2a36b0084203518587f6192a8adc0e5271109d61648274a25f448c74c83fb0b863b1a891c64b0c9a01e43e051118bfa4312871cdc1195e09f46f350a1816e0304106508b894a16ca837c0e300cd039e07384d6906720cc374420ba6e6082a82bd05715b52cf659e850b1671415e2858ae6a09f0dfc832504d85f2111c9a750278cb23c92811c6e918b321a4435883f18b1256e2ae895aa0374504152501980ee01cc151501596c2142c5ba4b4d96ca29cc2888a76959b2d34566500d85be3d9a4fec2db13f9400e8e6920106693fe68ba93610bd5279e11d89e696932d2454e4ff781a62b3a0f9c73703e53b461ab8ed09feb1b5459846fd8d3e1bf2007c0ab001d3f060698fc09dc31cfc7704feb838a4e4278ac6551e2925d61a98974888f157c2234fdf81ce4062580c737160132260368c889f8b1bec7fb4c598d8e316262ec05718b92136310884c9cc306cc9e64b318c42408a37ec6fd1661380600f8e008af306b42bc400f8152003a24fc1ad093d0ade15b8e609f83123c8014f9fa5764b427cbce2d1c6e103c72149d593aa147492a41ef83de06727bbc8710fba21bc3a882dd224646b27a9c5b90f1d3d461aa81a29e2f1c0c383829c85e30a441784f0589c615c47fb4f038e7e3d4a76ec73f040e446a5b2c51d20ad2c8e5b28b2296672ccc28e92729d9f059476785570d824db2767c1650ab12d5e92e9232901b20342b6921c931b2d5c4c645b59f7616d2739d3bd02c641325a6c5150a422d3272dd4871fea1cb25bed0e916f9396604684849cab4e54104835707553936081831c9c971b4c5394e0d809201340d141eb83d6068a4b8c9710b0a179a6c5cf03064534262b2873f1db92e2e99e903481fb03f49a44b7d849e0afc14e4b5b816e031426b4b518dce2d625a4ca3506be29223c0d0e90f0104ae095837d06312afe37d8abe96672d6c2888b5093ab27544e74b2fa7aa1202596c1c523ed2c0637183870b0e1cc24c2cb01130a2d32593cb1d141d26364c6851d12fd2c962ae87148f1b1e340aa4b2397162dea590d3ad0c992c7605a92d49633154c38586c28803100425a4b15870a031a589c37b06fa031a587c31b063e0dec80d4b0d8b2a071c2ac4b0b853a4d5415049918ade286a4c5c47f1a12121233ec67d16e214ac4c5467d8a222642316c67d0c5a25c2582d1070966477a581c2f906d248c492b4aab864a2aaa1f1c3e308fd25c639b81f3098e25c235dc55d0d751f561b487d496031464285897e8bcf1cdc2f34aff87723c8a57ed367064526961ba89a4910b1bdc442437386e6031a568c3532731045607c811488c3159c2304acf82664a92566d48516192ade2b185b8956b113c3244ab386b62ab604a8567033d29862b6887294bf1cfc100857c947f19549024a2b8402442c8068fc08cef19d433b80c6942b19d48ad84a92081282e150822926a9281e9178322938f197497741f38b0e07ca40fc81f0a81270e1ba91df064a028c1d249a58dc60c947454971a86a031a4b7c1d52131179e2f3872c92bb12ec88248c582b24e52399d3631dfe161c8e9438386aa0be41bf8383264a4c52338c6211ba918b61c293c28667112c199433586b60cd2296cfc50539064e9b392ae815f14b40c98ab7015d16062c086e324ae441c5be858702d514b65ac80af032614b41038325256516062c08732832729540c9862d032619c48bb895c8327064c338822f128e147c52d430183b6398a0c9c6710326195458591810c620c041ae86731dd10c061808eee8dc30d4c3704193a2ee064a446c1d507291dfe90985b48e9b1f0483046e184de4a52338ca570a162982057c0af14a918b68ff8acc879f409c2ab40af879e02bc3168581045e25ba316ca15079d18463328ece88c30254849917526623c5c0d043cf96b202bc1d3c55d0dc61aea08ec66502390c4606080b505d622320c9c9710a1a))) (q (q (ReplayFast.packedGroup 6 0x18bc6ea49c396023a2c103871313863c0a905c6c728f147369b686e5160527a611d89e8866b0cd48e683d1057a407c8ba51e9847627ba72fce5f09a11e3636f86cb0f1a0c628f2c23b1271289601482fb2555064e1908192933f1b1c32a874b10822a94a2c8f14927f289449f81d7133d46be582858f220d15569349267063242b42aa91aea3c31b1c11551a38dae15c43a946d98d8e195436c4f1f86b207e478f4abf8dee2afa8c7c2f920b9425e37b90968db31b64334918e9eb73b147ad8486a31f15bc3a94b698b1a2da28a3d06318a217dc9298b1d038e47aa76dc66120c6112c79845f388963b6c43d9247003e17ca7c2c44516413a7e330844b1db6130c4be86bd24a6418c0e38f8485db0bb474f94368527199414986a0a27309b443a510f80ee01cc150510981c61222135c26b282d43f67448480905f024c1f2882e885f10bc2435065a862193c33a83cc8887158c9c28443018d413e03b92109e9b15940fd85b887d70fac7a69312a047159c048920c9e4b02541ad856721263c940cf50038ace02449054fa78cee0c3275dc6611d76192480b808b23d53cc695186489e5711240174ec7812a0d6c330856720060cd48e69093033e09a4136901f01f20bbc68291470911145e76383551df21af428b4ec78cc2159c1aa8ec724b23be2763c161259121d62b0930b10e90ffe1ff92429a4f3cac7638d269e5706bc0d98d429e4b03e49a448c5918a21b2739c6771ce53c7e08993129df3112c8c74e738cc242a4324827125d1145e2b3844b18a247b476785169cb300b490d496792ce0daa728ce51227128fe11b8a3e9cab024c1f54e5184e63e7a725c5bf0cc2157c1b78ac50896111c8f482550bee09b401780bb0cee132c72c4b3da57a20e258ac7df1e552b1604983e510f525d633393a086df112c2fd89750d7a0dba561c6f715831b1c7984abd805605aa558c26f07251a8653686a1167929b63508b570d422b04313865714ca2a1436986e91e4a1be437d8a6d0e6e1b8c55e8ac315623ddc5104abd8d42413c55e4ac183da1a8482b4ab185f228fa536d20515451cb639b872c92e31cdc3718971016e1cb658086e316821cb48a985851629299636287d70fb2478441c46a18d42298c2858a64947f417477c80cc8d432ac451f865b0c4e07b435083d9148626a41bf8627158229b453b904f223e29d437c937295830b4416e80cd13d528fe3138a3e957316fc95c4ab18c4e196c35083d9145e1bec7258f2494db076c25d8fa6947f196c90293910d41275e32d83d90d431b1481186a10d3e43f24e2c6f70e9526ae32a865714d502ee00e80ba88c30d6c230498d8df24b9a0f7c56503dd02ce0598e5483d74adc0f540bb817639ca480c6fb1ca121d6972890086df2ac44e24289835e3c7a0f6ca3f23be21d41618b050c4e0dbc1ac86e712ba198c144938d03da414403b82a285131ce41ba82892212456c3c7495d947e21d48ef82c3121703841754875947e189c1b783750e72466c8ef857d03da0a245a0852b80364c121b7ca3f23be14ac1b7887506da195433386c50ce6443c3688a99147225745364875947e441c2b491df160a0dd41b78739160241948d191e50d8a4af479286a30da62c5c5188fc5135514ae51f91df0cce0dbc1ab89d706da14ac43a869f25a20b4488a898c90eb1ba4792886f0df61d445628875157114ae59f890b0cae269429549d7a20e15a458291df06ea1ce458090652346479456186c51e4a1a8c3698b1715823f144eb51e59216456a8d1ccff212a39548f5510f8caa1b1437488692662147453483d918b1160613791a323c90dbe2c0836f141a4b7c991436f947e16041ba906506de283495e92a50476443c4f65323a64627c296fc23b2549160651f858123be4b7c9b7495d8df625729b7ca0d0cce27cc51b82db26dd4b7e1a892df131b26944c64581947e1604506837520ca447c56193728b0328fc1b7c36f0b02447e339911e957b2af42858ac0a73317ec9ad8450947f28fc7ce539187b229fa3eac3250fa928fe3739091147e4e42462c26f12ea518456884ad11894e463139386a71318dc6115387972e29aa952c6fd254a3c9293dd13b26ae49ec4345379859e0eaa972c07500f2155a94ac35922cd2df61aa929495fb0be457e83488a5b14b45be4085819e0212845d08b0b7133e667c92e50cce4e6a9a3c5950bfe4d1a9b9cf250da61b44543536f8df64b4277ec0c51df94db684a925721d248bc18c41f783ee3dfc18c535d840e0c941d253558d8a51ca125c24b23091efe37282f906d2495c3df86c30bde1544324515b8e7e0dd48ef8b05160239545a04e8b86ea1b8c74543ada2b60eb2998d0f9145d4c96540814f13550f3e2258c510abe17ec4be84b301860f3a98ac71305494c460e380c6a3c31a7c8f05165889631444be8b8d094e283a296d0e9049614b255ac6771569281e5039164a5bb43a496e4b258e7e2c9287ac1b721e94c16059805e9a0702cc05e8d02a5f301dc03980b3017a517a97bcfd71e660a8297acb5b203d329e0228eb127c925de22e8455194d14ae295897693a70b7c4e952e9888a031a96ad3d5290e19325a0c67b0cf2031a1dec3bd1e450bc602482f0967f195c59f497996822cec28f897893a70b6c50149cb93a6272c27189cca5a31b1442d52c98896157c92985570d7a) (ReplayFast.packedGroup 6 0x534c1d54315848218bca048c57080237949338d1086230da477993210a8e0a06120862f28122d0c2c6861916d237f46f18aa5260217842f1420d86d20d4417c8aec8407425413882f922260db41b48325062208340b3828127920e948e68203089a031a140c2f922260db484a82710622278a106c32506d2131a0b3c36906a2425413982f901fa48c419285e91cd2444c4d283ad06da3cc44be85531f2a4f248e640fda12a09c417c911306da0da4372816701fa0c945a78b0313c64f2207ec3ad212a0be4889836d24ae0da41a8820d050203f438487012082485c120867703da0c5406f83aa862b0cac12ac0e9090903f61b686e50b7e0a041068167075a425413982f92226495c1b483510d86041c12081ed0cc23ca46668349074603f40b580b5141e371c12a83e51e4e121a12ac02f078a17d207ec2550cc2041c0ac80fd0cee00bc0459239234903f6989809101fa121a140cef32842059c10685bf0dca0eb484a825f05f20db492b83150e061c0439f86c3050203f408b8187090e1512140d25705f216fc37283150e021b0c39f8ef32842059c5c3909504be0db41b485b5239a47bc1d18241241249c437f87c50c3210046ce8281127d16d692b82f9041a1c0c82083ad22260d440ac867703fa512a18acef321220d441b4925706da485c10681670b7e1b9417c8ef3062a48bc62b8e6f06461b0c38491cb208217bc5df431586d20db40b39421075a425413883150a8f297c10082eb01d216d218ac35106d2495c1b69217041a16fc17c9113062a198412a8e732336022c0518d04862b50847798167212a097c1b68544841b059ca1083ad212a09c412f82f922260db492b836906a23bcc31f8645062a0bac2a38715242e0eac0638c5510c609047d381ed041a297c2a24547a4ae0be42df86e50e021b0c083914902ce13c22a2cb870cbe482449d840105b639e2200d40b13ed0c5684a94210c7e059c2df86e5075a09c413982f906da495c1b48351016a02e420087010d8645241e68e6f062a07f475e91a48803425432282f92226495c1b483511de61c542a28fbb0801151605c80b529a6466a200c0b9016a05ac62b802b08a244941068627041a19f437b8f4b24f62ec2106c241239610020b3d4210b7e1b9484a827105f2444c1b6925706d23bcc990816702ca0834225864523e211342a880c70d86090438086a10a8a472c08b840197522ec49808a26841b4254138836d06d208341928401098f1c0c418854505d51006779820d06a20da419292c70dca0be42df9113212a09cc2a393bd24ae059c0b2927d0d6641043df86770bfa080c1d280a3249a2d62106c6e524ae059c0b2854724fa0be48899095264247bc35983ad04e20db41b483511de6083439f878e841b1c5431e899f16324ed41068067098e100258cc2090f1d267e1d582eb121703a47a94547a4ae059437282f90b7e4c841d6909504e2444c1b6836906a23bcc2a986c30e121c0412090410cee151408b80df07560cac7d984850d42472c5d48bb71776008c5138459265d151610187d4875b495c17c890b0a8a151c2a483ad0dca16fc58c43ad8e160db4485932106a21c1429483690e1e425413982f91de648c44cf83250faa17a41d6499f8c5e502412081170d42472c6888bc1133e289a485c70506d20d4492b8eb1030a0eac84a827106da242a758c36d212a09c4485835106d2495c1b68705242e05ac00e91cd1d620eaa90bcf8f242d289ea058a26a5db19649765355a73e1c7a9a4c32506a22bf617c92dd15f94abe72c9398a03b0b7c16d8a0093b7037c75049d58ade40724cac9d513b519f633e8994a3db1b0c1148105278d459602b8071092a1d92870d0e10345279e4f38a4aa1c3067c07c93d89df30a8c1528ecf857a473a75dc43327152dd6383870305d23d847cd82a2964701cc03c848488db11b45918b749cb71bdc9aa4da98caa4aba1e7c55f0cc20f3c8b24da7a0e21afc2fd4d3d91221c7a424c3550ac219842258ef923da3b3c35986bd0b523aea14cc6c71091012602490e128260a642d445ed8bda4312125d0e904961e0269dc3412149126e3bc87eb0a02126ca3f919697074b64114446d96462e0a235c46b08d9325e0df81c1247d31ae64b8d3b1a7a31ac8348d38992f04dc64b43cb8796396a64bcdab192e369c8348da8a66309a415149fd85be27f27c8c0c51f214c8e03391d501be4f6a5c4c1a317120682909c01d24254c168a48450a5d3038c9db52e785823ba296fc409080e02e4a5352c98dbe46c23aec0330eb94aae38387050a0606840dd93d6a547129c4224681894e1a020fbc6e306ea07dc883529fa0d2008a934cdef093637d2430c62710c1499e8fa86691b41042608488fc843b015410e4f6da0d63db41504b9394561e3a5a1cb431725164e2558592843b08741588f3ca4030a8c90082a4a1e3150c7294c939926356c64990f11a0149669af934d1dd149266428411193948c6874935f068d39368a08480823b157c08e4b8983763d025a1cb4317112e46365925896e739343614b43a4922d0c5b99231172212ec2b7929e9e4b3c948ba52598e6a3a122a5c54b0b1d39f62af844b1cf943b632c861b0cd243b49765243895243723a7c65926ad0d2617c874f0691486e3648a78a4234d84242512fa6d244ba906c663089e3cc443a4e8ba812)) (q (ReplayFast.packedGroup 6 0xe449888090982202c3be8126926305cc0c38365195d20c60588df51be617f469a84fb0b3600e40a2898281631e2c00580b106331e1469a40b19be6168406987c5081a20c440483191ac203e40e391f1016205aa18cc039126237cc2d090cb195e034c41888090f8a047c206893b101613042498df91d7e0c6249dc0391fc524c66f9883110121f142d080d3081a30043ce879b0f421fbc3ab880f277613046f78493091a10b46fc8df11bee1a446f483171f1e09dc8148caf0bf25232418c1a91be600e40b98fe50f3a1e6c3be87571fd232bc0c38f0b1ac1203659490129013002c229845d18a632ba3e2c00b19411efe52b87b589fe1ed409e8d34890312047e58f268f6b13e427f8df51f0234d2359c5a10b36367c76b8df4830b002c25084d680bf431c6b0403980be37cc3598d9f030a16ac6fa81311d2237b43df8435085637dc6f791550fda1f8c44090bf1a2600e46e0478b9102367a0c2c6b31b3e06144408d12830b017c6f981311d2237b43598d9f001604d42798d35037a3acc3c587050ace15840c28d610f6a37c45ad8f188f6b3c34657813108b62cd459b853912f237d476186f08f1704c408586b31b3e04d469a8eb3001606f46ff8f0d26ce068202fcf0d00bd0de63448df880bf017c6f6813100160fda042c2770109017e098800b00be1034033405f995e017c00d804300823704689878b1bee171ca06845d006e1acc6cf83790f6a1f9427983e08f7f04c432f47b588ba033c3598d9f02621d644058fe9098205cc0bc85990f6a35823c5c1310016019c21690691bdd017e098805e86f3124c2488df906f237d2359c13100161acc69a81331e36344a02fc00b00bd1ae622e8efa8d6717f409c8d128cbf002c03345fd80161e121b2c45d263a3fa2190c0571bdd046e020811a855303c469a41e5891a37c2058cdf10a6e123458a91c48017038c6f9800b1bde03846f4868d0d2237e46fb842d0bd9002e06b8caf00d6037c6cf80e11bd2002c0718df301920d946f682a908a611646f883c127f60da429b8d6102ee069c058897b02a6344c07580f11a6a04f47bf40b1891e015c2d0878b0ec202c43cc82d703c90aa60718df3091e037c6cf80d7195e002c35980b51f82202c40487ef0ff21d5c8c88d130552001c1f984ff1a6a04f419042a981ae32bc06f8d9f2322344c06480b501060aa40b981770a6e315c6b0436581be367c06b8caf01c637cc064845d006e3f0440588090fde1f943ab93bb2752020c69a8d1302e6266a154c0c9016a464404191710cbd07263488de88017038c6f98df50b3637d40058def01ae32bc35c806b00ae038c6f984910d6603240e4849f100e1304229845908ba03846f88ded1bd201143488df708660fa20e4c1c901c637cc24886b301c237a415682a91bd6379c1b2880b10121fbc3fc86451be20ee422c93b318c610f42808d610a6e34d41a1817086cb1acc0718df30192130422c86451be107266fc836501c61a346f940db8d1a37e2005cdf50016036c6f880e11bd20abc15485fd1bf1036e0718df30922036c40487f90eae07241b2c0e11bd107260718df3055a0aa46f58de701ae32bc0e483651bd907268e28fe90a6e14e40b98feb1ac1036e35980e31be60324260845908aa32bc6f680db1bd20abc0e4400b8016035c657400b80161ae606f8d9e83931a446fc81c91bed002e03580e31be637d424881cf0d721f7c24f800b0f7e37c422c843e8f7f038c76293d5085a16c46fb8eb50c4e24c235cc6b301c637cc06488070982117422c8ded1be2109c76246b381c637cc05c840d083610546f68f591bdd197e689865f1be119f63468de88cbf05cc0bb8d6101f2467a30cc27b0bfb19146f345f58d8e42222f5cbbf0e29172e36587351d0515163eb93708203025443d85cb0896199462893270c9a1af435f86b10d6e09a49298545214604022f1c6b118a1172e0af84ef24a516de36f933a866b17342e58237066916d60e08f40853f198c1ad82a5053e023c89c457fa77a4ae22bdc24105d237522a3d0ab23d64eba2a2c5670bd63efc2a944cb820a49fa263c1611cb9121e33284cb20063fe21e2d0050ced0eb606f8f868747390c85e8e3d010a334a1b6c6370af50da62a7893c86a3254c3078954869314342838950862b1b1c90d431194920b744f8430f9d7e16da140c5370b1908360bb8cd2841349c43a94167968a45b45a340fd9e62154a002c0050c4e0d4407e83ad06da0da4779862f048207b4330816717fa376c7948ccd064a1ce457e86270d721adc3668edb0dd216344348de3107e203485d846c82cf00141b6824103da198477980fd0c5e0d4484a827305f248c41d68369041233340b38319064a4b0ca2b416786a20eb4002836d048207b477980fd0c5e082479487390cc2425413982f92226495c1b480ff041a1ae435b830f1db64d9c8e681671e3e3caa106d257038603fc07e8351212a09cc17c923124f90826002862706a2425413982f901fa48c4138911306da495c1b48701180a485c12889e31829001607e836d1de60014a04862f040709042008bfc800b0eb47798203000a33343c7400586d203f41a8909504e60be49188203041a4d2437186b924ae0eb4138911306da3bcc381863d0c7e198490b831104120a042a98005256a1652104d217062a154c2bf80c70412) (ReplayFast.packedGroup 6 0x13cc20d80491a6a03b408d8d9f0b6206a42578c6502f605d46578d61038e40ec2dc873700bd046e08d81fb024e012469a8ded1be6106c0238d1309e63b145838df109f611546fa8afb0b4e1202093c11b040e073c6f68df3008e344c2798bff180610b46fb86f50c4e2b7c3479098823737b46f9841b008e344c279803912d210b46fb86f501ef189c4c040499f5e37b46f9841b008e344c279803b0b6212bc0e580490aca16e43838737033a017e2cb85370a9e457c6f840498b62367c6f68df30836011c68984f3009227042168df70dea189c4e840498396011c689800b02f605d46578d61007e026481d93ab0901011e02380491bde300407b8df300be10b46fb85f906f1017e0248def0016017c78d81450b6212bc7fe40f7808e00ac0248e8d1bdd011e023811a814b07246fb4049808e0294657804901ee34d2024c1270016011c0528caf251e199402f8563009237b4208803909fe295c2648df308fe203478d8d61028a03e48f885b0814b049c0248ded0822017c0528df309921efa093c047024e266c69a4127824e37c424a800b008e314c65780491bda116c208803909fe400458d87f10a6e3b2478d90c71ac203e462b812b02dd049e005804718a632bc0528df307e2017c2cc80390bfa34d427f812724d216ac6cf813b285e358209dd1d72195049e02380491bda104402f8599007213fc80087f11d92206c86385331ac21a8407c91d0814b01246f68411008e017c2cc800b091e202406784c110161e143f793bb1a690126023805f0072002c027804908fa158c2ae8caf106237bc09380a51be2164423891571be637d42d892691bf2033c27c8c55027635846938d35226a03c43358e9c824f20c46f7841500c10296005849507721e1478d8d35028a13fc6cf949907e5012602480619d2e37ca024c8311bde105424784b700be166401c800b0f0a3c6c0a28d351e06367c27f821f0352034c15381230f3245fc16b8126808f017c0528caf00c200e40c48ded008e37cc0c78d9f030e35840d3859902e6034c0f0879d0f42203c3f78799083616c40c880491bde1ed4809404980923a3c26084551be1064601c80471be60294657818f1b3e061c6b081a700be16640b980d303c21e6c3c3800b0a6e500c18c4049892612346fc80491be1018601c81891bda011c6f980a5195e063c6cf81871ac2069c02f859902e6034c0f087a1101e1e6422985b12166106c26084931bf2012675f86451bd605446f34047814a32bc0c38d61032e011c0b9805f00160124251842b00c204f469a84d501e21664600846f08f637c42d48df50a7213ec24b8e60809306246f680a5195e061c6b0819700be15946008def0822012423784c908f637c42d48df50aae13e45044049831237b41d98057014a32bc0c78d9f030e35840d3806d032e011c0b9805f0016300404d8049052a0a4486785a91b82379c6fa803d043645543f687470f0a0aa2024c5990072002c6008de901a207843ce87ef22aa37d402484a509aa10d4a0641899d2e37cc08f8def091e0294657818f1b3e017c2cc803902e6034c00584150311047e00594a88163114c23981e5098102963c5811f1be6017c0528ded0162002c0b985990072073c2d881811bde10542478189863206160d48f0709fe048c3cc4181884e3fba08fc0a5022b37b400584310a8502c606780cb1be6367c0fd8e90814b0294065878a814b02942fe8d34814b00dc0b9805f0b3200e405284ff09f637bc6fa80b10302367c783879b0eae020c229845b228a37c2058c4af006e05cc02f8599007230046b081af01e202c422980830eaa1d6c3b0879f02a63c1c29b8d9f1f92064494340b19ac2017c01b8173007202c4a3a80828163047c515856508ba116c6f98df10b560f1c74793d512b646fc2aa40a580be28ac01b817301621fc43ad80a51fd2020c6f78df308a6128c005842b09a902c60b9805f0b3200e4764879f218e3c1c6b081811b3d02961d98411006e166401c93bb22aa0fcc9d98df31bea02b424e8df10b5637e46cf902f04ee404430c8de880bf00e40058c010f8a103405889311bda045430a8173030a114c2378caf006e10d421587851bee37bc69a83b309fe017c04187590eaa1fbc3be849b2136431c6fa8df91ac206248de872108d5017e3e280b1007218540c2811508de32bc4988ded085637bc00587851a6a13fc05280cb22c6367c3f881811d92017a0c2c0b1030a04524bccb4d25ad18560058f1b028a367c3e280b1085637bc3c28d3509fe10d46fb862728723e8475b86150c362db40ed89d88c2b2ba430a8ae6927f1e6416981e6822b002c3c2811481ef03dca46493b854e031a08ac0411a6a02c43e2811509fe10ac6f741159a6a37c44988ded01621f142068039085637bc9d987ed0fe21d5c76490c71ac204540b98181030e367c65780370196462a08ac0390f8a1034058842b1bde4ecc3f88ec9218e358408a81451eea367a498c0b108621f12058cdf3016216843c54831884e1f12058c881016237b46f987c5081a00e40058d9f01a6109c21987851bde37dc69a84ff091e087c0d482a702461e648bf86910716049e8e78de882471fac3bc83f3002a048a058cdf30f8a103400580b11bea20c46cf8319035a034c248859b007213ec0938d6101e24c6c7b1878302e6203c40484c0824f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367c0ca80808107011c68980171ac203bc01c8fdb0ee6069c6328df3015a072c0c840818cc60d6c0b993e30956358403c8047001630044c781e310c607042d682691bce05446f590090e4a2ddc8ff4033802232bc02583c107d9005e0088caf00f2002c0408df50956153c0e380c7002e05cc8f8816d005200740828099012e417423b826706a60b045854017806637cc0088caf010237d4255854f22b237b420d80471a2613cc01d81c7001601e40638039010634d40768fdb0ede1ddc3d987eb0fd24eec6f78e8f08a60f6c00b809f2542060c6cf85a11fed027e153832f04e209946f34083802232bc0408df52756060c6cf818b0a9e05c407f84ab22b237b40e3800b00f2031c0198df3007e020c2298477013e09c472890092245027e20d80471a2613cc01d83b1078e0f6c6f7809b8fca202c7e04083802232bc01f80811bea153c0b880ff038e01e400593810e9a2d047c94081806637cc0088caf0872011c68980390b36020c04f81831b3e06b404d80d303c21e743cc877d103245a469a81c301fe05e46f68473045a049c25483210101049e03c800b024e031a0bcc0d30b3600e40d681e10f3a20643b9879900f210e40238d130016106c7498009001a020449d849e813f020c0088caf006637cc01f859b0ad2011c689899d08e611d46f684f3139e16c483985af0e7606244dd89d11a6a0b7c313812b1bd237dc7da8dee8107004465780331be600fc2cd849100f2011c689800b02e6267422984731bda00ec279841b0106130440587ef0efa1f948aa916907b637bc69a83b1095240d49a9934f161d020e0198df3002232bc0b98439133a11cc6f6841b008e344c01d84531e4e166c248814d0072027c04e80d301aa367c6f4818905163cbc69a8de71b8213ec10d90f509d2207a019c011195e11bc0198173133900ce04185511802002c0088caf006611bc0bc8d21133905e60058011195e11bc78c899d010630040058011195e00cc6fa846f00f2060c9858d9f035a026c093c2a7007e4e04017827704d2085c9938de704c62bac0e4409b8b3a011c689803907620f041e38ded1bde13cc20884f91981020e600800b002232bc0198df508de12840238d1300724e948ac8e8f08a2060c6f68def0762367c2798411195500ce23780790a9e071c1b493a5005600842e1818b1dfe026c33190610b522d0479f4011808e344c005807b006600446cf80cb02f6020c00a8df5024e35842a781c70b223c646f684f302f234d456785990f5105e62a793ab055205c41aa903f16b5049e0088d9f010637d40238d1302f600540c881cb015a1dcc09340ad8f3a0792008c011078e3a34008811f1bda12a403d80471a2637cc00a845d02e605e46b081891a6a3b140568df5228a153c9198eb8815b033c24884fb059d00466f780ad1bda046c6f98415002102b66f780ad010a34d40238d13082204ac00880f79d5237d2056cdef008e344c01c840d002212dc08d84351bda37dc27980ad1a6a03dc6fa84f922aa1fc440d86270a6103de09f8fdf1d6e03da056cdef0766011c68984f3039e00cc01c8bff180613fc09581b522c602b490e41b589e600cc3f687f10fc6206c1ed852f08be3bb2095d1691d964552008cdef008e344c01c8df3002a033c0b981791ac2062469a8011084a37d42cd812a802313fc24780471a2600e40058c010b3204ac6fa854f10c616b48f885a725420a9c0158011127a06d4794833f1bd504ae27f80ed091e06dc24d8e9d0256201c40a84c10a66185c5cb418983764eac7608eb301fe50548394085827e197a041c0471a2600e406581ad02f6167400a81e102361e746f687ef22aa0622040c82b0fd612442cd8df1007212a42568def1bf213e43448f5d0bbe19a490385330cd61ba42bb83bb110e3b8a00ac379002a01440238d13010603b469a80ef1ac2070c6f9803300163f546fb80631e8610346cf85a10d121a446fc8de9062e0b0c6f8808505d5005603d800b1b82005413b90e304fe430c6f440159be6033c0238d13006602043ac87ef07e237dc1bc8045010603bc6b0807501da34d400a80390016018c7a1840d084e367c6f785a1205e123c1fa81ab035a176c6f590091be90fc61bc800b1d41020e1bc800b2952020c229837907e20f0486640839be637bc247837907e208b406780471a2600cc01c800b01061d643af87ef0ee6203c08784c11f82166c2838d9f1bea0fe44318a57086637dc34885db058637a2116c415045a37ba1f8c3791be6033c0238d13006600e40058df108b2020c3ac8773021e0fc4206854287e30de40238d13006637cc6f88459019e020c3af880f091a002c2608507208e52a46f743799be637b420d8df31bda00e40238d1306333fa43ac8773019e13cc7ed80150d710b3e03580471a2600e400580ed036e3c4c5bf82a70ef631e43ab91911b3d0aa6917886502e1049e0238d1302ea03bc01c8fdb024d07960058f190942011c68987891f9a07946f48f9b05823cda0f2c0471a2603bc0d3878902a614dc01c80d103c21664250859d0b1e37d20e4c03905860b3c6f4813b1bd506460e78047029634d468980ef00723a446f68fdb0ede1de499a8189a97637ba09dc0d11f5504ae07685012306465a093cded02370f0423490cc80bf45549758fda8093002ca5480471a2637b401d8df30016) (ReplayFast.packedGroup 6 0x295c20f8df706aa073c81c903e812f00446f88e971bda00240238d1309e60ed401c840d085632ac6f740499d2e37b400480471a2613cc2ce8039012e205404d840d009214ba04dc097102a011c68980111be2002474b8ded0106358424b84f30b3a0ed401c800b00be02642bc852f105a10443fc8def087a128c7d24099838615a40088c0109f237bc2518fe708120f2484f924f17161e8a04bc0111be23a5c6f68009092e0ed400587eb0fbe20ac8aa843d0af237bc22980492181020e07781750a723a4c8c6897a810313e40044049885613e46f740099bea00446f88009092a37bc2468df3093237e402480471a2610ac7f78ded09e63fcc2f68eb51bee189c588405f808e344c27981cf002237c401c8d35029603b48b08097195d01262068fef1bda107c02f40099bea002404080491be5020608a80811bf200242068411083e37bc02fc5ed1bed00260408df900be37ac6fa81cf002237c40238d130016300404c800901060ab41598de923d609240e381cb1b8235840a580ef02ea026c31a8e911bee37b42e383b51d260f7c3f487768137011c6898df5010237e4005805f1bd602640048083056647ac0e38d6102ea03bc0e58d35035600e46f985a118ca06146f681811bdd00266fa80111be2011c68980530012015c69a8def013e37cc0c08ded09e6115404d409f80ae37bc0238d13276210ac6f684f311f502666fa81cf008e344c01c80d3019603446f98caf1bd201cc0519039038e072c6fb902102963a5c6e08ded0b8e13cc4bf40839bea02046fc84b300be37ac0d580111be201c40238d130072002c3b287630fee1f943ab8799013e32bc039803f010605cc0ba80991ac2114c0e380c7058637a41c681e70b3216840318df31d1210c46f793a91bd9020e0d580111be201c43b187570fee1e6404f8caf0eca1f9401c87a502763f942cc8de91be63e2c81c84311bee020c6f6409f8356011c689803902f60054821813b03be09dc6f4838b202102060408ded013e32bc74b8014813f02046f68df50016300404f840d009237cc2528f21228611e4052409f810237b402f8deb057637d40058c01030237bc02b809f1be61294790914308f210c4052c35b0e8a16a4269409f835600446f880710072002c06985a1281e1e94407808582e602c48244081802237c40238d13007213cc04080530012015c69a8def012e32bc042809b08aa37cc21588fa813700446f883b5008e344c01d803907b61f843f387df0eea10f4087853702e605d49178d60812f116c6ac4081802237c4038805f1bd606ac15d80471a2602040428caf0196116c5f68762810b10348a0408180be37ac0238d1309e6020406980cb01a237cc6578de9207237dc04187e10fd6104c6f7842b1fa651ec6e04083802237c41da80471a2613cc01d83df07b6171c22982f11b8102060088df100e206ac15d83b5008e344c279803b00721d943b190530ee61f94796879907b6114c22d8caf007e26749c0817304ee04ec7ed8de90026433c47c8de680bf011c68980811bda13cc6fa80111be200e4005805f1bf23afc8048caf00ea116c6ac80ef1ac1017e0238d13010237b401d8df5039a002c02f84a52156379c0e780111be20ad4041900b00ea01cc6b0819915f232bc449845b09d5020e0088df11bce37b40058de9010610d478e8dc1213a1eec3fe8fa51ce9020e6f4868b1bed020674b805f802a32bc6f98df5002237c40238d1300be37bc0418ded08aa026c04040839be6002c6fa8015195e01cc8048df90d1237dc2198032810311549d44033802a00ca02fc00b00e640246fc81cd095e031c160867c8093103420d84151bda3fbc6f74033a28232ba00ac0471a2605ec00a4017961a1632008c011195e00fc02f80171bda11cc21383e8802f01240b9805f078e12a400b8d61006637d40d980471a2603bc0088caf00723f6c3b787790ec245a40a98d350a6e11442378df318ca020a024c05f002232bc01f80331bea005c6b080471a2600e4005809908de11cc6f98ded0836166c27980810a5e14d427d86e7009234d44ca8eb302ea367a040c0471a2603bc01c8817102a1dc43bc8fdb22d205d4042405f802232bc01f80331bea011c689800b1bde13e402f809908a611bc2398df31bda404ca2393a880bf00cc6fa8def09f249a40238d13002e35840778011195e00e40b9805f1bda11cc08d8df3045a166c52b8e61086614dc6fb91570bb618144c3934b16d900ce0198011195e11cc6f6846f1be6114c0238d13010237bc9d487e10fca1fac40593bb1f82021669a80839f9e367a040c033002232bc0408093012a011c68984731bda13cc01d846f1be6106c22980171ac203bc01c83c7010637040428fdb13821ddc21687e91bee171c1f040859be6011c68981751b3e0704042842d1f6a457406d8de8810b011c68981751b3e37046f684f3001637dc81685c70c4e2d7a041c033002232bc040809508de37cc0058f2f10fa0292040c241008e0044657803308e637b40058d13002e3584077845308de37cc01f809702e6020c6cf80391fb600ec20d84f30eee1fa41ed83b7275237bc1f0876f0ec215a421c8bff1b8217242e38df71d0210b40a98085035e34d2019c011195e4e040088caf007e00cc6f680471a26005c6b080ef002232bc01c800b013205cc7ed876f0106)) (q (ReplayFast.packedGroup 6 0x5e63698a8282a7143453b412186fe0be49549031252d047e32a8b3e819f1be437f87cf0d4a0ce483b857304463cf2058c7070e0a0bb2052d16100ce4e2c884409b8cd2185c94e4099819e0d9204bc45314d9020e04b8953023e255c041809906a1025e04d8953023e255c4ac80972656255436a8669109a312438e89391de602944a2409b928e254c08f895712b2252c04d894907b212e439389550cae35540588943013e3bcc4a2409f85be245a04dc1211296025c04d8959129a1b5c995914d12aa15a44a98b3112b1020e08f8957013e025c041811f12ae25142b1817905be054a0bcc6f70df225644a786db0d75054e08f89570caa1b1c0a8c6ff20fa1f7425b8395039e4f6a09dc6550d8e049e37c88388243047c4ab4083810602644aa40838d8e020c49c81210db61aec4a7823b0df236a2090c1211291020e4a48083024304844ab4083824e251c4a486e10106250a093c9450c26252432d92db107e215c25c82df0d31027e19391df013e1cd41ba81f7144a4d3204fc09f261e251a04fc40d013d04962b18fa8824344dc1ec894a816304844a389530c4200144a282df0cb60494948869512a2199c99580b0824b1bdc90588568243254c3108005128a0b7c32d83d509724c1c11b810517f2033433185bf26d23f0a08fc94d0a16252a08dc1cf1cc504666c1820d1b6d045617c8a0682234c04551410f88022fda082d1e512a503de2008dda81db1c3436140db8cee4e82065d16121c102c69d08038815b0dfc17c834e814b0d741af918f1285027e4a5809b929a14244a34099929a02644a3850912950266995809792960d244a640838dbe3bcc9e2932b0c1a195c18a809701060b7c9c189171545025e18a8a431496293437d822a81071bec16f9383122e29fc8f08aa680c329dc4a8850d1505011e32a80610106011a042c35722022692023c0610caa011c0428919159a2d5c2b18970810b19540308047159a2d5c2858563124625c2023c0810caa021456d8b61008e0d748c793ce810b19542858a8481072b3476e8b568103196432a89f280333e5400c40618caa261202fc6d110661792023c627008d012e7f887f28093023c150404790c23d2c43887dd1f6100e60258049008e00e432a92a48097279c16f804b00be0122025c081007201240258060810300e4024851513d1018628c91e480bf08ec4f6404b808e00e402482e90482012c285944e8097372c6ea842d0286373c27f8d2e809300e4023824105d2407402f862f0c6e17540258061010601240a48d9a8093482401c804700be18dc02582e9203a18bc2ea80610482279c1ca87d910d63d2c374869f0102515c024929328de19643168a288107407412082e91b96279c1ca87d910d61ba43698a848103147453c406184820cb4206843323aa10b4030404ba03a0ba4025832d12a604e409b8d1510fe34da025c05f0c6e103431785d5203a09041748433086a10b402580619b96384470b8e13007a0f7410c83b3198a1fb47f093808097017c31b8433203a0ba40a38143009633d469c84f314f1012e174805f0c6e10b480e8147086a10cc31785d50482018409087830fea0204041804b13cd020e6e68dd10432373a025c05f0c5e407401c8047009502066078c1304323042030cd171a32346ca4c821880bf4074023803904820ba46ea8e1b182e279c196805f00c2050c69f804ba412012c2ea86d30102196450d40818dfe3a1c83e92d10f62124c06982b704b5018602382e9203a386c19681491b59017e54f8c170da2012e81389f28093158c2b286a0808f189c01cd09105d209044e9840117ea49c490486ff0f620972019c3850e61006639c82eb06ee2b6200ac375075500466dd8dbe801701040a38118801302dc1618c3c8003000408f80091be600040088df1008e344c01c8ded00760ed420d845509e60f6c8af87e70a6e206c005842d1bee189c29a85990d65002e0238d131bda00446f880091be61154279841b1c9a2bea004ce97000210ac25180091b3e002c69a81bd027e3ffa005cded000210ac0238d1309e600ec07680091b3e00e4088876f0ef245a407b40018012367c7d78def1a6a13fc00080111be237bc1dc8495001652243bd400b9a6a011c68980390249000669a80111be237bc22980011bda116c65780471a2603b40088df1092a00246cf8039007e267486881731ac206bc20884ff1fb6048c3b740019a6a018422980471a2603b40088df11bde0ee402b80091b3e01c401c800b08b211546578ded0096436487290d102e635840d7801501aa37a414582911bce370427f80010436006200ac1af008e344c0768def0012367c0088df1002a1dec3be878722ca054c15385391bea070482884b31bf20abc15a8de90516379a00ac1af008e344c6f7803909fe2dfa004c009009200ca004c009009237cc2cf80d3002237c424b80471a26103400a8ded00760ed422a84c110161f949d34015802a109c6f74015881a012400a8caf001237cc2cf80d3035a00446f8803900160ee402f8ded09f2481c3f887ef0f3e202c0428fe480bf00446f883b9001201246f9859f01a6125c22a84c1101602043f79206809300446f88e971bda00240238d130106358404b805f0132295c2088def1d123a5c6f680111be2011c68980090106358404b805f0132012429b922f02e2) (ReplayFast.packedGroup 6 0x1fe2648737156e01fc7eb8ebb246501fe7eb80df07ee2cbc999407d85864b9a03dcf610145005e64b93d6802715bc36b87170dee166400b84530cae12ec03d86690cda19bc05d81e510e643e443b88791dda141c289850f06c6204c3e38795100a076482d811d002605341988177051205bc23184dd09ca10e403e8440802715bc00b86570976166436b845300f619b433786f7017621cc776851306c621dc3e38879100a076482d87170cd2143c3ca811d01e643e4409850703ca05cc197801308c6119c0bf843927a20ed4a4b850502ea110426e903500fb1ff42ad89130ed5004e2b780170cae12ec2cc86d708a601ec336866f0dee02ec4398eed0a260d8c43b87c710f220140ec905b0e2e19a42878795023a03cc87c881306be1d2c0b9832f00fa01fc825801301ea05a40b784f702ea40d47448d8e82eb3a246a5416f8a0a0ef435641698dee15bc287866f0cd21b5c35582f50a0a4f4462e885081eb139c17b80f481e705cc197816900fe05dc6c990351a9e004e85786090f72004c0798263067905a6229899d19d904762298173065e437c58e811d0b2a12ac257816902ee119c1e893d1133a337a0b4c16902de40d46c88aff1b1905be6a68aff1a9105a627f86091b1a03ac0b4411d88a6071c0e5811d1a52014ca4b860902fe004c079807f214d04760b9817502ee0a2467b8c5318e102ee00b84530cae12ec03d866f0cda166438b80bb0b1a437c29b811d03ae07640e8816f0b2a071c0e58bd905122f3a0b7c4ab095e30dc617807100ae0ee48fb411d8e2e166405d858d0a6e005c22990df0cae12ec03d866d0cd22f9c7d684ab095e30dc61783b908821fec3f7850f07e902ee00b84530cae12ec03d866f0cda19a42cc856f1876134420680bb17d6168c0738835094612844108c311872489c1dc90db27e102ee2cc84d1081a07640e880bb094612846188c39077201c4791407b8ade1b5c38b859923561d4c44788370b4601ec6228c3b094e02ee07184d680f705cc86f8b1d188212cc2ca81c717b205d40bb8bb918a62e8a00bc01704ce05cc0b7820900f606cc05d82111de62bda05dc6610e2e16642af844b1d3e0f3c1f286bd037a418c05d8b27023a141c56e41b380f6005c37b871f0a0e22245608b5c80f706cc0b782090c561b741338661200a16fc0b9832f0dee079c2258e4b258217dc73f85f30cce097c303842323561bb48c988890e7a01ec3de8ac1250a280480e828483cf05bc104862b0dba099c0f385bf0ade1c5c37b85990b1a0a9c0a792271e9220a477286670f9e46ec854912704be0b1419e869d10ee1bb434286870d061cf470f901f1cc90a9e31586dd0a263ad4376873d06522592104c16f0ade1b5c10482a70d8e19540f2887306be143c7798aca854f143c52e42118d8e19540f2850716a908260b786cb04ce19840b9832f0e2e16642af844b04120f3c35e86bf0d6e418c58e8ea713150826225855f0d9619842df81e70dba451c360898b09b2371c92a416f8b322d6413380170a222a942df81730ade1b5c38b85990412163410888890a263bac0b786c70caa0794549416f86ba05cc1978b8113262b1c0a786e5064a3604610816f236e2dca108c5110dee208456092271701082633090052582392c33392090411005e13385110baa19a497086d91112208491385130a0e2d7c1978b5302e61c5c2cc855f08960f3c4bf86bd0d6e418c929801720fe2c7410884b31dee4f3c6dc8ada84cf0a9c77982a904ce0a9c157871f15ae18ac5b3851312bd0abe37b888911222b043ee91c715a90aa62878a52854f14442838b3a84cf1b642838b3884cb1b7499441e386b6078a12ec6c509764bec34f90b08493112c00b9062845f138c2b884db22da222441f882124ea3c52116c7032402140a024c35b009108ae3319330844718748d040b38e7e02ca10cc3a70e6508364248516817700a405d41f7838a34ea0f3c6750619079637c8f0483c30c1496e41df8cb2419a0e4c5c307fd06f62df8638816702d405941b78a1a295a0d9c1db26a905e60c88ef302f1060632b87511006210c6ab83d50b7633e20bcc19514d2195c0d98a3503022a6c36290f910d205e20c0c1b7036628d452480611532060454b92a70fad06de0d98b49146a1bec0ca8a690cae292453b86c91ddd06ce0ca8061153216fc534865703121f441a990610bf609bc9ad8a9d0cce06cc72d8a9b0d961b7417c928124be0f320dacb13231d06560ca8621152d065652481b5152e19545a68a9b05be06540308a990fa206220daca9d036606d43338a4905be3d1c3ed87510d2a195454b41b580c22a642df8a4903124e840f48c51146a097c54681b50f921f5c7a341b58dee29240c4833b066e05340a7869d135e0d6c5568a97039e3a92030c061153a29248b581b383120d748c78b48832b28d437d8a770d9249e4936942c80c301840c8cb4d153501861178060831306440c48a99153a27c46248a9683230644524831113e219640c48a9925a62a6c30d9319211a2a5a0c8d2d31de62a6a0c4d2d3153606440c4819514b506260c88a970c3e0c440c441a78b1a1bbc6e941958c560c4454b82e928ae09043384191a5a62a6c19392d31536423c90f418993e22a5ca2b825d0f5620fc3118a7682f3189c0bc86e8830b198476c80dd10f5060633993931dd1))) (q (q (ReplayFast.packedGroup 6 0x36c1a0914a819f02ac01680030d9601ac03780cf01fa09bc8a58cbf03ee040436f93048203000c035806f09424d0c65e8c950b3e05e207ec003005a02ac06dcbf915a2190495740cf80da01ac03791bd210902ae001806b00e201bc1378cba814f40f41278cb0805b131c0168003014e056c0af866506b601a4038806b00de112c43d81011a0a32ec164938f014609b424382a51cb20faa053c44b191100b61ad86cb005a1cd415b402d8ac2000c1ad806d00d601bc46180a7005a067c63e937b19060cdc644806d00d612ec22680e71915029e036806f067100b60168b1d017202dc2b0866302be000c03480ab267a113c05380cf04da00bc02080030ac21b2c95581e2819f0d6c15182a11eae2e22053d33d089e198c2b0835b0d9607ac089887504ce09b49938e99014e0a8a055c35b0006056c3318f6d0ac201a4038806b00de154465d8cd719ce09b49de80a90156064c08981ea815701c403584fb18dd02a6477892506be238a016c35b0006056c3318f6d00d201c4035806f005a007c05486bd0d8215342a88cbb19ce4374324826919ba0f143408ce501564d9c1098c6f193e14047c440ab8f0216da054c0690006158401680210cc6056c1ad80a9022602ac06781e90c9209a422681ea819f198c1ad806b00de16fc46a80cf05460a8496a8cb91986439c2f08cac819f16fc46a86cb0ac2078c1ad807100d609a432381eb0aa633ac2578cdd0bae33a43758cce8157198c038806b00de0f140558cbb0c8603f2055c663089a191474c82a0805b198c0af815b06b606f4016802f04ce09b49939369078a4612016c66302be06f40ad802d156a4832054c15f02b61584001835b0426068c7ab8663054a08ac17740a78dba3bc2001c35b0d96000c39a82b7012a234c46488cf00da01c437c90550d8e209c94588c68007025413b809d014e02a4055806d00e201bc06d811f000608bc4798907125228d432b9077019e1f3434d905e845f01b4038806b00de0cf43ff8463067e23aa08fc933023e2432001c0031cb9036e00180950ac2036c117809500da01bc26388c3051e0d246b78d87051a0a2c163937d053d0d26036806f0976243447090770f9e224438f8902851f025414784bb066f24341af88e0851f0d6c365806d00e201bc6c88d6f051e0a2c32291671af2365c3458d7f0dd63652117d08118c24daa06dc003011e025436589070cae131c2b0893301b61bdc479806900da01bc51a90770f9e224499c88d5089e16fc2bf806d00de09b45ea86fe81b723cc034806d00e22f5c2ac855709de13b42b4825f0d4a28d2001c3370e061cd406d800302b6057c044808f037a1924327826d23d621d2001c0db066e1cd40c18187012a09dc0b9806d00e201ac037822f02e2000c19e87ff08c623ac486833f91c224147739076867b01b403787c7064223c4496907711c90c863e38ee500da01c4037853f0a8241b44744003813a000c05380a9015601b403888f3120e24cc4948a350cae033c3648be5179a2b3c5da422f81b60cdc39a8703011e05740e4c1bd0bf5047e036807100d624b44928463104a3dca06dc1c9066e1cd48de808f0d96036c2a888750dbe08a206dc11f066e1cd40e48089011e0254038806b23ce036c117890d126e0b3e23186c7059d08be036822f11ea239c495892106be4c5a117ce8f051a420438186cb045e235436e85bf20ca47b4031862b086d08be11b86d500da01bc190822f0ade23ac7b288e081b70224047806902b2057406d874d28b6463a117c07100d616f42e883d9121e08bc48a411f866e1cd40e4828d237a1c0c044808f012a09dc365809d014e02a4055806900da23cc4838933023e24bc363833d1252033c51a815901b62354117891c867b23cc036806f261605842a88875224628d411486670d9a2bd20e4c3370e6a1c0c034820d03910ce6499811f125e28d437b86c7210d0836044808f012a131c0ac815d04de033406d8263037a44ba0e4c069066e1cd48de87030306061c044808f012a0d6c8a0820d0e6a4204381802b0392113c1e08eff02e20ce414584370dd6052c0b743399ec23c5a106c3391e2e083443a8f9108a108360448095041a4c9c0ad844d078a3a6219cc183031a023c1ad86cb04da191c01784cf09950cde0c686cb03c50cc61418714860b4f7c18243219242238c481890f07b2240218bccb319e61784670430585e20c12188c8d500da01ac0378c7d191239fc3228c7b192217842ec8c870852323a186c719117e0b7447b430591860a0c456934506aa230446486fb0d9201ac03781df0cb239da17bc7cb0336077a17ac1df263e3da2178cef311ad05fe036806b02fe0436086808285db198c1378966859f201487b42c58bde4d3215bc28322cd0ad63738038856703147c242af97762eac3468bc28553090468842a786e20dca05ec07700f202f405f946c81d303a426886651cbd0a26505829c850b3e7c55e834a84cf3dec1524263805a083633185c504da083212fc02f05fe509a108c70f04864062106c64b2446193a090c1210e5d082689d823b26ad079e5d7871483cb08340b08b8483b331cc27f8ce083af10b48d441d1838250720d9c1171fae22048704177a7164b7c72941758dee43b20b7cfd71f1a0a920b4d1db1ead047637191d281eb3e3c85b40f3864a270a05dc61d1549) (ReplayFast.packedGroup 6 0x15bc47140db805a000c0538003005a02a4055856d00da01bc19d87cb10060364478844b20b623aa06cc06d00de0cec3e5819b00d6077a055c06d00d601bc47b88bf015623a2054c02d000602a446d856f014d033e67d8e0681570bdc19d4011805a013c00186451cfe191c00880ab014e033c06c80f901b623549ea8dfa81f34a0c46a83ef1bf503660c5863f0d96063438a81830dd636d42d08e40819f000c3228011015601ac6798ced0d1a0ba466540ab8022191c31f8645009e1284840806b19e6000c73f80f9248a332c3458cf10156134406c84d8815701ac06d8429062e2352008c6470006191473f804f005a033c0088101015603e6001802d014e056c6e391e701b62354334892d01f224da06dc6dd241d02ae25086470c8a39fc36591c301561b74301862b25764ffa055c647247a19140898c5102e202ac9ea80da8227470c32386cb16b61b7c1a241018022033c001804f05d2000c01680a7247a166c0358cc9061a3362008c0cf0c8e18fc0018645009e00b4365818b031a060c8408715014e2cac2ce81010b3636ac08986eb0d160042089c183030e052c9c08c5102e104060c181870b36342c6d58101026a4d9c6964101912e0b7444d40cf819e013a06cc0b718a248da067c06b000600b40538645019e2e9c5d280d9096e04042b788b50d2e23ba080c8f70d2e22fa06cc64500d6166c67740cf800600b40538645030642042ce8dbc809f013c322804f000601b4035863f0c8e033c6468d992102364c595868d1af5033e0278003019e036415e925a81fb11bc83d40d981b24204036806b1922323c3458c7e81b301b403580d9210231dc2ce80e881b3000c2509081245a18ac18840cf809e191c31f800300da01ac0678c8b01d22cac6bc859d1ab603640c782451a0236242798f3505ba23b2074c02d0006029a067c04f0c8e000c01680a70b3e12ec07480cf11ee23ac2b68c5111e103a645988bf18a215b445b40cf80d601bc17a404f805a000c036806b00de452c6b890811ade166c02740a780da01ac037804f91e624cc51a88b905ee41da016c02d2596013c053923f108a47e4322838700d2031c06b914a814f013c016800300da01bc053914b019e359c19480e91aa6036490a886281d301bc0368d6900da01bc1748d65071a0b6c45840cf805a000c02780a70e5601bc0368d73019e0a0c32540cf80da01bc2df85c511aa4f546b585e126be357a053d2cb0db61b2c3228ee9039a152c9fa404f805a1b6c00186cb009e19144228ee9189a4fd2027c02d014e1ea436d86cb00d601bc91f8845038a470c65a83030c821b0a016c73500061b2c016804f019e000c036807100de35b416380e905062c82074c07100da01bc6b68003019e1d0c1138d5d046a39fc6b1802d0c7a2cac07440cf800600b4036807100de3ba40678d6d1cfe09d431e86431ac6089c5958d5d01d309446bb40cf800600b4053c7350d96013e0c5818d066100b636d86cb00e201ac0378cbb191200b491f8ee922a218f43218d22805b1cd436d806b00e201bc65d8c890d961d0c9fa8233189a339ca0d8ccf07960c2466e82e918de14044fe8cc680071b2c038806b00de000c016804f014e033c65d8c8901d248fc422936303ee041c39440e981d2000c0678c8900d601c40378cbb009e03f466b9351073903f603880cf00d6000c07e8ceb005a013c05380ab19cd03f6001806b00e2033c0278c89165a335c016817118de029c67384fb015103e619085f481d300b40278003019e029c21d806b00e20314644817118de339c91d8cd701d212c40898cdc81d301c40358ce7015633aa067c04f005a1b2c06780c501864b2c256838901fa03a485291c30c8e49fa067c0a7009e00b400186cb019e452c07e80f90db62e4491f81f7260903e61ad914b020201ac0378b2d196e047c8968f6101f1047e037806b229605c46348cbf1d1e32e4089c501015103e677f802b01f23d7c849845082030b0c75540fd8006452c053804f06b6211407e8f6f1d5503f6035800300de330c0538845197e013c01680ab196d033e36f80a7009e00b432288450d96033c83580e9214a470c64d40e9814e2114027802d000601b40358c8d192202ac64140cf814e013c322884500060d6c036806b019e159c9bd80e9191a3244641871911b503a61ad91bb264e000c03481bb02ae4694017804d1d8d033e0538845009e00b400186cb00d63a3c22893050056033c0b8936301b602a40ec80a900d602ac671850118e9036e0358cdb19aa31b4280891d124a15b448d40cf814e2114027802d000601b40358c8d192202ac6418303190102ae38c80a9126615ac49640a7805a000c036806b00de029c0e381cd191231f43228ee90b19029e016804f00064bfc76186cb19123bfc852915100521b0c2c7806b00e2031425984af0b7e029c46a404f805a000c05585cb01b6033c2c9804e819f01b4035806f02b24212027c00300da01ac03790850156000c0b9809d001a01ac037804f068644b465f80cf196a3d041848c951ec631a2027c26b0156013c138912d05862b42027c15d000602ac1ad86cb1d06198407491751ff2408c027822c81d301a40ae848701b6159c23480e910d9036e33080691da63412055c26f0156000c067c06b00de0ca465a40ab805a000c36580ab019e1b6c965930504de)) (q (ReplayFast.packedGroup 6 0xefc6698d1f20861d6c3cf8e430b423a540d68e471fde3b14716841b0745015e8d48031806a037c6db80e11c36038c72180c92282334c71b8057091e01c40328c4b22624e2c0188ddb1a3e38b48f18f9704fe0efc041809905aa074a038c03501c6390c24780df1b6e038470d80c9228204c402c85a1082a01c409e8d4509fe087c0d48123127d01c66db85a11c36334c68f806f077e410c3ad879f05be0282037ce1b19a6010613b827f1c163de46ed403580ce018c2a180411c5a347c0378e47006a38dc1d9813109e610440958cab1a8a04fc6db403580de391c0318041006200742a18fb900ce450401a8e2d1a3e13cc0988cd300e204fc6a291690ef61fe43b891891b0606ec0b58ec50a6e38f422d83b5092e10f2038ce2d1a3e13cc6698db7077e06b42ce8ffb205e114c8f1809704ee128c9e08cfc806b018c0108035080501be031802100de3fb471b406f8a86018c0208d1f1c5a13cc2088a54806b018c0208d1f0a8638b403381312282334c0b980351b060664077813f03f635142798fdb035e434c3b785370ef24c6c723885d16b100d60b980c500c6010468f85431c5a3ee46ed80310036019c8a08cd300de38dc0388e4300d612847238e3d08b602443ac9191010e00d46db82771c3607e417340918fde4552038c5431c5a018c0208d1f00ce04c48a08cd3081e0c62037c48b1c5a334c25484a31c7a390c8f183b51fd206943aa406d84ce4f82035c4a5262101a60b6816b003a0a12027c6c90dfd00468509044801f015412d40038006003c434910d0da6232a007c0690022231c027836f001e234a008c06d0f7a0044035912b115901b63de801100d601bc036406980d2234a036c1df117901a64008069119100460018011221a000c36888d50d9e1b4c4619421124901a6038806b0cb641e2027c82100da01c40274011918621a44698005001f4a9c46040038022000c00788ac809f0244467400f801e000c46b806b00de0b740ef87c303361e543ed9059072a0754006c04f0311000e034800d00060bc4036807100d6233c461889f02f2232427081db103d01a60368071013a1e44772809100d10276008800300da01ac04e80a702fa05fc0ea889c814f229c44a850d115102768bb88d6812341542a084e3121d01a600688ce809f45dc041400f8006227a006c00f001a0e9c0bc400d801a236a007c8c90a0e232a006c01100da01bc007800d20b21e443e390770f26200c3cb86f700e201ac231802d12120dbc473402d8d8e4652006c00f0dee000c038806b001a0dbc45282cf11550036001800f1142003445487cf1a79004617888c2801f0bc446186630dee235c007835306de0044483892f0cb61b1c038806b0eda200c23283d914ed00462ae9234801f2304036806f20ee1f243eb900c801b000c178806d00de228483b88a28007235c17883050022003c36586df05f20034034800322920242001c00d001e029c1a181591186000c038806b005a333c66b8329009e4f5c64f404f80e201ac04e402d801a003c0538343050600b413888c300060d543658071031a060c38a80b1009e388c6d8838d1c29029e0368071014e32240278d7c814f01a4365800f05f21b7c8a48011001a0246323937480d30a0c016800f001a09c417c86df0022000c1aa86cb00d201b4038806b003a00ac0ae8e5106fa024435e80a7065235f4640864501fa36146bf8b2b0d1a35d2053c15d00d24afc3828567014e4c1406380d71911029e0ae801d01724d0c8a78198812300740348355005639440ae82f90dbe1b2c03680712502042432383091af900b6001800f001a004401680910652230c038806b1fae32241a18c5519ae327c04ec38d05d2331a048c06d00e201ac6be8ccf02b21702016c00f001a0be436f80110d964524323928101f613c2006c00f05f20044001835502e60274006806b00de0d345be924b068e00b418480910b8231549ee8c69192a44fc7b18cbe8123000c120800f06aa0be41a38003002200b41848329249601ac037804f18d2328c9eb806b004601bc64a81330209013e1948fd6805b0be41aa834d16fa1b7c365807100d601bc7028cb5229244fc0c18e09009e0244633802c809f01bc0388e0500d632d407e802d819e05e2008c00f00061b2c36f917d00220df4194856106aa4f5c0f2401185f20d54034806d00e201ac2b0939d02c20df41bd8d7d19020d34226905104e6191c62f93be801f230c007802d000601b403788c100220ca446d907706be1f243eb838f26b20b6445c81dd112d0046036807100de35f4702923d1c460d7c46d400f805a00442b48003118602ac053806d00de003c51a90770f921512007c0a70006003c73f802d002212ac05487d726e20b6495692cf06ba013c44c40a980d601bc3de81de814f00b446d404f9d3651da007c02d11b6230c0168011237a000c074800f115e01b40378d670652020c0ee82d91aa616d46b2400f8ad201b40378f6506be1b5436b8d69039a0e241658d671abe0c240078d24802300b400180a7005a236c03780110152013c0358cbf0306368c06c88dd03ba22641948e0881b302a4037806d01b21b5c7b288c281b323bc0168003015202ac1af80d8815701b403788b1115e22fc7b286d7116902a60168003015202ac06d88b90ade22d206dc003005a02a405580db146a) (ReplayFast.packedGroup 6 0x1b2c15f82e3065a03da004c10f0012046e365870b0e02039448541198c4e2ff2089c6072811043e358870926d2043c7b08f9129a5043e08787090d5e1b2c07a9409142a1c34380832501f20b949ca82a703e20ea2087c62701eb0c9461140098d621abc3658f8f1f2a0bac07a800928110426385870d0e021c240998fd90bd503e63658241021d03de35786b51f0503d6365820281db1b2ca0440b588022ea2059c26926d23aaa057c8df015e45dc04181b714a902be0bc91fb14a902b67318ac10fad02769818e86811f354497992b281130224047918f05f22c4c838935b02ba1f0204bc73706fe494458086e3024101c63a18e7f2331016603b8079202d014600886e700a21b8401c405181f621a40288a2f0df62b0453c405180a22d9200ac65500290146028805906b601c42b290f3223101c63708b01074e01c4396405980220ad2028c059008e03ec43483a70d8a014441c86f9151d0146028862701f621a439b83a70d8a025c333915306fe2cf204bc01110d221bc3a886c50e2e20e462c86f900a60f5c34a8a1314850166350805100b20e9c07d8869141a025a02ccb010e6e0e9c371837f0e5e0be4371823f1e0202b40b584f10c8603b494b4051874e014413193e10d41014688b872d099a1cdc55b87370022445c39684cd011a1b8c07d88710fba198c10a8b01016e39ac1e0809d06ba1cbc39886450c82447c05c90c9040a0a8402c870d00a24cdc9a78d8a813b1b9c04e81cf040a0e444b0409d899a2ada04bc6c51679022e2b281e2810b195c9d1407f8bc238ca032c24101ed005636280148033476c0f6401180220d6404e87390dc62c141ba910723be0194885820114be00145808097272a00644ae406580222aac96240198ace0d647c780191dbe022c7b587a680230044032807f0cc20dd404e91af015e0c9404280f4815f004403292c500ff508476e807e80cb03ec434809d0e2e004420680530df21b144d58838802b3d3c07d4011a3be004400a926b0d41005600894210dce120c032835727e6199400a83a11846401c5ac401580ca0d5c332910f0022269497e4011815e019433c80110d42005487d9394802b01941ab87390029004633c80650cc602bc008873906ae02cc9ca801481670d5c012801b04222c8a057c01128424fcc05780b5218a43c2008c73900ca0d5c008809785864de2008c4a700ca02cc032835712e6445400840658dce042407c806524c20dd45828325012d004688383750e72269400883aa80cb189c9f981130042001c1928064822702bc9f99421160a189c2028007064a4e2c72940f98212027407c410986ea0424877935d0a55042658091df0212038486b4109a8422c048ef837527e602bc9ae895d02ee19ec26240b386ea2c0405980c7222a0a4c8814101a72a0b942c391a6813b0e9c3738101013a1994042878e813b0dd40808357013a441c2c58589074e1ce435090fb272a26940e883aa82032574883858b23be0e9c4888b41030a0f4402380fb0c4e31645ab409d8ac20d64883858b0b12040404e87390cc6440c90c8b4106ee1cba04ed107013a2572080d107013a0404331895c8203441c39c81fd013a04042be872b0ac20e9c94a86b10c921ea4768895c82030b944ae409d8ac20d642c58589074e1ce404e844b0cc23ca433d80ab22f2031c8cd808b04a9026e9728e5680bf19a430785bd0caa017c04d82511e8903f607d88690c4e1b1441c92050df22a5207dd10d0da62a1407d910d0da21b4c3738655150e03f488686d301f61b4454394210ce6233435186e70d8a28c401c8b4d0e5a2c041d39133162e01c49928569131903f6a1087d1007103ee313910d0da63d2c54540cf8fa6033a07ccf8f235d000e001940e81e7000c8ce40e980061d1a06dc0030ed503660018764819f000c3b440b180061d22055c4b30e5617fa054c2db05be2812053c6550d8e25ba050c5850a8d02762f1852881333bcc3174097a45a0e92043c717010d02460e281c7247d021e53a808701061434540408780a6146c8bb817880e302dc05c913c80b324d43504053952a014c52c8a9321aa189c02c8a4705be01c45338657010e05e458b8737221a42c443488710f7a1f7404886a1135a08dc87c82871e8e28cc4f7835d06a61602048c4b70e6e2a047a680830a1a29d2043c657148e0b7c313825c80e32a4c9668a9300b2291c58b910d10e21f7408d8059032a1cdc5498071135a13247a68b17221a291c3138f2513de1b8c7bb4071948e0b7c0388195162e1cdc88688710fba0e540e7911a80e3189c0ed8e6314ca195454740618a322a0202cc8d1152629d402c808301e614740c8405994ea1494549405380b2014c7798a4680a72a3c310865505be0e2c53a86c9230218ac54880530dc24af451991e114ce2e444d6946900c2158c0a8406fa3d215ea02ccb0912da45dc52b8507163d015e16d82df13fd014e5ca9319148d010632c81db24c900d601a827d04fe301a01acbf104f62fca018cbe3175d001e8a08cd3006a02d405c80c901c6038406f8e431c3600c402b813100b201bc09e8041000636dc6a281a900a61684669807102e6046462b8ec50a6e38f42468459000e1e6c3b182d722fd001e3fc8757087a001c8e44071835240bc01b8f591c5901be01a805700b200c406f8db701c2038c8a08d1f00de)))) (q (q (q (ReplayFast.packedGroup 6 0x50c09f8c2301ee5024787807a806b00c400c80090d9610cc213843124de0086a048020806300c474b86cb28aa393c0518031216a02bc385870d0e021b2c3848c2d0bd610440808c3507a645047ad4031815e1b2c018943f28aa393c616841b187d00c600c80af0d9651549378483186a105461f4023901e036a010cc47182a1a3461f401981561c2438680310482010c121822725ee051c00482671e7600840118035085a2ecc21a8fb70e021c2c2d980190d962fa45e88b6e806b046c01080ab0e121c3401882410086090c11392f7028e00241338f3b0e161c042f58bd31796310a010c0ab0e121c3401882410086090c00482671e76035c87d824d0d5e1ad401040318062008c00c86cb00ce00d42168427289230b201ac0310216006405586cb006a472c3c786cb1fae4dfc196403580622f8c00c943d0216008c05580090e161c3438086cb0e1205240a1805d178a100461982a5053a16e426485b3059200d44ce406780d618340188023003202ac35886af014a10c4076860706162f8c0858bc500ce30a427f8bc8814b01ac3068023015610dc3858701194e03da035c03100460064215842700d600240338bf30d222fea035c009181a1a4461540678d9613cc2e38b5e8063008c00c80ab006210d4033814900f603da033c0090e161c3436587091fae06cc15280b480631c2c386803103661c24004870d00ce0a9400c86cb0169019e7eb803181560024385870d0e021c240a38ba91756095c2f5402380121c343849453203645040558067028e00c405780190e161c3436581a300d6008c0528bdb173605ec9318be2814b00643658400804700245d48bab04fe008a035c0af0d96285c2848a1c80cf00c400c80ab00121c2c38686cb0e12312c8b080cb054a472c07a80b480630eb40554019815601ac06f814900ce02ac03580df02923edc00c805100121c2c38686cb0e1205bc7eb83f7065a04444ae925d0231006601880ab00d6052433386271e9621bc3a880a5015601ac0a48018814b2d2c25b8223130900c63338569014a00243868709015601ac7db80df038247ac14e814901ca1d9c01840e580a225042928a18814b189c5de406b81ca029433385690c4e2ef4028806b14fd040628a8be2814b02ac385870d0e021b2c3848101015e02940a386250c6e17aa052c70b0e1a1c2462580cb014a1a82080c6270156040407a80e50ad20144333870b0e1a1c0438485eb177a10d42dc8b328203039425980ab0e161abc35a870d061e04040a1814700ba067495b8323038e0b3406341018e161c3408740e581ca2d3207ac147022d039638587010b6502ae05580f681771b2c3c78433183210b460d8435183a0024604870b0e1a1c04384810917be0c1c2d08a7709e6079c09e8bc7043e13fc1698ae4815702ac60e80bb015e039420e8417183250fc60d40e581761b2c9c440bb8156307438587010176308c2168433183616e460c8109010641a47eb8ba08177002460480ab0d223072055c6b10d5e1b2c05184350856308c08980a3086a308c0048c09049a095c5fb40a38d960db204cc41b015d01ee38587010b7101ae2858be2808b183c05d4035894a01ac0f784d68063002401a8b9f173609e45ce4021a0120c8a004c09900121b2c31b800901ca00848888031186a0384033914101ea01ec022402180121ac435780a301564a6c0108ea28147039401880090d5e1b2c8628633186a450402280a3094e3e2c7b08f8f02023a62072c009015e1b2c07286330906038448f8063185a008420384111869039605580090d621abc301926f01c2018c0338021057102ae0049454813300243658e4e808b02bc3858709187e103c61683e724263804022921080ef10440574009801200c600d8077004a01cc87f90ee8013047c09080e5064a2f7c018870d0e020ea41898bc703520024098840d013217542f785f1184a341c60d40318062048404c80088063048408f80e500121c2c35886af0d6a1c3438081230752038421684350c163c0c055831f183630843c284f90061048e090832501c904868e786b10e124da208fc0e5023e3d7c16082bf0d5e1ad40a0831a823f03941d08009021304fc2168145178e306c27f803081ef1b2c4bc40e58012042408f80e5074203da072c0e51e71047e08480090d9640ac21684351fae020c08f83a11725047e365832d291e5134a48410f9fae4382084c0090e161c0436591d51ea503de08b870b0e1a1c04365870903ce472c0708f331fae0fdc8ea84890d410066365878e8013002408f80190012043c365832d0732189c07d886f0f5e0424097801d1da900660048051021e0b44385870d0e021c247b080f7023e0e6431380fb184e21bc3d787510032045c2f5913b23ea04240e58c430e3248aa084c2d10d5e1ad4084401981f621bc3d786271ec20e64168870b0d5e1ad43868019204a070c084c323048e096a00cc62717de3d8400c91db02ae04b45598bfd17a60424082411f8c4e308a07bc0c301821abc35a811e80131abc35a80090182030c7b080f7023f0e841cd8fbd063903de087800901ee046e365909081ef1b2c041870b0e1a1c043848bef184604245e981c3025a409408b91cb0bd50026365810f0236002407b82ef023e0e848488c22823f043c08d800901ee031c36580830e161c04845881c81ef) (ReplayFast.packedGroup 6 0x2c0048133015d002e441918101423bcc4f393db062a1cec55b87130aca16c42b4800b074e00ac49e80b72702183401886f9141a00240978105029a023c18a8a111319002639d8ab727b61c4c2b285b100160e9c015893d016e02849c08069022e0024a3e810480d31cec55b93db0e2615942d8800b074e00ac49e80b70b0a02849c0888316021b6c0a3805d020a151c0958068816f02848dc801d005202849c088831de6047c36d873b026602bc13282e90282496443f81b10206002405b80c9019e04fc6e68ca51a1e370c6e28dc90eb904fe4cc813f1951002e77980a10b6215a49ed85650e762adc9c088831602047c1d38031282a403c0058105139646e409980af04ca05140a08999087214ec4118841136642344d84105a7b6159408f80a1192632141d78c9d22ee082494f810482830ba48dc8145027e37446f081411a6505161748dcd1bba34c40a0c4ff13f904fe8dc8977134d04ce0998ddf08223782099c41508363772097c14722610286050811f874e1b6c021811f0485028605080e1014201f477982ee81431b6c827812f053604b409985e7074e161c0504133825e04b439d92e8825f04bc2b18565133904be39d808b22ee413c39d8ef3025e0374396412f841616e2096c70f262904ae0e683a702da0e0481b41258d1a489204bc3a700610026004809681170024045412380120a22090c00903c5047e0048b82823700240aa411980122ae208ac0091649044e00488fc821f00248a4410980123ca2080c0091a1103e6004861081ef002469140f580123a0a076c0091f510396004839681b700247e840d78012497a067c00927fd032e0048e848177002489440b5801207fa055c0091d990296004909e81470024114409b80121b0a043c6c7138d01ee0bc89b51476489c544406f8cc633fc8c7826f036a4024733406b8abe00c2029c009159101062c18163013500c60208ef3006201ac057804100a62bbc8bb89650a46290a029c031015e01ac28d8a42806301ec03780411de601ac9958af3081a014c0188c4927be27fa03dc06f081a014c035804100f63bcc1948ae315de3e842b78ff515e501ee0378083081a014c38b86ef081a014c035804100f62b8c193908f1fea2a1a03dca750a0e054a037c06b00823bcc578406b951e01040438a950caa01ac98688551ce201bc0bc91ab150101be00482df0082021c54a865500d64c3442f87dd1ece28cc018873b1d06299c9ef865500d64c3442b8041010e2a5437b829913dd01ae0208087152a00c43348a9100d618ac037856522ee4c8a037c041010e2a543348a9100d618ac05786670c420b7c32a838b02f212f434c885f0fba3d9c51993a105d209048f481a680d701040438a950cd22a44333862105be0e2c018806f27be4e840bc8a3313aa2a02030c08917f1017e16f8e1680832a3c020803900c22a4c0288a951526017c11b865500620d6c07d886f0ea2189c02086c5148e2a44300809f04de28ca030ca9301f621bc3a887af10d220fc3138041006200e43318061148e2a4437285bf05be48a432a869904b2199c2e984b7048e192430583d122ea3a3a030ca931cf603ea020c04100122a4c018895d0cc234245a64041801200c45648a93259a064201ac4b9015d00c601a8a93006245dc02040318062020a02bc3d7015d00d654780510caa03f2018c0610062291c03589ad03aa00d4057804115264cac0188057072a1f5c41f8b94806b01ac057804115264cac029803100f627744de89df0caa1b1c36a8669006a26e41af8884806b2a4c03d804100d602bc029932b13be2774307873b0dee00d44e491e1139901ee018804100d602bc9958053148e2a440ea86d50cd22624996835d14660d4c36f92c903c20452035c52314e901060bc8041135a28cc54080130a1e014a020c9ad00d6010454a86f700620be40bc89ef148e09bc3318a8f072600b2020ca950dee00c40bc8a4700821b2453a406b82f201ac03d80a303b62a4c38b8053097a0dfc018923f0ad2168c41d87dd072a1b8402b40a3810e278203dc031148d01ae03586e100d60cbc38b8053006201ec2938a1e80f71c5c029807b0a4e2bba03dc05301f621c43ee886f0ea2189c73691ad1ed24ab49588493097e0aec0d58367124e033a035c0fb10d621a43628a950dee01ac5608fa3144101ae07d8869152a1bdc035887105f203f4329803115822bc45588b7a80d72b044ee4067800a1b942b1873f0c4e198480292770cce2ef42b491250cee07d42d9403580120492018ca8f1de62a4c07d886900222b0c54a402184764d9200cc6171f8d002638480311fae1c2c01a870d03660084244801900121c043658f530f1e037c157816f0072257410091ca80631c2c38080ab0292051c01085b901ed0086010803100321c2c38687010d961c2421a842b24de502461a8bd3292617aa010c0310e161c04010843500ce050c09f85b90175019e35880190062008421686af0d96002438484350c5e182c12680350e161c347eb8489054a00e44ae830b01f10086018801900121c2c38687010d961c2403381b30042038c2158f8d02de49bc01c9409184617ac5fe83090412297ca4140218032002436580210e161c3403381b31fae006400487090d621abc3019367049a0684157830b17ee0a941044067803200c435886af0d96)) (q (ReplayFast.packedGroup 6 0x518c462404583b60212009c6e1001f02f402386f724121db408380030cc6046c00780af0c3e0604051855f02520dbc2258447220a12dc026400f808a046c01186632412011c05e81070166003c049809f01420d5c08a8012808b02f402386f7241220e442b884b000603f402286d50b7a19a484b8da9024a1a52059c11b017a011c37b92091072222408380c706de02cc2238ac5277a418c2b4811922da03f208dc107098e024c0239209024e02f408d4107825600c402392090dee02f443b8ee50cc6041c33480fd023e4102095c667020f00c40239209017a041a094c0470cce19a496080fc824f014c4bc40b5a3e60242007c97506a6011c90486f7017a198c0078839022a222405080ab016a4a6208fc439248202aa08dc09f0141041e8d180aa8027004c0bc40bd8caa000a009c013015502d61ae835f231e024a007c00f17f2131c4ce400f8dc2131c05a826f06a6003c4ce8eaa816b08dc00186bf0b7e417407e835d107a011a007c663017a09bc2fd935b001e1d0405a85491cb9041630f80ae820727cc9778a4a810f290c04389ea8007000c550407b800601ea032c00300c903f60018aa481f7000c20040db8006059a06bc00328b1034e00191ca819f000c94440c78006236205bc00316dd02ae0018a88814b000c59d40a3800629ba050c003149d024e0018a3a8123000c53e40718006280a036c00316f1019e0018b8e80b3000c5b14051800627ea023c0031551010600189f68047000c4da40198006274200ac343247900468a08fd300d9000e00a805115461bdc0018a9f01f621c43ee886b00221b1400c835d231e008c83a8a6b00162d5a008c051000600547ce89f324422a7a007c35305ca4e541b581650695000e028800f0022003c00189ab0121000e5a6800305f2198c07d88710fba15740558023802a2a8c525900d146d003e0018b4d0b7e01640078041004602ba020c661105e01049a740238a42005453c400f80060be417d85bf248e112c04080fc8007000c00780118dce257401c400f8022014433080030b7e1b9404d80fb10ce39c443787510c4e005437380930082011c333800f004645ea023c5bf21524b0496c84f10206041c033807080470044049859900a20054206800301f621bc3a88627001e21840dc845301f621bc3a88627002a4e5c02388bb14361a54349857505c20ab4011409380a2005400180fb10ce39c443787510c4e16fc0498c510cce003c8bd93971322288a049c051000616fc372809b09ba03ec4348821002a1b9c01892d908da14ec29e8439029a491c033d257007100465a8800301f621bc3a886e50c4e005437380390c6e0044002927700ce199c007d2ed1451000e5a6809300160054229859901f621c43ee886f0ea21ebc3138051159a415c80a840d008e0b7c367800f21621a541ca8f470cde19b406980028127189c00a8051270e4052030c09b26b617ec1e683530bf609bc06b401d814a046200ac62700c2275c03080150caa1bdc07d927910d1005602880c7002a018407d88710fba21a4313801d0caa2aec04982f924f2028c51f86fc8047008c260409380a22b8200ac6fb00290186030801d14c5018604980a105f2028c67f865500a203ec4348821107e189c331800520e20184263814d003608dc01884390d521732050c65500a203ec43486c5157e20e2049c01d0d4208dc31386fd01f621a43629478811b3f647eb82a4809b19942428e5508fd0106264856308920f8a00ec0fb10d6028c063804d0082195468180cf024e00c42af80b3003a024c2df833309de451a00ec0a30166157c32a80cf01260074028855f209a4ef49299063228e092481a8ef70d6e031408d83228083158c07d8869107e189c05186650caa036c1a98041046e43ec14b85d307a2028424484cd0e59010606380a301b60d4c026865501f621a436292f9008202cc05b40418d8a03ec4348655011a158c05186650126007417e810509de0104225925320c604641349035155e047c8e0864c81b719542b180a30cca036c06780a0816709b4627404d818e03ec434883f0c4e028c332835b012a3b1c32a8237066a174c2dd83d1016645d4230901f009a3df2063c011000a03ec43486270caa481406340a181f621a431380a0824f1b14a0f411f8d6e1b8c1e741058d8a03ec4348655019e2cf2049c6c501f621a4046886f0ea2189c332802f01262cf42258e7d090a1af425b942518a102362238b3c80830074332844b277a0104735808d0885033e07d886901460dbc09d803081931a3470c40c7a54e28f2051c2b50caa028c07d88690d8a001487c89e48147028c33382b50c4e03ec434865d107e1b144ae823b0b9a16ec62880b7824e00c2051c0fb10de1d4431392ec80074fbc00140a18d8a20e490293768123014407e4069a2160a9a024c0a3048500ae28480ae8037057413781c90bf6193402485bf27a5002e332856301550026441918100120ca475d4009801245dc0eb91808013220c004814901be14ac3964009910646041d38009086a41bc75790b501c602bc8a0814300360074005802b0332028404881f3237201a2048c5a5254604a2034c0a11de602bc25b811f2302183439d908b018e18c433f835d132e4c240a28a4307ae26fa015c3a70db60244a0a82191ea205aa005c173249202440b54009823e) (ReplayFast.packedGroup 6 0x12675080b91eb1010e0228a44807b34ac09a81371a1500ee001812b05be195434c88590f5a008409f802f27be27aa017c02d1351004602880830006011401e8e450022010c01d8dd9110600bc088862b154e294416f8e170cc646cc00085e100c100f60018045005e004444180430c564f4c9a08e16805f000c02280111106010c315803b1bb200f40178e4527a6198c70b82510092000201ec045007601646ec402f80060044021803b1bb2014c333823d047208ec441802f00ea198c993805d0002015401e8e070c96016c219842d267e1f047148e330f6e03ac1d980b080bb000c00880430c564d7c127804f000a258a029c0530006391400880430c5619a454f4053800601140088883008618ac01d8dd927a6385c128901d0002198c024c2c50462092a021ce43008a00ec6ec825704a6385c7aa80008077000c0088fa10006220c00191db005e014c0e1900f0dbe00ec72082810086046c024403b802200ec721805d09f201862168e3280bb2a1c02e8e1700bf011416f8a4480bb011472c93d321ce3e447228001081601fa029c0030dbe010c0248243044a42b201dc00300a218345b38350805f000c0298b67008a00bc6ec803b00b30ba402f89e68077000c01780111f4200ec70390e9000200f60228dd904a23b3c70b403b808a09dc0178dd90022014c6bf821b0076000402a82511c2e0174219842d239e01847148e33058200f41d98e2501621edc130403b800600bc0088fa1006e1bc43818707008a14b201bc6df000500be0228003002243ec8ed8e5900b200bc112800100aa089c70382170482097c13b8053110635fc02e8433085a38a471983b300c200dc05880e90f6e1fb413091551c4a39049be9177000900de6bf801100a6017403082b104ee014401b803b19a23474148813d1102385c6a08db301a213fc62d913501e63894720849d1d7e3912030c0f101de35043c28d1c80b3004402d8052803b220c00140118006011402c86dd0de21c0c383914100223be4001804500b21b7437887030e0e00446ec91b105d2515c00e8e1680230044120405980b2014c031800100ca01846ec406580b2102405c8fb880c7000c1cf8b6680c3018407082511c2d018602c91b500c5016671981410c62390a029c08300a301446d981370272350443f8d1c80a3000c09892c9008a000c97e88811fae083c90a93d722e64aac0df8ead0c561e32027d2c9000501360228241022202a41748bf4804f04ac32b8026805b00b40268082805b01140018a4305be45dc1948a7703b6398c3ee804f005a29e2027c04517c2214c605404d808a290c16f888d0fae29e405386550c424a9c37b90eb145e29fc370944e808f1b5436b8a86808b3bcc0014041820a448201cc4ff150d00ce2898152804f00d4901401d826627f200cc1470119003e17f81128017218c002c0c11de9000e00e80470122482400280bd0156137c4e2800b12f214344088019010613d476e8002801700ac048400381ae000a002c0910d9200140058038800b00740238033000a02f4904800f004e0142007c01d001d00ce0508005012602449b887dd0dee02f40274027813e01c2011c1250909007605a81790e6e00740458022803b00e40bc94210065004e58582251e2d001600980050071006e35e86bf11fe049a009c6e106aa004c0298565004e397408c815d231e00541a08663003601041bd807310da3d7c70687c1230a1b9400e810f025101063318027041a2fe2009c013011204641aa826f1b4e04841a58079023e0bb43a040139cba01040a680450006004c05b8ff51e9225d407e40458006011402680410dee1b1c946404d829a010429f84390cc6001400d4045829a010402282f90ada029485c8827111e036c37285bf00c101161378663012a159c07a912d0e820394026404180ce0164283806c807f030c05c80bf248500ce0198019281203ec3178065048200fc02082db1fb23a2a01fc62f281203ec154403380a6008e904800a803300cc77980d3007e1cfc103911b1de6008c019801902160c943ea911d206a267464c402380663bcc069873f040e1f540198ef301a601140118325040e00cc085911d1e4e40d457c402380663bcc01140458d923bcc019800a807f00fc09583251de618dc003403f9de6034c019c10b04020d6439f803307564dfc7708101007e0a52019d37f1dc2037439f85650402422c0344013819e019c2b5806c8017008c05e8013001e024c01980a121f21f5c005807b27260472005c00f0016028c011801301261bec01980a125c63b942b4804502f2025c0a7946b015501ee1808178806700cc007809712f100ce00780c722b6004c04986fb017a21dc772807a8017004c04986fb001e008c05e88771dca002c07c806b0122053ca3890b88017004c04980bd0016008c87c87d702f20c04050400b801e004c04986fb004602f406385630e6e025c00580a10156138c7e285690dc60474580803306ba13143bf4149881a0fd20a2c40d07e502be20a80ae828710840574141883202ba09fc523015d04ee25e80ae8267143c057412b8c5202ba094c53709e100c62ab8030824f15640184125889600c208fc44d0061046e2a680308233058401840898ac200c2039c0730111005e0048016822b195498641078cc20aca059c009070502163638da8809b))) (q (q (ReplayFast.packedGroup 6 0x62008c4bb00d9003e03e80a4800b045c13b80050016020c03082dd175a0044007802c802309048dc8d0c801f19640ea927925e1002e04180730a1a010a002c00500160b6413b80dd1b42020c030874f0c36003c001806702f202740ee8bdc801f368406e817523e9002e04182db04ee44ec10486210182018c09f802e800f3f5c06d80b4800b01a408680728003001c000843501d10006000800500ea022c031805900c200a2002c007006e01742168001009e0184008800b001e001470c800100260b6c79a4005809e007400280ae8027013c0bc400f80020904030859b28ae375c0708dca80170314000803700ba01643828703003a0184038804700160be4009801b0cce03cc259831b06ba003c05d809b07f6005418a803102520f0c23f8a0d1109003e17c803700ba03cc18f80bf00b21c1c35e86430b860d349b380ff00b6003a00dc2f9018a00dc02c87070e0a1c0c027801d004a093c18d84b50c9203d414080150035004e02780968017031401b80590e06013c000806100262c8408384390015004e00e80d7006e0164381805d000203cc2568e690bd203da000c0710dee004c01b804f0002016402e860d000e012402380770186122c05e801f0cce129c25884b3002200d4005802b0772017c38d8c1f1c32222444582ab107e00e427b803f011a0c6c179884f0bba08840258148807f4d6c06685c527c100e606a82ab0772011c02a8043150e05142ee87ed0fde1fe406c9187087e110412883610b9e115c5308b6a806b00dc02c8007003e01dc25684a70e061c1402e843308fd007e03b800700de15a400f84c30071007e037856900ee02f40278013000200fc00580350872387400f84b4807f01dc00383fd009200dc02c87030026007496a803f04de035c2f4406f80ee02f403784a3095e00440648e4880df01dc05c801d0132035c050806f1c9102860038099003a01dc06b80b90142130c0379272814301dc05e80b9009e004c000801f002201bc0644099806e016403b80bd0e06013c00985e90c92025e21c8445001501de03b80a3000e00dc02e8435007300e40084077800e012400e80a100ed00e6003803700ba10b4024804f0026000404b805f22de38d401c8d42812f013c04b809902f1028e0278013003a4d1a03bc037000e012402c87070e06004c00e8fdd12d639a40914007806e01640278077000d02662d0859b1b69004e04c8013016e02f47cc40138132028c01b80590e0e1c0c00940a3806e017402790e90656018c0034099806e013c02c805d0e061c1c04c90e900c6028c0034099849a0a8a03bc0bd018d01c600e804f02f22a2c2838a7e805301e4003401f89a20124055802b0bc2007c27c8a86803f001c024801d21be2d6c70c86811c921a2c21a8e468017007403b800b21be2d6c63080711c75002e00e8007009200ac03b80990022037c00f8001055600a40548b1d01de38fc00584ab0166165410f81cb1a8d02a67248e3b0c76190432283fa8053007400380490132007c0028e49183e38ec31d864528b6007401b831b00b20bec3838b0b141a034c05484fd0ea5007e00e801f000a0b34724401f809243a4127801f005200dc02c805d0e0603cc89140df802200740038049005601dc3468098816700746da8db1000a12ac057c5ff0166165204cce151c3212ac58e90df001603bc2ff85950022369470e8e0f03960aec10f8d3680ef00ac0038049003a13e454380351c2a017c0088b5b09421a040738e1d1b4a16743348b7080bf166c0bc4035805613e402f402b800e384c0158035002101c60718f18806b00d4024c063011500d65ad801d0d0238e421a868b1c6d00ae7098007003a0354348868d1c6e38e403180f3171a03bc0008e350922166c03882db005638c422a8ea11c4d00ae322945b1c0638840dc821c800f00ac2688011028602bc003807713b601240758e130b4200d4038c2df00e101de01584d10022050c00380af0132389c70885ed0d1a03c2015d141003a037c07c802b015e01dc5cc801081f33b1487e4077a28202bc03b8141002238b47158e1101c63c7427c84d901a6128409690328057384c015805e81bf3a5c2a180110172037c7ac80eb0b4205e2070c4f901a5031e0708fd32282031a07ac64d0ca21c0c35b80588167072c05940f3803a43a416282cd006e08c41fd870300b103c604c8e2e81df001484140eb815e36ba015c02b026629da074c03700b90396097801c804b00a4012801f0f8209cc32540dd8d9200ba011c06b0045036e38287070365021e0ee851f00e5011602280868013011408140038012000a03ec07d0005023e0478002813b0274001400d801a000a06bc0451df9034e02289fc802b011400a4017808a005c00140d184ca000a054c0450151033e0a88002818f01145ba40c1808a15ea05ec0451f2102de0228f60816b011495540b38f1a000a058c0451d8d02ae02292f4814f02cc00140a5808a473a051c0451ea9028602293d2812f01148b94095a7b6000a049d3c50005024698c8002811b0114391408b9d6a000a044c6ed000501fe375800280f71cd400140798e76000a03ac6dd000501ce0228a4280e30114569406d808a2902034c0451345019e022820e80cb011452840638c56000a030c04505d10176379800280b31bc400140538652000a028d1810005) (ReplayFast.packedGroup 4 0x2b444d04009802a003c004860d00161b1c16f86550122027435391d8802b0024007801500c6002c5538f15108e20fc3ee8857022a199c7a3835d15a2240451e4009801e00440048a7f07b229c4010801500c62a9c2de86550036183400e8f71136e08dc05840218df21bec03580ed1479007632a800f00221834363800b20fa02b425b81cf03b6007200ac009002a04fc53f401f820a01048ee8020803b2adc0bc400b8002002a00dc2df00c90016000800480333c440bc4017800647f40bc40138c1a023c16e8f08801f000404180370126003c0bc400180a60002008c07f0001001e000800700c60eb2003c00100ea022403c8053000e019a007c0330a3e29ca004c00100a6020c000800900a6005a004c0090006021c0bc40098002014c02891d5000201440298ebb0002004c0298fd7000605e4004805103321c4400c803d02760044216800e803300040299366801f003c16f8c6a802b00040298082802700040298003010605e428f802e801300040298117014e0004009800301ca05e4029811700a201ec00485670212065c00c8081002900663308125085e008a004c00100a6020c009800302f2002437d851f145d00260008a0d00a6020c18a8008802b00040298083062a1be4004c0090a3e0112009c00100a6045c0b4866306b6)) (q (ReplayFast.packedGroup 3 0x5e479a823b0025001e0038017000e015c00580050012007c4fc4005801e1834004800b05be19540038015001a018c37b86c710b600443348565000a27d2006d1fd027e003200ac6f70caa002c16f800f0c1a1b1c067801180161bdc32a82df001e18343638018800f002432a80610482002c16f800f00221834363944f005e2fd400c85990aca021453d800701a2003404a84b70075002632a800b05be002437b800f0c1a1b1c42d865500121b1c00586670cd2005404f865500160b7c00486f7001e00443638e8706ba2b445168a3901a2009a00ac0090cce195400582df0dee003c00886c70196027c743801d06ba) (ReplayFast.packedGroup 1 0xc53c8001010614345424003801e0024002800700c6000c0268111010a2a9a001c00900c2003c363800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28717 : (runProg 6 (evenMask 217) (s28717,get4 s28717 0) p28717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h68 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z800,(R Z5241 u114 114),Z800,Z800⟩,⟨Z1797,(R Z6410 u28 28),Z1797,Z1797⟩,⟨Z2660,Z7641,Z2660,Z2660⟩⟩,⟨⟨Z268,Z3878,Z268,Z268⟩,⟨(R Z1098 u30 30),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1972,(R Z6922 u28 28),Z1972,Z1972⟩,(R Z2876 u120 120)⟩,⟨⟨(R u65 Z427 65),Z4484,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5657 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z7063,Z2207,Z2207⟩,(R u126 Z3200 126)⟩,⟨⟨Z679,(R Z4866 u106 106),Z679,Z679⟩,⟨Z1594,(R Z5826 u114 114),Z1594,Z1594⟩,⟨Z2430,(R Z7359 u28 28),Z2430,Z2430⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R Z5286 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u44 Z1835 44),(R Z6558 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7734 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4067,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1126,(R (R (R Z5406 u26 26) u90 90) u114 114),Z1126,Z1126⟩,⟨(R u71 Z2007 71),Z6941,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z514 u27 27),(R (R Z4599 u107 107) u114 114),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1392 91),(R Z5681 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2256 44),Z7158,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3245⟩,⟨⟨Z703,(R (R Z4938 u26 26) u90 90),Z703,Z703⟩,⟨Z1649,(R Z6062 u28 28),Z1649,Z1649⟩,⟨(R u44 Z2472 44),(R Z7424 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3778,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5341 u26 26) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1897 u53 53),Z6685,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),(R Z7760 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4259 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5553 u107 107) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z6980,Z2052,Z2052⟩,(R u121 Z2963 121)⟩,⟨⟨Z578,Z4783,Z578,Z578⟩,⟨Z1485,Z5736,Z1485,Z1485⟩,⟨(R Z2320 u46 46),(R Z7252 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z740 71),(R Z4992 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z6163,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z7491 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3833,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1044,(R (R Z5361 u26 26) u90 90),Z1044,Z1044⟩,⟨(R Z1945 u46 46),Z6896,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7830,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4379,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5616 u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u57 Z2089 57),Z7019,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3055 121)⟩,⟨⟨Z635,(R Z4828 u106 106),Z635,Z635⟩,⟨Z1563,(R (R Z5778 u106 106) u114 114),Z1563,Z1563⟩,⟨(R u126 Z2384 126),(R Z7322 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3382⟩,⟨⟨Z780,Z5034,Z780,Z780⟩,⟨Z1738,(R Z6311 u28 28),Z1738,Z1738⟩,⟨Z2632,Z7547,Z2632,Z2632⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z804,Z5250,Z804,Z804⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6494 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2664,(R Z7649 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z287,Z3882,Z287,Z287⟩,⟨Z1103,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1103,Z1103⟩,⟨Z1976,Z6926,Z1976,Z1976⟩,(R u56 Z2884 56)⟩,⟨⟨Z436,(R Z4531 u114 114),Z436,Z436⟩,⟨(R u91 Z1373 91),(R Z5664 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 Z2244 44),Z7075,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u126 Z3204 126)⟩,⟨⟨Z684,(R Z4874 u107 107),Z684,Z684⟩,⟨Z1603,(R Z5841 u114 114),Z1603,Z1603⟩,⟨Z2441,Z7372,Z2441,Z2441⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5302 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,Z6602,Z1850,Z1850⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7743 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4087 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R (R Z5417 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z519 u27 27),Z4623,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1430 91),Z5691,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2260 44),Z7183,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3255⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4942 u26 26) u90 90) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1655,Z6114,Z1655,Z1655⟩,⟨Z2488,Z7437,Z2488,Z2488⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z943 u27 27),(R (R Z5345 u26 26) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1903 117),Z6884,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7767 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z334,(R (R (R Z4275 u26 26) u90 90) u106 106),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5589 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,Z6987,Z2067,Z2067⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u68 Z589 68),(R (R Z4788 u26 26) u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1496 u125 125),(R (R Z5753 u106 106) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,Z7273,Z2330,Z2330⟩,Z3321⟩,⟨⟨(R u71 Z748 71),Z5004,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z6202,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,Z7510,Z2579,Z2579⟩,Z3591⟩⟩,⟨⟨⟨Z194,Z3859,Z194,Z194⟩,⟨(R u117 Z1053 117),(R (R Z5366 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,Z6905,Z1951,Z1951⟩,(R u56 Z2830 56)⟩,⟨⟨(R u71 Z370 71),Z4419,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5620 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z7025,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z646,(R Z4839 u106 106),Z646,Z646⟩,⟨(R u91 Z1580 91),(R Z5794 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2401,Z7334,Z2401,Z2401⟩,Z3388⟩,⟨⟨Z784,(R (R Z5196 u26 26) u90 90),Z784,Z784⟩,⟨(R Z1760 u106 106),Z6330,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2643,(R Z7578 u28 28),Z2643,Z2643⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,(R (R Z5268 u106 106) u107 107),Z808,Z808⟩,⟨(R u44 Z1820 44),Z6507,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2668,(R Z7689 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,⟨Z1114,(R (R Z5392 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6931,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u56 Z2897 56)⟩,⟨⟨(R Z464 u26 26),(R (R Z4556 u106 106) u107 107),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u91 Z1378 91),(R Z5670 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2248 44),Z7093,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u126 Z3208 126)⟩,⟨⟨Z690,Z4888,Z690,Z690⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5855 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),Z7383,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u65 Z853 65),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1857 68),Z6641,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7748 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4203,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5525,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z6965,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2951 121)⟩,⟨⟨Z546,Z4665,Z546,Z546⟩,⟨Z1459,Z5700,Z1459,Z1459⟩,⟨(R u44 Z2266 44),Z7207,(R u44 Z2266 44),(R u44 Z2266 44)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z6134,Z1659,Z1659⟩,⟨(R Z2502 u108 108),(R Z7447 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z971 20),(R (R Z5351 u26 26) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,Z6888,Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),Z7798,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4284 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5596,Z1182,Z1182⟩,⟨(R Z2077 u120 120),(R Z6996 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z3020 57)⟩,⟨⟨Z620,(R (R Z4792 u26 26) u90 90),Z620,Z620⟩,⟨(R u126 Z1530 126),(R (R Z5760 u106 106) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,Z7293,Z2339,Z2339⟩,Z3335⟩,⟨⟨Z762,(R Z5019 u106 106),Z762,Z762⟩,⟨Z1712,Z6222,Z1712,Z1712⟩,⟨Z2585,Z7517,Z2585,Z2585⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z5372 u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,Z6912,Z1955,Z1955⟩,(R Z2851 u53 53)⟩,⟨⟨(R u1 Z398 1),Z4439,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5626 u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7034,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R Z3120 u108 108)⟩,⟨⟨Z651,(R Z4843 u114 114),Z651,Z651⟩,⟨(R u91 Z1584 91),(R Z5801 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2413,Z7340,Z2413,Z2413⟩,Z3413⟩,⟨⟨Z790,(R (R Z5201 u26 26) u90 90),Z790,Z790⟩,⟨Z1765,Z6354,Z1765,Z1765⟩,⟨Z2649,(R Z7591 u28 28),Z2649,Z2649⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5276 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1826 44),(R Z6538 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2672 56),(R Z7694 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z295,Z3995,Z295,Z295⟩,⟨Z1121,(R (R Z5398 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z6936 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4568 u106 106) u114 114),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1388 91),(R (R Z5674 u107 107) u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2252 44),Z7121,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3231⟩,⟨⟨Z699,Z4926,Z699,Z699⟩,⟨Z1637,Z6031,Z1637,Z1637⟩,⟨Z2454,Z7396,Z2454,Z2454⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z868 20),(R (R Z5335 u26 26) u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1871,Z6661,Z1871,Z1871⟩,⟨(R u117 Z2746 117),(R Z7753 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4227,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5536 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2042 56),Z6975,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u44 Z559 44),(R (R Z4768 u26 26) u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1470 u30 30),(R (R Z5711 u106 106) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,Z7240,Z2310,Z2310⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z725 7),Z4971,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z6149,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u108 108),Z7460,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3828,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5355 u26 26) u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1928,Z6892,Z1928,Z1928⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7815,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4308 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u20 Z1193 20),(R (R Z5608 u106 106) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2081 u120 120),Z7004,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z3032 57)⟩,⟨⟨Z628,(R (R Z4798 u26 26) u90 90),Z628,Z628⟩,⟨(R u126 Z1542 126),(R Z5772 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u125 125),Z7300,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3375⟩,⟨⟨Z773,(R Z5024 u107 107),Z773,Z773⟩,⟨Z1729,Z6273,Z1729,Z1729⟩,⟨Z2620,(R Z7526 u28 28),Z2620,Z2620⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),Z1077,Z1077⟩,⟨Z1963,Z6918,Z1963,Z1963⟩,(R u117 Z2865 117)⟩,⟨⟨(R u65 Z418 65),Z4469,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5641 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2194 44),Z7054,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z657,Z4857,Z657,Z657⟩,⟨Z1589,(R Z5816 u107 107),Z1589,Z1589⟩,⟨Z2423,Z7348,Z2423,Z2423⟩,Z3422⟩,⟨⟨Z796,(R (R Z5207 u26 26) u90 90),Z796,Z796⟩,⟨Z1790,Z6374,Z1790,Z1790⟩,⟨Z2656,(R Z7596 u28 28),Z2656,Z2656⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z801,Z5245,Z801,Z801⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z6411 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2661,(R Z7645 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z269,Z3879,Z269,Z269⟩,⟨Z1099,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1099,Z1099⟩,⟨Z1973,Z6923,Z1973,Z1973⟩,(R u56 Z2879 56)⟩,⟨⟨(R u65 Z428 65),(R Z4519 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1368 91),Z5658,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2209,Z7068,Z2209,Z2209⟩,(R u126 Z3201 126)⟩,⟨⟨Z680,(R Z4869 u107 107),Z680,Z680⟩,⟨Z1595,(R Z5827 u114 114),Z1595,Z1595⟩,⟨Z2431,(R Z7360 u28 28),Z2431,Z2431⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z828 1),(R Z5292 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1845,(R Z6562 u28 28),Z1845,Z1845⟩,⟨(R u20 Z2682 20),(R Z7735 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z305 7),Z4071,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1127,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1127,Z1127⟩,⟨(R u71 Z2010 71),Z6947,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z515,(R (R Z4600 u107 107) u114 114),Z515,Z515⟩,⟨(R u91 Z1393 91),Z5682,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2257 44),Z7170,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3246⟩,⟨⟨Z704,(R (R Z4939 u26 26) u90 90),Z704,Z704⟩,⟨Z1651,Z6081,Z1651,Z1651⟩,⟨(R (R Z2478 u46 46) u64 64),Z7431,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5342 u26 26) u90 90) u106 106),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1899,Z6702,Z1899,Z1899⟩,⟨(R u117 Z2758 117),(R Z7761 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4263 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5560 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,Z6981,Z2057,Z2057⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u68 Z580 68),(R (R Z4785 u26 26) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,(R Z5741 u114 114),Z1487,Z1487⟩,⟨Z2323,(R Z7254 u28 28),Z2323,Z2323⟩,Z3317⟩,⟨⟨(R u71 Z742 71),(R Z4993 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z6166,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7493,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3533⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3837,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1046 u53 53),(R (R (R Z5363 u26 26) u90 90) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1948 u46 46),Z6898,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7831,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4387 u107 107),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1210,(R Z5617 u107 107),Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z7021,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z638,(R Z4829 u107 107),Z638,Z638⟩,⟨Z1569,(R Z5788 u106 106),Z1569,Z1569⟩,⟨(R u126 Z2388 126),Z7326,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3384⟩,⟨⟨Z781,Z5040,Z781,Z781⟩,⟨Z1739,Z6318,Z1739,Z1739⟩,⟨Z2634,Z7564,Z2634,Z2634⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z805,(R Z5252 u114 114),Z805,Z805⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6495 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2665,(R Z7650 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,⟨Z1105,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1105,Z1105⟩,⟨Z1977,Z6927,Z1977,Z1977⟩,(R u56 Z2885 56)⟩,⟨⟨Z440,(R Z4532 u114 114),Z440,Z440⟩,⟨(R u91 Z1375 91),(R Z5665 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u44 Z2245 44),Z7077,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u126 Z3205 126)⟩,⟨⟨Z686,(R Z4875 u107 107),Z686,Z686⟩,⟨Z1606,(R Z5842 u114 114),Z1606,Z1606⟩,⟨Z2443,Z7375,Z2443,Z2443⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R (R Z5328 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1851 68),Z6610,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2700,(R Z7745 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z309 7),(R Z4099 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z5522 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6957,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z525 91),(R Z4627 u114 114),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1439,Z5692,Z1439,Z1439⟩,⟨(R u44 Z2261 44),Z7197,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3257⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,Z6126,Z1656,Z1656⟩,⟨Z2489,Z7439,Z2489,Z2489⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z954 91),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1905 117),Z6885,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7768 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5590,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z6989,Z2069,Z2069⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4789 u26 26) u90 90) u106 106),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1497 u125 125),(R (R Z5754 u106 106) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z7275,Z2332,Z2332⟩,Z3323⟩,⟨⟨(R u71 Z749 71),(R (R Z5012 u106 106) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z6206,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2581,(R Z7512 u28 28),Z2581,Z2581⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R (R (R Z5367 u26 26) u90 90) u114 114),Z1054,Z1054⟩,⟨Z1952,Z6906,Z1952,Z1952⟩,(R u56 Z2832 56)⟩,⟨⟨Z387,Z4427,Z387,Z387⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5623 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z7026,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3115⟩,⟨⟨Z647,(R Z4840 u107 107),Z647,Z647⟩,⟨Z1581,(R (R Z5796 u107 107) u114 114),Z1581,Z1581⟩,⟨Z2402,Z7336,Z2402,Z2402⟩,Z3390⟩,⟨⟨Z785,(R (R (R Z5198 u26 26) u90 90) u106 106),Z785,Z785⟩,⟨(R (R Z1762 u106 106) u114 114),Z6337,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2644,(R Z7588 u28 28),Z2644,Z2644⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z809,(R Z5269 u106 106),Z809,Z809⟩,⟨Z1821,Z6515,Z1821,Z1821⟩,⟨Z2669,(R Z7690 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z292,Z3898,Z292,Z292⟩,⟨Z1115,(R (R Z5395 u26 26) u90 90),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z6932,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u56 Z2899 56) u64 64)⟩,⟨⟨Z477,(R Z4557 u106 106),Z477,Z477⟩,⟨(R u91 Z1384 91),(R Z5671 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2249 44),(R Z7097 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u126 Z3209 126)⟩,⟨⟨Z692,(R Z4892 u114 114),Z692,Z692⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5862 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2451,Z7389,Z2451,Z2451⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R Z5332 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),Z6642,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7749 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z318 71),Z4211,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z5527,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6968,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z547,Z4671,Z547,Z547⟩,⟨Z1461,Z5707,Z1461,Z1461⟩,⟨(R u44 Z2267 44),Z7210,(R u44 Z2267 44),(R u44 Z2267 44)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z720 7),(R (R Z4947 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z6142,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u108 108),(R Z7448 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z974 20),(R (R Z5352 u26 26) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1924,Z6889,Z1924,Z1924⟩,⟨Z2772,Z7801,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1187 20),Z5601,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2078,(R Z6999 u28 28),Z2078,Z2078⟩,(R u57 Z3021 57)⟩,⟨⟨Z621,(R (R (R Z4793 u26 26) u90 90) u114 114),Z621,Z621⟩,⟨(R u126 Z1535 126),(R (R Z5762 u106 106) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),Z7295,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3341⟩,⟨⟨Z765,(R Z5021 u107 107),Z765,Z765⟩,⟨Z1723,Z6226,Z1723,Z1723⟩,⟨Z2586,Z7519,Z2586,Z2586⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z6914,Z1957,Z1957⟩,(R u117 Z2862 117)⟩,⟨⟨(R u1 Z401 1),Z4443,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1235,Z5627,Z1235,Z1235⟩,⟨(R u44 Z2151 44),Z7035,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3121 u108 108)⟩,⟨⟨Z652,Z4847,Z652,Z652⟩,⟨(R u91 Z1585 91),(R (R Z5805 u107 107) u114 114),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2415,Z7342,Z2415,Z2415⟩,Z3415⟩,⟨⟨Z791,(R (R (R Z5202 u26 26) u90 90) u114 114),Z791,Z791⟩,⟨Z1787,Z6358,Z1787,Z1787⟩,⟨Z2651,(R Z7592 u28 28),Z2651,Z2651⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z5279 u107 107) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1829 44),(R Z6542 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7695 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z296,Z3999,Z296,Z296⟩,⟨Z1123,(R (R Z5401 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u7 Z1995 7),Z6938,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2936 57)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4591 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1389 91),(R Z5678 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2253 44),Z7123,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R Z3232 u64 64)⟩,⟨⟨Z700,(R Z4927 u106 106),Z700,Z700⟩,⟨Z1640,Z6046,Z1640,Z1640⟩,⟨(R u44 Z2459 44),Z7400,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z877 20),(R (R Z5338 u26 26) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1873,Z6677,Z1873,Z1873⟩,⟨(R u117 Z2748 117),(R Z7756 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4229 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5541,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2044 56),Z6976,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z2957 121)⟩,⟨⟨Z573,(R Z4774 u106 106),Z573,Z573⟩,⟨(R Z1471 u30 30),(R Z5715 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2316 u46 46),Z7241,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z733 71),(R Z4981 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),Z6150,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z7481,Z2507,Z2507⟩,Z3525⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3829,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z5356 u26 26) u90 90),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1931,Z6893,Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z7817,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4311 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5611 u106 106) u114 114),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2082 u120 120),Z7006,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z3045 121)⟩,⟨⟨Z629,Z4814,Z629,Z629⟩,⟨(R u126 Z1546 126),(R Z5773 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u125 125),Z7302,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3376⟩,⟨⟨Z774,(R Z5027 u107 107),Z774,Z774⟩,⟨Z1734,Z6294,Z1734,Z1734⟩,⟨Z2623,(R Z7529 u28 28),Z2623,Z2623⟩,Z3617⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1079,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1079,Z1079⟩,⟨Z1966,Z6919,Z1966,Z1966⟩,(R u117 Z2866 117)⟩,⟨⟨(R u65 Z421 65),(R Z4473 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5653 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 Z2196 44),(R Z7058 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z663,(R (R Z4859 u106 106) u107 107),Z663,Z663⟩,⟨(R u91 Z1590 91),(R Z5817 u114 114),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2426,Z7350,Z2426,Z2426⟩,Z3424⟩,⟨⟨Z797,Z5233,Z797,Z797⟩,⟨Z1791,Z6382,Z1791,Z1791⟩,⟨Z2657,Z7615,Z2657,Z2657⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,Z5246,Z802,Z802⟩,⟨(R Z1814 u67 67),Z6442,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2662,(R Z7646 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1974,Z6924,Z1974,Z1974⟩,(R u56 Z2881 56)⟩,⟨⟨(R u65 Z430 65),Z4523,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1369 91),Z5661,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2215,(R Z7072 u28 28),Z2215,Z2215⟩,(R u126 Z3202 126)⟩,⟨⟨Z682,(R (R Z4870 u107 107) u114 114),Z682,Z682⟩,⟨(R u91 Z1597 91),Z5831,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2435,(R Z7361 u28 28),Z2435,Z2435⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R Z6566 u28 28),Z1847,Z1847⟩,⟨(R u56 Z2683 56),(R Z7736 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4079,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1128,(R (R Z5410 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u71 Z2012 71),Z6951,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z517 u27 27),(R Z4619 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1426 91),Z5685,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2258 44),Z7176,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3247⟩,⟨⟨Z705,(R (R Z4940 u26 26) u90 90),Z705,Z705⟩,⟨Z1653,Z6097,Z1653,Z1653⟩,⟨Z2482,(R Z7434 u28 28),Z2482,Z2482⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3782,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5343 u26 26) u90 90) u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1900 117),Z6705,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),(R Z7762 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4265 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5566 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R Z6982 u28 28),Z2058,Z2058⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u68 Z583 68),(R (R Z4786 u26 26) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1490,Z5745,Z1490,Z1490⟩,⟨Z2325,(R Z7255 u28 28),Z2325,Z2325⟩,Z3318⟩,⟨⟨(R u71 Z745 71),Z4994,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z6178,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7504,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3534⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),Z3854,(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R Z1049 u53 53),(R (R (R Z5364 u26 26) u90 90) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1949 u46 46),Z6899,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 Z2818 126),Z7846,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4391,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z5618 u107 107),Z1222,Z1222⟩,⟨(R u57 Z2097 57),Z7022,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z641,Z4830,Z641,Z641⟩,⟨(R Z1574 u27 27),(R (R Z5790 u107 107) u114 114),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2390 126),Z7332,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3385⟩,⟨⟨Z782,(R (R Z5194 u26 26) u90 90),Z782,Z782⟩,⟨Z1751,Z6325,Z1751,Z1751⟩,⟨Z2635,Z7566,Z2635,Z2635⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z806,(R Z5262 u114 114),Z806,Z806⟩,⟨Z1818,Z6502,Z1818,Z1818⟩,⟨Z2666,Z7665,Z2666,Z2666⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨Z1108,(R (R Z5390 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z6929,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u56 Z2888 56)⟩,⟨⟨Z453,Z4551,Z453,Z453⟩,⟨(R u91 Z1376 91),(R (R Z5666 u106 106) u114 114),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u44 Z2246 44),Z7084,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u126 Z3206 126)⟩,⟨⟨Z687,(R Z4883 u114 114),Z687,Z687⟩,⟨Z1614,Z5846,Z1614,Z1614⟩,⟨(R Z2448 u107 107),Z7378,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R (R Z5329 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),Z6622,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7746 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4191 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z5523 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6959,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z531 91),Z4647,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5693 u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2262 44),Z7199,(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z714 7),(R (R Z4944 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1657,Z6127,Z1657,Z1657⟩,⟨Z2490,Z7442,Z2490,Z2490⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z958 91),(R (R Z5347 u26 26) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1911 117),Z6886,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7774,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z5591,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z6990,Z2071,Z2071⟩,Z3018⟩,⟨⟨Z599,(R (R (R Z4790 u26 26) u90 90) u107 107),Z599,Z599⟩,⟨(R Z1498 u125 125),(R (R (R Z5755 u106 106) u107 107) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,Z7278,Z2334,Z2334⟩,Z3326⟩,⟨⟨(R u71 Z751 71),(R Z5013 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z6209,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z7514,Z2582,Z2582⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5368 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1953,Z6908,Z1953,Z1953⟩,(R u56 Z2833 56)⟩,⟨⟨(R u1 Z389 1),(R Z4431 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u120 120),(R Z5624 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2126 121),Z7028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3118 u108 108)⟩,⟨⟨Z649,Z4841,Z649,Z649⟩,⟨Z1582,(R Z5797 u107 107),Z1582,Z1582⟩,⟨Z2404,Z7337,Z2404,Z2404⟩,Z3405⟩,⟨⟨Z787,(R (R (R Z5199 u26 26) u90 90) u107 107),Z787,Z787⟩,⟨(R (R Z1763 u106 106) u114 114),Z6338,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2645,(R Z7589 u28 28),Z2645,Z2645⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z810,(R Z5270 u106 106),Z810,Z810⟩,⟨(R u44 Z1823 44),Z6526,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u20 Z2670 20),(R Z7691 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z293,Z3975,Z293,Z293⟩,⟨Z1118,(R (R Z5396 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6934,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R Z488 u106 106),(R Z4559 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u91 Z1385 91),(R Z5672 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2250 44),(R Z7118 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z693,Z4903,Z693,Z693⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6029,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),Z7390,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z5333 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1863 68),Z6646,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7751 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4219 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5530,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,(R Z6972 u28 28),Z2024,Z2024⟩,(R u121 Z2953 121)⟩,⟨⟨(R u44 Z550 44),(R Z4688 u114 114),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1464,(R Z5709 u106 106),Z1464,Z1464⟩,⟨(R u44 Z2268 44),(R Z7217 u28 28),(R u44 Z2268 44),(R u44 Z2268 44)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z4950 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z6145,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2504,(R Z7450 u28 28),Z2504,Z2504⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z977 20),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1925,Z6890,Z1925,Z1925⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7806,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4295 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5602 u114 114),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2079 u120 120),Z7002,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3029 57)⟩,⟨⟨Z625,(R (R Z4794 u26 26) u90 90),Z625,Z625⟩,⟨(R u126 Z1536 126),(R Z5763 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u125 125),(R Z7297 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3372⟩,⟨⟨Z770,(R Z5022 u107 107),Z770,Z770⟩,⟨Z1724,Z6245,Z1724,Z1724⟩,⟨Z2613,Z7520,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R (R Z5374 u26 26) u90 90) u106 106),Z1070,Z1070⟩,⟨Z1959,Z6916,Z1959,Z1959⟩,(R u117 Z2863 117)⟩,⟨⟨Z410,(R Z4447 u114 114),Z410,Z410⟩,⟨(R u57 Z1253 57),Z5636,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2161 u46 46),Z7042,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3123 u108 108)⟩,⟨⟨Z653,Z4848,Z653,Z653⟩,⟨(R u91 Z1586 91),(R (R Z5806 u107 107) u114 114),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,(R Z7343 u28 28),Z2418,Z2418⟩,Z3417⟩,⟨⟨Z794,(R (R Z5203 u26 26) u90 90),Z794,Z794⟩,⟨Z1788,Z6359,Z1788,Z1788⟩,⟨Z2652,(R Z7594 u28 28),Z2652,Z2652⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5283 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R Z6550 u28 28),Z1830,Z1830⟩,⟨(R u56 Z2677 56),(R Z7696 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4011 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1124,(R (R Z5402 u26 26) u90 90),Z1124,Z1124⟩,⟨(R u7 Z1996 7),Z6939,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2937 57)⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4595 u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u91 Z1390 91),(R Z5679 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2254 44),(R Z7132 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3233 u64 64)⟩,⟨⟨Z701,(R Z4931 u114 114),Z701,Z701⟩,⟨Z1641,Z6054,Z1641,Z1641⟩,⟨(R u44 Z2461 44),Z7408,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z880 20),(R (R Z5339 u26 26) u90 90),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1893,Z6678,Z1893,Z1893⟩,⟨(R u117 Z2749 117),(R Z7757 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4231 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5545 u106 106) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2047 56),Z6977,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u68 Z574 68),Z4777,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u30 30),(R (R Z5719 u107 107) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2318 u46 46),Z7243,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z736 71),Z4983,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),Z6158,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z7482,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3528⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3830,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R (R Z5357 u26 26) u90 90) u114 114),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1937,Z6894,Z1937,Z1937⟩,⟨(R u62 Z2790 62),Z7818,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4371,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1197 56),(R Z5612 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2083,Z7016,Z2083,Z2083⟩,(R u121 Z3046 121)⟩,⟨⟨Z631,Z4826,Z631,Z631⟩,⟨Z1553,(R (R Z5774 u106 106) u114 114),Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z7314,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3378⟩,⟨⟨Z777,(R Z5030 u114 114),Z777,Z777⟩,⟨Z1735,Z6307,Z1735,Z1735⟩,⟨Z2629,Z7539,Z2629,Z2629⟩,Z3619⟩⟩,⟨⟨⟨Z265,Z3876,Z265,Z265⟩,⟨Z1082,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1082,Z1082⟩,⟨Z1968,Z6920,Z1968,Z1968⟩,Z2868⟩,⟨⟨(R u65 Z422 65),Z4481,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5654 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2197 44),Z7060,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u62 Z3181 62)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4861 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 Z1591 91),Z5818,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,(R Z7356 u28 28),Z2427,Z2427⟩,Z3425⟩,⟨⟨Z798,(R Z5238 u107 107),Z798,Z798⟩,⟨Z1792,Z6394,Z1792,Z1792⟩,⟨Z2658,Z7630,Z2658,Z2658⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z803,Z5247,Z803,Z803⟩,⟨(R (R Z1815 u67 67) u107 107),Z6450,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2663,(R Z7647 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z272,Z3881,Z272,Z272⟩,⟨(R Z1102 u30 30),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1975,Z6925,Z1975,Z1975⟩,(R u56 Z2882 56)⟩,⟨⟨(R u65 Z431 65),Z4527,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1372 91),(R (R Z5663 u106 106) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u44 Z2243 44),Z7074,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u126 Z3203 126)⟩,⟨⟨Z683,(R Z4871 u107 107),Z683,Z683⟩,⟨(R u91 Z1598 91),Z5837,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2437,Z7365,Z2437,Z2437⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z5301 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z6594,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7741 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4083 u106 106),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1129,(R (R Z5411 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z6953,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2942 57)⟩,⟨⟨(R Z518 u27 27),Z4621,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1427 91),Z5688,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2259 44),(R Z7178 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3254⟩,⟨⟨(R u7 Z707 7),(R (R Z4941 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1654,Z6099,Z1654,Z1654⟩,⟨Z2484,Z7436,Z2484,Z2484⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R (R Z5344 u26 26) u90 90),Z917,Z917⟩,⟨Z1902,Z6710,Z1902,Z1902⟩,⟨(R u117 Z2764 117),(R Z7766 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4271 u26 26) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1169 71),(R Z5575 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z6986,Z2061,Z2061⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u68 Z586 68),(R (R Z4787 u26 26) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u125 125),Z5752,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2328,(R Z7256 u28 28),Z2328,Z2328⟩,Z3319⟩,⟨⟨(R u71 Z746 71),Z4997,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z6194 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7507,Z2576,Z2576⟩,Z3589⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),Z3858,(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨Z1051,(R (R Z5365 u26 26) u90 90),Z1051,Z1051⟩,⟨(R Z1950 u46 46),Z6900,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2825,Z7852,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),(R Z4399 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1229 u84 84),(R (R Z5619 u107 107) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2099 57),Z7024,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3071⟩,⟨⟨Z644,Z4836,Z644,Z644⟩,⟨(R Z1579 u27 27),(R Z5791 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2394 126),(R Z7333 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3386⟩,⟨⟨Z783,(R (R Z5195 u26 26) u90 90),Z783,Z783⟩,⟨(R (R Z1759 u106 106) u114 114),Z6329,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2640,(R Z7568 u28 28),Z2640,Z2640⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z807,Z5266,Z807,Z807⟩,⟨Z1819,Z6503,Z1819,Z1819⟩,⟨(R u56 Z2667 56),(R Z7688 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,⟨Z1112,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z6930,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u56 Z2890 56)⟩,⟨⟨Z462,(R (R Z4555 u106 106) u107 107),Z462,Z462⟩,⟨(R u91 Z1377 91),(R Z5667 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u44 Z2247 44),Z7087,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u126 Z3207 126)⟩,⟨⟨Z689,Z4887,Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5852,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),Z7380,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3449⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3754,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z851 65),(R (R (R Z5330 u26 26) u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,Z6633,Z1856,Z1856⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7747 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4199,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5524,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6961 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z4651 u114 114),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z1447,(R Z5696 u114 114),Z1447,Z1447⟩,⟨(R u44 Z2264 44),Z7204,(R u44 Z2264 44),(R u44 Z2264 44)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z716 7),(R (R Z4945 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,(R Z6130 u28 28),Z1658,Z1658⟩,⟨(R Z2501 u108 108),(R Z7446 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5350 u26 26) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u117 Z1914 117),Z6887,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7794,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4283 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z5593,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,(R Z6995 u28 28),Z2074,Z2074⟩,(R u57 Z3019 57)⟩,⟨⟨Z609,(R (R Z4791 u26 26) u90 90),Z609,Z609⟩,⟨(R Z1499 u125 125),(R (R Z5759 u106 106) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z7284,Z2336,Z2336⟩,Z3328⟩,⟨⟨Z758,(R Z5014 u106 106),Z758,Z758⟩,⟨(R u65 Z1704 65),Z6213,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,Z7515,Z2584,Z2584⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z5371 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,Z6911,Z1954,Z1954⟩,(R u56 Z2834 56)⟩,⟨⟨(R u1 Z392 1),(R Z4435 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5625,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z7030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3119⟩,⟨⟨Z650,Z4842,Z650,Z650⟩,⟨Z1583,(R Z5800 u107 107),Z1583,Z1583⟩,⟨Z2407,Z7338,Z2407,Z2407⟩,Z3412⟩,⟨⟨Z788,(R (R Z5200 u26 26) u90 90),Z788,Z788⟩,⟨(R (R Z1764 u106 106) u114 114),Z6342,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2646,(R Z7590 u28 28),Z2646,Z2646⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z5275 u106 106),Z811,Z811⟩,⟨Z1824,Z6527,Z1824,Z1824⟩,⟨(R u56 Z2671 56),(R Z7692 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z294,Z3983,Z294,Z294⟩,⟨Z1119,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1119,Z1119⟩,⟨(R u7 Z1992 7),Z6935,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4564 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u91 Z1386 91),(R Z5673 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 Z2251 44),Z7120,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3211⟩,⟨⟨Z695,(R (R Z4921 u26 26) u90 90),Z695,Z695⟩,⟨Z1634,Z6030,Z1634,Z1634⟩,⟨(R Z2453 u107 107),Z7391,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R (R (R Z5334 u26 26) u90 90) u114 114),Z864,Z864⟩,⟨(R Z1865 u108 108),Z6653,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7752 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4223,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5531,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z6973,Z2030,Z2030⟩,(R u121 Z2955 121)⟩,⟨⟨(R u44 Z553 44),(R Z4691 u114 114),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1469 u30 30),(R Z5710 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2295,(R Z7238 u28 28),Z2295,Z2295⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z723 7),(R (R Z4951 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),Z6146,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2505 u108 108),(R Z7451 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z983 20),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1927,(R Z6891 u28 28),Z1927,Z1927⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7810,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u56 Z1191 56),Z5603,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2080 u120 120),Z7003,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3030 57)⟩,⟨⟨Z626,(R (R Z4797 u26 26) u90 90),Z626,Z626⟩,⟨(R u126 Z1541 126),(R (R Z5768 u106 106) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u125 125),Z7299,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3373⟩,⟨⟨Z771,(R (R Z5023 u107 107) u114 114),Z771,Z771⟩,⟨Z1726,Z6269,Z1726,Z1726⟩,⟨Z2619,(R Z7524 u28 28),Z2619,Z2619⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R (R (R Z5375 u26 26) u90 90) u106 106),Z1076,Z1076⟩,⟨Z1960,Z6917,Z1960,Z1960⟩,(R u117 Z2864 117)⟩,⟨⟨(R u65 Z415 65),Z4467,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5638 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2191 44),Z7048,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z654,(R Z4853 u114 114),Z654,Z654⟩,⟨Z1588,(R Z5810 u107 107),Z1588,Z1588⟩,⟨Z2422,Z7347,Z2422,Z2422⟩,Z3420⟩,⟨⟨Z795,(R (R Z5206 u26 26) u90 90),Z795,Z795⟩,⟨Z1789,(R Z6362 u28 28),Z1789,Z1789⟩,⟨Z2655,(R Z7595 u28 28),Z2655,Z2655⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),Z5285,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u44 Z1832 44),(R Z6557 u28 28),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2678 56),Z7730,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4059 u26 26) u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1125,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1125,Z1125⟩,⟨(R u7 Z1997 7),Z6940,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2938 57)⟩,⟨⟨Z493,(R Z4596 u107 107),Z493,Z493⟩,⟨(R u91 Z1391 91),Z5680,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2255 44),(R Z7135 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R Z3234 u64 64)⟩,⟨⟨Z702,Z4935,Z702,Z702⟩,⟨Z1643,Z6058,Z1643,Z1643⟩,⟨Z2463,(R Z7413 u28 28),Z2463,Z2463⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3776,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5340 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),Z6682,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2755 117),(R Z7758 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4251,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5550 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2049 56),Z6979,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u68 Z577 68),Z4782,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R Z5732 u114 114),Z1476,Z1476⟩,⟨(R Z2319 u46 46),Z7246,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z739 71),(R Z4985 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z6162,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7486,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3530⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z3832,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1023,(R (R Z5358 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1943,Z6895,Z1943,Z1943⟩,⟨(R u62 Z2792 62),Z7825,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4376,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5615 u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u57 Z2086 57),Z7017,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z632,Z4827,Z632,Z632⟩,⟨Z1557,(R (R Z5777 u106 106) u114 114),Z1557,Z1557⟩,⟨(R u126 Z2382 126),Z7320,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3380⟩,⟨⟨Z779,Z5031,Z779,Z779⟩,⟨Z1736,(R Z6310 u28 28),Z1736,Z1736⟩,⟨Z2630,Z7541,Z2630,Z2630⟩,Z3620⟩⟩,⟨⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z1088,(R (R (R Z5381 u26 26) u90 90) u106 106),Z1088,Z1088⟩,⟨Z1971,Z6921,Z1971,Z1971⟩,Z2869⟩,⟨⟨(R u65 Z424 65),Z4483,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5655,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2198 44),Z7061,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4862 u106 106) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u91 Z1592 91),Z5821,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2429,(R Z7357 u28 28),Z2429,Z2429⟩,Z3427⟩,⟨⟨Z799,Z5239,Z799,Z799⟩,⟨Z1794,(R Z6409 u28 28),Z1794,Z1794⟩,⟨Z2659,Z7631,Z2659,Z2659⟩,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28717 ok28717)
