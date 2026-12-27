import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s12676 : Store4 := (node (node (node (node (node (lf 548869) (lf 7896134315035445444742) (lf 2056429) (lf 125358687682646)) (node (lf 1220629) (lf 990909030104334484) (lf 131950724382760) (lf 8855401042256591503444)) (node (lf 11476967587) (lf 123709890961569) (lf 1008922875233206300) (lf 138003206029400)) (node (lf 12416606373) (lf 1941733) (lf 12215222316) (lf 8560172049193664806954))) (node (node (lf 1409359877) (lf 5973286921) (lf 3178761) (lf 954873085050912840)) (node (lf 14429905047) (lf 66526426882133) (lf 12886007910) (lf 1080980466318491732)) (node (lf 1324114368224616482) (lf 1062977070778040516) (lf 123155772162076) (lf 1130522266879852612)) (node (lf 1515703) (lf 13577312605488510992432) (lf 9150485875051465343020) (lf 8560262136579375169606))) (node (node (lf 145140366778372) (lf 120959836651660) (lf 3391845) (lf 119859653165146)) (node (lf 14563942537) (lf 136904298930377) (lf 105563585576988) (lf 119853881802842)) (node (lf 95668988559498) (lf 66527500754985) (lf 15301640232) (lf 7305793433487435923464)) (node (lf 5033746499) (lf 1859795) (lf 8855464070661142249516) (lf 5033746499))) (node (node (lf 1695883) (lf 14430150867) (lf 3473785) (lf 123158724952136)) (node (lf 88521223348365) (lf 14832853205) (lf 125354795368476) (lf 1117024657037197414)) (node (lf 16040452267) (lf 136355549880548) (lf 123159530078248) (lf 1044953870872936536)) (node (lf 14295834821) (lf 2039929) (lf 123158725574728) (lf 14295834821)))) (node (node (node (lf 1597573) (lf 963883583311200390) (lf 1941725) (lf 136354072559706)) (node (lf 10537312403) (lf 122610110881943) (lf 109963377696840) (lf 981901274113589332)) (node (lf 15235113123) (lf 1153045214564909216) (lf 9150539909450900865052) (lf 137999716401188)) (node (lf 12349489300) (lf 7584211051) (lf 119858310889516) (lf 891820490707484740))) (node (node (lf 11074084997) (lf 128106595131529) (lf 3162407) (lf 1026930679088971848)) (node (lf 10134659209) (lf 14564384981) (lf 123158725189704) (lf 8855419057754612645974)) (node (lf 100066766635142) (lf 57731273252903) (lf 8855464061865049227292) (lf 87970997665800)) (node (lf 16711622839) (lf 1153054011731837160) (lf 954857686116761644) (lf 16711622839))) (node (node (lf 1155211) (lf 129757137633420) (lf 3424615) (lf 136354475802744)) (node (lf 972865490509791368) (lf 9150593986187843240136) (lf 123155771621404) (lf 125359358787684)) (node (lf 97318390292645) (lf 62129454227497) (lf 15033958440) (lf 8560181037701221892104)) (node (lf 15235326147) (lf 991349) (lf 13423263816) (lf 15235326147))) (node (node (lf 927837190414745734) (lf 14698602707) (lf 3441021) (lf 9150611991234194735176)) (node (lf 990879889489035404) (lf 1843421) (lf 954868684588482588) (lf 138001058430984)) (node (lf 132503030849709) (lf 61030076604459) (lf 123159932780584) (lf 118759605092440)) (node (lf 125907571875973) (lf 1693419988130267224) (lf 15033876586) (lf 125907571875973)))) (node (node (node (lf 1204363) (lf 7047028807) (lf 17249018081) (lf 16107962480)) (node (lf 14295474325) (lf 9076798002144061571270) (lf 15301959780) (lf 123159530225748)) (node (lf 125905692565667) (lf 7181492323) (lf 963856089278496796) (lf 16845832346)) (node (lf 135801968320663) (lf 16108085422) (lf 11543593004) (lf 1044943977549987910))) (node (node (lf 13221601413) (lf 8560262138234951729288) (lf 3293511) (lf 123159530963028)) (node (lf 14563942551) (lf 136903762043081) (lf 123159664746582) (lf 1117015867252473942)) (node (lf 26940786663433) (lf 62129454243941) (lf 1116987273641295912) (lf 828752500516749320)) (node (lf 16711688377) (lf 1153054011597586608) (lf 981879283881033772) (lf 16711688377))) (node (node (lf 1206988891270258692) (lf 14966972615) (lf 3441009) (lf 136352327729258)) (node (lf 972878685320413320) (lf 122610245001371) (lf 8043555121041219354652) (lf 131956428636266)) (node (lf 1062946280693907620) (lf 66528037642313) (lf 954873077803057192) (lf 828753600833699860)) (node (lf 14161633475) (lf 991351) (lf 116561118937172) (lf 14161633475))) (node (node (lf 10805715081) (lf 14698569875) (lf 3408255) (lf 1080973869248757832)) (node (lf 123708011454621) (lf 1810589) (lf 1026926278626541596) (lf 137999045197836)) (node (lf 132504104607889) (lf 7315742821) (lf 15033221160) (lf 828753601907441700)) (node (lf 125908377182341) (lf 1153058410315055288) (lf 14631305306) (lf 125908377182341)))) (node (node (node (lf 1597587) (lf 5973286981) (lf 17248821441) (lf 16107044966)) (node (lf 10537312389) (lf 9076798002144061472918) (lf 109964048785480) (lf 1026937270118940756)) (node (lf 125905692565637) (lf 107598678076773038304280644) (lf 8855419025868775440412) (lf 138003206062168)) (node (lf 9076626847213796245654) (lf 1974385) (lf 1026926279700283436) (lf 8560181070686570725444))) (node (node (lf 1122439) (lf 14698504387) (lf 3391829) (lf 1117009268706312276)) (node (lf 12416360585) (lf 15101272277) (lf 131950724382822) (lf 1080987070501879898)) (node (lf 57727649128457) (lf 66528037642343) (lf 12214681640) (lf 882806691161735176)) (node (lf 140750441873584) (lf 2023603) (lf 123156845903916) (lf 140750441873584))) (node (node (lf 1187975) (lf 22549495880) (lf 3375481) (lf 1008923977697640520)) (node (lf 981870491076804746) (lf 6241869909) (lf 12886179868) (lf 1117018059967348836)) (node (lf 11879702699) (lf 136905372803301) (lf 109958276907048) (lf 101166211055654)) (node (lf 125907571876035) (lf 974935) (lf 125357211959396) (lf 125907571876035))) (node (node (lf 10403094675) (lf 121510330671253) (lf 12886040616) (lf 1008923978502946900)) (node (lf 1008911880453062800) (lf 123160269340878) (lf 1008916278163341340) (lf 138000119021610)) (node (lf 1466531) (lf 7315693613) (lf 1080989262411497512) (lf 891813892429758502)) (node (lf 1468220762355195970) (lf 893021) (lf 16644571256) (lf 1468220762355195970))))) (node (node (node (node (lf 548899) (lf 927851487757353094) (lf 2056413) (lf 125358956118106)) (node (lf 10537312403) (lf 990910679573102740) (lf 136348770959400) (lf 1008926177526235220)) (node (lf 12013838499) (lf 1153045214564942040) (lf 8412670146501176623132) (lf 16846143638)) (node (lf 12013838485) (lf 15906676909) (lf 105565331488812) (lf 1044936280431722544))) (node (node (lf 4630585349) (lf 7047028745) (lf 3227913) (lf 963880284305670216)) (node (lf 118209782145171) (lf 66526426882121) (lf 131954281341040) (lf 1080980466318524500)) (node (lf 161635054706722) (lf 1062977070778040484) (lf 1080987066341130268) (lf 1130514570432561222)) (node (lf 16711622839) (lf 141303419363561) (lf 8043735273822407524396) (lf 8781695132953935151192))) (node (node (lf 1188989886728839172) (lf 129755929673868) (lf 3424613) (lf 1080983770222166106)) (node (lf 14564139169) (lf 15101272265) (lf 900805692213231644) (lf 1080983764853375066)) (node (lf 1417261) (lf 57731273269289) (lf 835624) (lf 7969876220142187741192)) (node (lf 13356277955) (lf 1859763) (lf 1116987273641771052) (lf 13356277955))) (node (node (lf 1433735) (lf 14698586323) (lf 3187075) (lf 1117015866312949832)) (node (lf 720662262378037388) (lf 1810651) (lf 10469818396) (lf 1117024657037197418)) (node (lf 16040452263) (lf 131957033566408) (lf 116555078336552) (lf 1071975468637208664)) (node (lf 15369576645) (lf 13872496543863466164312) (lf 123159933534298) (lf 15369576645)))) (node (node (node (lf 1204359) (lf 4899528773) (lf 140754267504860) (lf 15302656100)) (node (lf 117108525670547) (lf 119311441649815) (lf 14630871130) (lf 8855419056655101018196)) (node (lf 1351717) (lf 1153045214430691488) (lf 8043744272225569259548) (lf 137999850618918)) (node (lf 101167016476820) (lf 7584211047) (lf 15033794604) (lf 972885284000301124))) (node (node (lf 13221568645) (lf 1044953874296258756) (lf 3309863) (lf 1117002671636545608)) (node (lf 12416376981) (lf 123709622509769) (lf 109960223342664) (lf 1026943874704900182)) (node (lf 26940786663461) (lf 61029808136231) (lf 900814488306286632) (lf 101165137199112)) (node (lf 1581241) (lf 1085498367919587504) (lf 1008923975818592300) (lf 1581241))) (node (node (lf 1269899) (lf 13893198023) (lf 3391851) (lf 125357211304036)) (node (lf 972878685320429716) (lf 1794139) (lf 94568469331996) (lf 125359358820452)) (node (lf 97318390292621) (lf 66527500738633) (lf 125357211287592) (lf 8560199052099731406856)) (node (lf 13624729795) (lf 958565) (lf 14631223386) (lf 13624729795))) (node (node (lf 9731940489) (lf 14430134467) (lf 3473789) (lf 109958277152840)) (node (lf 10805813393) (lf 15101304989) (lf 963875883843239964) (lf 1130514566271811592)) (node (lf 132504104607919) (lf 13355938164705535475786) (lf 1080983764853276712) (lf 127555698114664)) (node (lf 15369674949) (lf 136905775456473) (lf 131953610063974) (lf 15369674949)))) (node (node (node (lf 1335435) (lf 4899528713) (lf 17249018049) (lf 16644833400)) (node (lf 1220741) (lf 8191327264458147414166) (lf 1138790) (lf 123159530258516)) (node (lf 15369281699) (lf 15369789635) (lf 1008926173768138780) (lf 138001863884868)) (node (lf 828762948696850582) (lf 131957436039342) (lf 131952938975276) (lf 1044953873154637912))) (node (node (lf 11074183301) (lf 1044953874296242312) (lf 3178833) (lf 1026937276158738516)) (node (lf 12416376969) (lf 14564384969) (lf 119856096428122) (lf 1026943874973335642)) (node (lf 57727649128487) (lf 66527500755045) (lf 12886392872) (lf 828753600028393480)) (node (lf 4094009373) (lf 2056439) (lf 8855419034664868462636) (lf 4094009373))) (node (node (lf 10537246853) (lf 16040714439) (lf 3457393) (lf 8043735289215570313288)) (node (lf 120407060603027) (lf 9224371956933029675210) (lf 1008900885000323100) (lf 136354475212906)) (node (lf 1062946280693907596) (lf 66528037642281) (lf 123158724673576) (lf 8560262109091584475156)) (node (lf 1613893) (lf 8121147495) (lf 117660630564950) (lf 1613893))) (node (node (lf 11879456905) (lf 51133264076869) (lf 3441023) (lf 1117002666804592712)) (node (lf 12953329809) (lf 123710025195735) (lf 105563586117660) (lf 137998776827924)) (node (lf 864788446912544912) (lf 7315742765) (lf 131956428636200) (lf 1044936279626416164)) (node (lf 8412670170696942895236) (lf 1121531562716496056) (lf 1835200) (lf 8412670170696942895236)))) (node (node (node (lf 1597603) (lf 7047028805) (lf 3187075) (lf 16643981414)) (node (lf 14295474325) (lf 9076798001593970114710) (lf 116561118552148) (lf 1026937270387376212)) (node (lf 15369281669) (lf 107598678076773038304280612) (lf 9150566931048665137180) (lf 16846143642)) (node (lf 1107986675685179542) (lf 7584211049) (lf 105564659859500) (lf 8560199085085080240196))) (node (node (lf 1237127) (lf 981897982089117834) (lf 3391835) (lf 1026938375670366294)) (node (lf 14563844233) (lf 136903762026697) (lf 136348770959462) (lf 1117015867520909402)) (node (lf 1400875) (lf 62129454243913) (lf 131953610063912) (lf 891813890416492552)) (node (lf 140750441873568) (lf 2056419) (lf 1080987067414872108) (lf 140750441873568))) (node (node (lf 1433745) (lf 5839167571) (lf 3408249) (lf 981894677043822664)) (node (lf 119857170497674) (lf 6241869853) (lf 116558702215196) (lf 1080989262411546724)) (node (lf 11879702695) (lf 132506789388489) (lf 1080973869248479272) (lf 108864000409670)) (node (lf 14295802051) (lf 16712130775) (lf 12886392934) (lf 14295802051))) (node (node (lf 10403111059) (lf 990910679573217476) (lf 109960491499560) (lf 8412679184486756958292)) (node (lf 2617548835) (lf 122610177982670) (lf 900805694226759708) (lf 138000521674800)) (node (lf 1466515) (lf 16175177957) (lf 1117018059967332392) (lf 972878685722574886)) (node (lf 1468229558448218178) (lf 761917) (lf 119860995244116) (lf 1468229558448218178))))) (node (node (node (node (lf 1138821) (lf 963880284776317062) (lf 2105581) (lf 14630600794)) (node (lf 1220755) (lf 1761367) (lf 900814492534374444) (lf 8412697198885266473044)) (node (lf 15235063971) (lf 1013431976714764448) (lf 954848890023739420) (lf 138004682424430)) (node (lf 12416491669) (lf 1941677) (lf 900819992575541292) (lf 8560262124484747264048))) (node (node (lf 9463472261) (lf 119310502125765) (lf 3326217) (lf 981894682815184968)) (node (lf 963870385950048390) (lf 66526426865737) (lf 131954281373808) (lf 8412697199984778100822)) (node (lf 819750800901554310) (lf 1062975421309026468) (lf 1117015863360159772) (lf 1130534361642156102)) (node (lf 12953526455) (lf 141303419363505) (lf 1008922876306948140) (lf 12953526455))) (node (node (lf 145140367032329) (lf 129757137682572) (lf 3457381) (lf 1117012567241195610)) (node (lf 14564139145) (lf 16711950553) (lf 954848888546983964) (lf 1080983764853407834)) (node (lf 26941055131685) (lf 66528037642341) (lf 116561118134312) (lf 8560172030501967134728)) (node (lf 13624713411) (lf 1728691) (lf 1080958476085968940) (lf 13624713411))) (node (node (lf 1695879) (lf 14295916739) (lf 3391869) (lf 1026930673049174088)) (node (lf 990879889489084564) (lf 14832853149) (lf 10469851164) (lf 137998776729608)) (node (lf 1450033) (lf 136355080077512) (lf 1080980466318344232) (lf 1071984264730230888)) (node (lf 125908377215173) (lf 1693419988264583272) (lf 1026940574022533210) (lf 125908377215173)))) (node (node (node (lf 1335431) (lf 40136939708425) (lf 25636552814) (lf 1835110)) (node (lf 14295408787) (lf 122609976631495) (lf 1835143) (lf 9150566961834990714964)) (node (lf 55528357437477) (lf 6913040483) (lf 1008923974744850460) (lf 138000119054378)) (node (lf 11946721428) (lf 7449960551) (lf 125355869110316) (lf 1044942878038360132))) (node (node (lf 10000375941) (lf 972888033719779464) (lf 3350935) (lf 963886881375436884)) (node (lf 14563860629) (lf 136904298930391) (lf 1117002667811340360) (lf 123159664476246)) (node (lf 22542605918217) (lf 108203214782563847118798886) (lf 981879282806915112) (lf 891795198718820360)) (node (lf 16711688377) (lf 1153054011731837104) (lf 1008926174841880620) (lf 16711688377))) (node (node (lf 1400971) (lf 14966972619) (lf 3457387) (lf 125357211336804)) (node (lf 972878684649324680) (lf 190221686366290) (lf 864785696924467228) (lf 15033253990)) (node (lf 95119232770189) (lf 66527500738601) (lf 12885737512) (lf 8560262102494514708488)) (node (lf 14161600707) (lf 958549) (lf 1835190) (lf 14161600707))) (node (node (lf 10805715085) (lf 14430134419) (lf 3359103) (lf 1080973869248725064)) (node (lf 12953329821) (lf 1810645) (lf 981890282352754716) (lf 138003608567816)) (node (lf 132504104607917) (lf 13355938164705535475754) (lf 1117012562409111592) (lf 130854232997998)) (node (lf 14295801989) (lf 1153058410315186392) (lf 13423345736) (lf 14295801989)))) (node (node (node (lf 1597579) (lf 48933166964745) (lf 17248952545) (lf 15301689444)) (node (lf 14295408773) (lf 9076798002144061571222) (lf 1138794) (lf 1080987070099226708)) (node (lf 11611185285) (lf 15369789603) (lf 8412697168098940895260) (lf 138001998102598)) (node (lf 1107986675685277862) (lf 131957436039342) (lf 954868685662224428) (lf 1071975470918910040))) (node (node (lf 13221666949) (lf 1663051) (lf 3244369) (lf 116561118281812)) (node (lf 10805747849) (lf 16711885015) (lf 125353654534244) (lf 123159932878938)) (node (lf 57727112241161) (lf 57731273498697) (lf 119858981978152) (lf 8560054936911655288840)) (node (lf 141300197630113) (lf 2023651) (lf 9150566939844758159404) (lf 141300197630113))) (node (node (lf 11611119757) (lf 16040845519) (lf 3482023) (lf 1008922878185996360)) (node (lf 85772310036618) (lf 9224362949183415074970) (lf 8412490002516081475612) (lf 1117024664016584816)) (node (lf 1062944631225090188) (lf 62129453998121) (lf 1026930672914726952) (lf 12349341846)) (node (lf 13490495683) (lf 8121147479) (lf 119859653820506) (lf 13490495683))) (node (node (lf 11879587985) (lf 102762974726248130400632900) (lf 3473791) (lf 9150666034429723279432)) (node (lf 15100813457) (lf 123160269373654) (lf 7822320292945868685340) (lf 16845586582)) (node (lf 1080961229026328720) (lf 7584194661) (lf 136354475212840) (lf 828759099599880230)) (node (lf 1630279) (lf 1153058409375531192) (lf 1572966) (lf 1630279)))) (node (node (node (lf 7158066364012550996100) (lf 4899512329) (lf 3318163) (lf 16107044970)) (node (lf 12282159251) (lf 1777753) (lf 117660630179926) (lf 8855464092651374805076)) (node (lf 1026915284114751620) (lf 125909316706469) (lf 1026943870812586012) (lf 138004682457198)) (node (lf 1107986125593821334) (lf 7584210993) (lf 1080969475228827692) (lf 8560262135479863541828))) (node (node (lf 1368199) (lf 13624713357) (lf 3318163) (lf 117660629942358)) (node (lf 14564139157) (lf 14564368585) (lf 1117024658312331376) (lf 1026940568922259546)) (node (lf 95669055742090) (lf 62129454243881) (lf 14630469672) (lf 972878683709308936)) (node (lf 1153027619828400288) (lf 2056403) (lf 1117015864433901612) (lf 1153027619828400288))) (node (node (lf 1695889) (lf 6107603027) (lf 3424633) (lf 1026943873765376072)) (node (lf 1286173) (lf 6241820701) (lf 119857237147676) (lf 9150666049822886068324)) (node (lf 16040468655) (lf 136904835899593) (lf 1117002666804314152) (lf 118759605059672)) (node (lf 15369543875) (lf 16712130743) (lf 12886392938) (lf 15369543875))) (node (node (lf 12013756563) (lf 990910679573217428) (lf 125353654517800) (lf 963886875335639124)) (node (lf 2886000675) (lf 123710025212065) (lf 900805694495195164) (lf 138001998069830)) (node (lf 12282388643) (lf 1974509) (lf 131948912361512) (lf 122058140074022)) (node (lf 1468229559387742274) (lf 1711431637323710524) (lf 15034122324) (lf 1468229559387742274))))) (node (node (node (node (lf 1204357) (lf 963883583378350214) (lf 2105565) (lf 131956025983066)) (node (lf 14295408787) (lf 122610110881991) (lf 1491083) (lf 981901273845153876)) (node (lf 11476983971) (lf 1153045214564941984) (lf 8855392004271011168284) (lf 16845635738)) (node (lf 12349489316) (lf 1957999) (lf 12886310956) (lf 8781623053369664536624))) (node (node (lf 10000343173) (lf 119310502109321) (lf 3244301) (lf 123158725656648)) (node (lf 10805764245) (lf 119311441764553) (lf 136352327852152) (lf 981902373625217110)) (node (lf 95668720124038) (lf 1062977070777794724) (lf 1026906484061798428) (lf 127558247948392)) (node (lf 136902151184567) (lf 141303419314353) (lf 8412670155297269645356) (lf 136902151184567))) (node (node (lf 900799099506311300) (lf 1062970471896088716) (lf 3359079) (lf 15033958506)) (node (lf 828750302433935496) (lf 16711885001) (lf 981870486713860124) (lf 9150666044325327929434)) (node (lf 26941055131661) (lf 62129454227529) (lf 119859653066792) (lf 7969885227341442498568)) (node (lf 14161584323) (lf 1126035161941164210) (lf 1573046) (lf 14161584323))) (node (node (lf 1695919) (lf 14295916691) (lf 3416479) (lf 8855464086054305038408)) (node (lf 990878240020267148) (lf 15101305045) (lf 131951865233436) (lf 137999045165064)) (node (lf 62125695672361) (lf 136355549880520) (lf 123159664312360) (lf 12349341850)) (node (lf 117111478853765) (lf 1693419988264583256) (lf 1117012566570106970) (lf 117111478853765)))) (node (node (node (lf 1597575) (lf 5973286983) (lf 17249018097) (lf 1835114)) (node (lf 1286293) (lf 122609976533143) (lf 1835147) (lf 1026943874570682452)) (node (lf 11611185315) (lf 7181475939) (lf 8412679153700431380508) (lf 138000521707568)) (node (lf 12349374612) (lf 16108085454) (lf 11543560236) (lf 972886383511928902))) (node (node (lf 11074117765) (lf 1044945627757707400) (lf 3162439) (lf 981901279884951636)) (node (lf 10805764233) (lf 15101272279) (lf 123159530528852) (lf 1080987070233444438)) (node (lf 57727112241189) (lf 1908841) (lf 94564845453352) (lf 972859992011636744)) (node (lf 2039993) (lf 1153054011731804336) (lf 981879283612598316) (lf 2039993))) (node (node (lf 1663115) (lf 16040714443) (lf 3408241) (lf 131954281152618)) (node (lf 972878685320429704) (lf 122610245066955) (lf 7822194192156302082076) (lf 131956428636262)) (node (lf 97318390243469) (lf 57731139051561) (lf 131954281152552) (lf 8781695088973470040072)) (node (lf 15235342531) (lf 2023543) (lf 16107618416) (lf 15235342531))) (node (node (lf 11879456909) (lf 14698569923) (lf 3383707) (lf 1117002666804559944)) (node (lf 15100813469) (lf 14832803997) (lf 123158188490780) (lf 137998776762380)) (node (lf 132503030833297) (lf 7584194667) (lf 125359358771240) (lf 101166211137574)) (node (lf 15369543813) (lf 1153058410315186360) (lf 14228652116) (lf 15369543813)))) (node (node (node (lf 1335443) (lf 57729259986953) (lf 17248952513) (lf 868454)) (node (lf 1745045) (lf 9076770979996205891734) (lf 16644137080) (lf 1117015867118256212)) (node (lf 15369347237) (lf 1876069) (lf 981870487788011548) (lf 138002266538058)) (node (lf 1107986675685277846) (lf 16040706222) (lf 981890283426496556) (lf 7969885260326791331908))) (node (node (lf 13221798021) (lf 13893198019) (lf 3342673) (lf 116561118314580)) (node (lf 14563942549) (lf 123709622493385) (lf 1080989264223535204) (lf 123159932911706)) (node (lf 57727112224777) (lf 57731273498665) (lf 12214648872) (lf 828759097586614280)) (node (lf 106115221553312) (lf 2023635) (lf 1026943871886327852) (lf 106115221553312))) (node (node (lf 6346382602072256233604) (lf 2752584) (lf 3252619) (lf 954873079011115080)) (node (lf 119857237680266) (lf 1810525) (lf 12215091228) (lf 1080989262411513956)) (node (lf 1062946280693858444) (lf 66527500509225) (lf 109958008471592) (lf 108862389796934)) (node (lf 117111478853827) (lf 974951) (lf 15033958582) (lf 117111478853827))) (node (node (lf 10134659219) (lf 102762974726248130400632852) (lf 12886007848) (lf 8043744303011894837332)) (node (lf 15101075617) (lf 123160269373646) (lf 8043681221830785957916) (lf 16845635734)) (node (lf 1499315) (lf 7584194605) (lf 125351171489832) (lf 882806693175001126)) (node (lf 56630687899719) (lf 2056411) (lf 1572970) (lf 56630687899719)))) (node (node (node (lf 872488965) (lf 7047159881) (lf 3482023) (lf 16643981418)) (node (lf 14429642899) (lf 48934106603593) (lf 125357211574372) (lf 116555346919508)) (node (lf 1368103) (lf 128108474179749) (lf 123155772129308) (lf 1130512369530224682)) (node (lf 12953526455) (lf 7584161841) (lf 1116998272247857196) (lf 8781695121958818873412))) (node (node (lf 1630343) (lf 129757137682628) (lf 3375461) (lf 123159933616218)) (node (lf 12416458889) (lf 16711885013) (lf 10469310492) (lf 8855464095949909688410)) (node (lf 94569476931722) (lf 66527500755017) (lf 1835048) (lf 1044936277747367944)) (node (lf 1597507) (lf 2056371) (lf 1026915280154820652) (lf 1597507))) (node (node (lf 1433739) (lf 6107619411) (lf 3449251) (lf 123158724919368)) (node (lf 88521223397517) (lf 15101305051) (lf 15033663516) (lf 136347495776358)) (node (lf 11745452199) (lf 136905372803273) (lf 981901273039798312) (lf 972886381230227526)) (node (lf 125908377182403) (lf 16577650871) (lf 131954281726064) (lf 125908377182403))) (node (node (lf 7748434236364146507923) (lf 972894631594852500) (lf 9328967720) (lf 963886875604074580)) (node (lf 11208532131) (lf 123710025179297) (lf 7896161312436369653788) (lf 138002266505290)) (node (lf 12282388627) (lf 16175177901) (lf 136347495743528) (lf 1044936279760633894)) (node (lf 118211393151171) (lf 2105595) (lf 14227947604) (lf 118211393151171))))))
set_option maxRecDepth 524288 in
private def p12676 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x80e110820284eb0f3413b425987920f9211dc3c907d1089e1e68274841b0f2c18c420987960c6a103c45f0891081622f844283eb119c0fa420188aa11320fec455088907ee237844683f310b421b41f588ca0ff20e0c46b07f906fe23483fc824b00f40924163881e1f4a094c03d02510506026814082c30fdc16a414787ee0b4a052c03b0149015e0248056808f00e402340d58096035209fc03f040904f601f8206824f00fc1004123846a000a090c1cb0f81041e01487b48003000437640df80021baa06ec0010dcd036e01f8208808b0bdc17c826905a9001e05481888007011400180df01f60114003803901be1fb4025840307ee100406b80db00f203a4065806b01b9037e02280df017e03f63f680010dc9037e02287ed0ded000e06f800281f700043744007804e012c20183f7000d03760238227047d036601e812680a303fc08e40458e0e1c4400080bf0dcd010e01c8029008d002e161830a800710042018244800300041fb80030f92002c0218703049a0bec4058045050a06fc0e287ed05121c3c38a871d041a07e421784630866084c12c4043849e058a005c3f700061f240008703049a0bec4058045050a06fc0e287ed05121c4c38787150e16083401181310fe2010a001c00307ee002c3f680d70e061bf437b82510851002e38a870303f61bd2001c00b01b2000c08384350fda048a001c1f50016000400187ed027a0112001c3ff08021c74385832b075a000a005c00b0fe600041fb80fb00961fb406b80db01ba01e41cb81610e06011437d86f30df21bdc17d82870042037c38086ef028e088402840fb87ee1c5438182fb051e1bd2005c7f303ea002c3f6804587ee0ecc1de87030dee0bec17b82ff052d002e3f9871702c60704000870f07ee1c2c098870305f6002c38c82890de9002e1fb82fb050a08540fc842f08c610840224001901e100c1fb8401000203ec083815b001610d4027823b10021c8207dc00107ee03ec07e804f0f9208ec38a801901b503f607d880f0002036407e87ed00160564382812106d21bfa090c7ed0df103f638a8435007e01340ac88030e3503ee407800107ee1c0c17d828501f608d4027823b003600640df87eb0e3a1c2c20e81fd086210f4215829b01fa1c3207dc00107ee1c0c17d828505ee07d440783b3077a03ec3f682af052d03ee38e870b0e2e10d419581c1027e07f4384843101f604b421e842b0241002e20183f700150006000870300ce019403080d90e4a200c126871f06d21c8a000c80f000204f6033806107ee036c00b81410fda0364381824d02471c1437f83690df1000606c871d0002041c09140018e3a084c06c870b06560004091c123049a1c6a000c13f027a1c24378812d0001203e0ae83970fe70954381400b8096035c06d800b00f201a4037807501d11fc60fc87f108411c7e1fb87150e3e1fcc06d47038e061fb438d480d8092013c122480b87ee2026027823a8007000c30c4721807a056c034420d842a08343904807843a095a392c25104aa1c9212cc39d04b12016238840c9007100c1fb83ff04a20bec17b8069050e01d4185416382c60e5a09ec159027920060e2806f04911ffe1278396886b0364091871c8847108c21a47fd83ba0c923fcc1a1032d17de0ae8396827f040409f413d8092052c09e442782ba0ea2083c04d020d05260378172827f01340a4813e80a301440208423084d106e1e487f8853705640a040d981b20a6c0d087ed077e0ecc0cb429b81b20684388414f809201bc0a7841a82bf03dc1854107820e057c0a0412582b60492148c29b01620a4206cc5f70ffa03dc2f44007800e009407480d88ffb17dc1ff87ee8ff7029c0dd47f987a20f9221dc4670875117622f845c8873119c21c47f7811e06223f7c1ab0375115e19987ae81c306f4036c06d01c1048e38683690e2d007e035801e81fb03f419581228847115c211442981de0bda20ec3f70e161c5c19587c90e29106e017805683f709443f7401f8092009402b40038712185a000c01f0002010c09084210006106c21781fa800310a4215841b083a1084218800100851fd612682fa8fdf0fdc3f747f3802e05023f7c28f05f51fb602587ee800300040fd40e1809203843f640df81be035a3f8c463085d035e1fb804b01ad1efe02787be8897119c22547ef87ee01ec06d47ed805a015a229c1a307dd107e20f84528fd70fdc3f4c04b01b51f9e12882fa8fcb07843f1c2ed04f503ae07580e88fc305dc0c447df87ba068c1f847dd87ba104c0d383f08207040c00e47db835e0622154c26105520bbc048827c8fb306ac04b818887cf0f241f342b587b60ad43ebc413035a0fc23eac07502e51f4e1af83ec8fa303c418547cf87761ec23e6c2ed070207ac11f47cb8642102413d47c9809e092c0e5823a8f8f080c10887468f8b10441fa4203843e083c3a44105807e080a081c103020a0f1a3e1c03f0496080a3e0c03f049608023dfc24d04751ef617482448f77104c1fa47b985d209223dbc2c107e91ed601c8073008d08a601c8229008d043e042810f00390a660ae839485270a641db82928f67046c089801c8f630bc420547af87920f9418d87ad88b6110623384408f570e14174840a8f531164236c46f08d91e9e20881a9058a0fc2357c69505421aba3d2c26504ce00721f1c3c907c5) (q (ReplayFast.packedGroup 6 0xbee02e82fa8553197415486aa8cbb0a8c412865c904f076c14047ad80360472385c3450b831be441343f5861e0dc41fa425d86e209721fac34d07e916a61be824887e70ccc1a6857087c70de41b885a884bb0f8c3d6870a80a70264029825c85630ac41f945bf8b7e0dbc1b983710b8120be187836c904b0784412482d839a036a17cc05d05f120ae047818c84d709ac3d9465986ee0ce41c58658900b06ac3fb47f182ce0e82358c26b078d19e611a81d3047d06c616381b10f75108e06184228caf07d4402444786f6111a2b1c37b064d0676050819c8aa3158c19f83410aa1158e32b83570ac5198e178838100a61fc232cc1670db5108633186590841198e33c86970546195232cc2a1054a1962210c663053e1ac20bac3c9084105660ac806f02e90cae025832a9053019c02e8174904f0e243e245b3904e1b141b985b2904f0dbc1bb85b0904b0bbc04882bd0505118e1bd846290470dbc1b985ba8db71bd420d45c5803e08ba2dfc5c506ee0dd42df45c58db60de42e2402d805a015a410c02d103f01bc02b481b86e2206a40ec24f0755204e1bd88128d071a0c16d85008def0dc437b820c8f5f0de40fa451385ba0b64289440d871a0f5c20643f5821a1eba1afc40f06be0fd240dc3730b311ffe21387fe9033093c1d4481785d20c0a40ac1730755115e18683d308ad10b6193832303de10b2213c427076117de2fb83b082c70b040b14813881e0d641d4481185421aaa188c311071a0daa286c2a10a19203e15086ac90070174404475b86ae0cfc2bb44ad85461ab2255c1230959126609184988213048c255410182120404191472f86720cb437cc72f08e50cb61eb838b081904ae37c83a102560cb2367c389071a1b3a13bc26d078d080e13b82028dff1bfc39e407780ee033a306c6110df21832006c00d00c60502338c75b0ce120060f787f382320c923f8c1ef04911fb60fa845b08351ede0d281928e1b0f443d741fb866207ea37dc3330df51c06173870c8df30cc437c428788221eda128c4110e0101ae047871c804b0094035412784a20a1c09347e7856e0c0a094c337021a0de437640ff81fe04a203bc07701a11f2e173827c8e570f7c09f4347868e1caa3d4c2130fd51d6e1c583890cd51cb6396833906a6155a396c55d067a19ba13bc72d04ed080e39682030e991cb610987ca8e570d541a8857a8ddf0cc41a383450cdd199e33486670cc90a3614687e6840b08141d043ef87a21bba1c8c40f035e0fba1c7c38f00ce0e420fdc30d0df20e2c0fd47298062015a091c72d0e52084c0914729807600e4395872d0426030c394425d85e203a2113c2d904ba089a3abc40d0f520f9a397c45d08351cae01d80390e56084c396c72d007600fc3ad472d8eae1cbc396475781861d5a3f5c21d04461e623abc03f00761d5a396c039007e00ec396419d87be0672153c41505d20a9a3f2c3210fa70f04140475f84161d12397c03f007608843af4123841e00e4397400f80ca00e4007880b01bf048c06f470985b21c223e7c20b0e711bbe1f186ef08b11cbe01d872e8e8f1d1c10e87968f97088411187a08f8f0c3c1b882088f8b0f4420647c38f121cea3e0c37b06411e26109821d0f11069e1ee81a70e291c961c1840a8e471c541dc8413037602dc3ed472188be061a129c25302090ebe02e805b072d0eae1d58405075d01ae03580468e3f0f7c1e3420d861e083238ec1a10fc11c6e0bd808d031907a60ec81e900391c6615c845488a306e40b283a0840b0814228471789760cf4241471588260fba389c3230786061a381c1ab08261c0a380c2ad0e011c4607b81bc8dd710640d586ea8e1f0bc4122470783ea116c11d404d809201341c187068e1b0adc13d4153809201340b68152884310840df470b861e0822384c25d04e9054e1bf81528e0f045c0aa4481869a0d14240415f8832057a382c10703791c0e07681ba8e030f6c1f841c1883e07020adc15b01b303fc06c407580ea01a237fc21d0f151bf6129813c8df70d2c1a2866c8df30dd4376466786720cfc19986668def1eb412c46f58742107c230407d80fa1fa2379c381064901ee03d80a48de30bc402a80e88ddf11b4206443f87ba10fc2e346ed861a082221fc3dd035e104c37585cc83f70cb40fd843e8dd703dc0dd46e98826102a373c2e704f51b9620783ee80f301e406a446f87721f6a235c3b3081511a613d83c10641119e13187e488cb098c13d4463881e102a22fc3c306491156170826304f9113613182808893045c0c6444786b60c82222c1ab031d110e20a830a887b05dc0c5443783d60c9221ac3df0142065a219c415081510c620c80f1037510be0f287ca885b0c5400e442b882e102a214c31506260072211c0bd01c9108622e83e6844b1064205416185c60582093c1c3044a049a20ec809038a1ee21fec2eb01d10c2616183058612101c18243e980fa03521f2c7bb0f8a03e2114c073005608a21d2c11d02f20622165c2cb05f50cae02480e6839b073c0e683c686370ba411f41b5836a102a18cc177030d0b5620b81ba85a70df41d2840a854f0df42054261854e09843f2407780ee029214dc19b03e5095e2118256851f094c0e181048393078c1c087cf0641071e0e181f2833707240e383c68327064c1dc819a850b072c3e1410f8126043a13bc32f0f8d) (ReplayFast.packedGroup 6 0x97c16641a7890e069c13f8496834f121c0d383ab065e0f741e5840708a50f2e1c0880c87571c5c25e4397823a07f20d3c487034e12d425d827f09720d2423f427f87ba0cbc13f41a7890e0cbc24883370662120c0d383dd04fe129202fc06100be0e5a1d3c38108590a961c482a484df0e04190424185da07ac3e9824082c3006413780d502c10e8e1d182db05b2136a1d1c4dd05ba17ea1c3c38303e21fca181c31502220902155c52105b61ada0b2c2ab05e60c0a03ac0750751032601280c88277059409d42cf821a1f1a0e8c1d1059e20221b5c383064509ee17681eb04f5016602c801c80eb095403a40fd81fa0714001432b87020c9a18ec2ed05050c361e682dd03e9037606e830d0af20ce42bb430d86660d142be40dd86820d341a986d681af035c06e424b88220c2a06dc24b0396036a028c05105ef05dc0cf803303110576208815c85630f6c15842ad82fe0ab400e42ef85ce10543f342ad810a062213fc1a30dc905460bb815084d7025c15e827e8137026c22a420987161bb4220844f08a1047e08f8194840f03b40db4201833e1f820fec19f063104ee18781fd040204ec1044151834210d201ec03d00761eda09dc26b021604ec0a8412b861a0dd4238847308ea1104103841f02550a961a9816706ee1b6a0fdc3d703f505761ed815c84ef0dc41b5426b86e220ba123c5130d05090e1c28800841b0dc41064241870210da0a0c3830281089e170846482e70f743d3416f848610241204023843a008c020416987961eba0aec2ad07d90296052817b031101d60ae8074820317dc1d440e78092013c123405982fa09da018c31303be0c82006c3c3076a065a000c37b0062016408b815702de05cc0f78047022e0dec0ab82f102d2055400681010e1e039c1d3824d00021ec20a0c31502220c8a080c101028105ce1bd815502ae0c940b48315028104261ef86b081170ebc1d640458236011202cc059053a0bc41bd8109013609f41de84330116048c254410980b20a74178825300620dec313841508660fdc20e83028187188415082a50c45022e1bd82f101360cac06180890062022c07440c385020f04084408b83e2176c08980450186022a084c08905020c9413387b28113077c132828080b30bc4018837b04920164255825305e200c41bd8109048a0dec0b98067011104260f781dd05e200c41bd831f048a013c3ba405980620bc402c810904a612640b9837b048906a61d783aa82e70dec40e8088821300c4178837b021205cc18f824682e70cbc129882b02ee0bba084c2f100620dec084831f0491042611a8253065e08ec22d844b06f620ac1e1817902f60c943318173021212140d484a082e7013c11340eb811e03aa02cc2f104a600c41bd806700b20914073c37b04d60226044831303ba0c82044c04f101202243d9842c80b3016403181728113022406980e684d70dec1d3840b10160774124406780ce09aa136c551054a197c1a0855284d701740b9425381da105c3f74227838a00720c2c1ab0e6d00c6018841706f60bc420583bf100903f6405800281bf037c13b826a806300c4012837b0be610cc1dd832501fa061407d40fd81de0bac07e80e483530dcc1884149853a0a4c210414387921c1a06fc1770e3d027e11c823e808b1ecc0bf80de80630dec0228143013e00c420a83b1084e052206fc089031100c60228143013e07ac018802501be01bc0b9806703ba041410185ec81bf027c0f58031004a0eac1c381dd04a6080c31380de80630a740248031008a050c04f81a902260c740e9823d059201ac00182f700de05cc03182f103ba05fc00e87f704da108c1e380d3079e17e41f3845b08720bbc113855085ef027c1d583870e3617e2113c2270c4a0d5c2a341a986f60bdc02c806300ca0e5c40a40df8e3618aa04fc02506f6027c1d3823d01be1ec204fc37b047a027c175841507460eb204fc1eb0c92189c197806b05dd01560e1817e808b00c40e9802500920dec02a804500de05cc178823d03d607740318067020a037c1ff843302fe0bdc3d98089031201ac2cf829d0846034c0d485850a620d5c04f41a9835216f2297c21104461cea1ffc025008a08f406f837b074e1ec213bc3df04ed011611e8044813f0cfc29740458f060dec02a83b1082a101c1ff83ab0062074c0128049090a0bdc18e81eb03ba1ecc129817f008a01ac04f82c90b3f080c2c2409f828e09b404f83c705260f3c14e859f0f7a1684298c5c3068614c23dec3e70aa2116c21c82270b2d167e0d4859e85ef0c8c1e18313062a0634044801c808b011412a80d305ed1e0e18f80550062012424281dd0eeb20ac0bfc17902f600720bec17d02fd0e8e1d1800308151d5e3ab87e8835306a42ca4757813e031a0a3c269028d05fe0bf801c808b0954022471b87a21d5a2edc1df01220fbe38d818d02f20072177c3ef0bba0e342ed41318e7e1e0c098877e81170bbc3d2801d011609f2219c2eb08651cde047818e8c4f192431882a50c4d06a611d845b0872089c2ea413382661dd409a8736828f0b940a3413983520652099c13302721cca37cc6f90f8909ce1e883cb0dee09cc3f64237846e1ef220ec245046f107411b87be8c431884151862c890b048c2424833816a08b2418c1c3027d0dae187836a8d570cd4370465d8586110a0b1c3dd02c5))) (q (ReplayFast.packedGroup 6 0x5ba065c1a1000a037419581dd03de05f40a883e106f6115c1648469019602741ca40cb86f600140be8469019602141ca4469800a0cbc19183a1076a02740cb40cb819a11fc06543ef82260fba195c0dd065e0dec19083b50786001419583d7013a1fe2195c0dd065e046c1954457800a0cbc01881eb085e0c8418a808688ab0d5c19f8570889b1054140837d0ffe121206ec0dd06670ccc2a583410c950cce199834d0a85111626c81b30b0d107600d800902390d2e1a5856e81bb03740d2c1a5082e09e40cf81fd040206ec02880a703250d2e1a086c884630d2c118834b083a15520f6c2ed04ca0d3c04381ed05050a0620a837d0751040e0818280857b025c15e400b883203dc00540d385ba0b6428a407f81a601fa218c2dd0a39043e0bb871d0342043c0c34345868a1952179c1b302d109a61798268885b1054174830a88531064388413b871204ea198c0ed0661107e0d5843085c30b8427a82dd05b6194a086c10d08ad06060d08180883b0d0433243cb812e0f2a1cbc097072d060604b87e081f3016c07c4109830212ea007c00f021101660078058822b003c08a4103801e040a043c00f010d0466007811887df003c2164075801e01d21f3c00f083901a6007806883f3003c0fc43d7801e10a2156c00f05590116007804481bf003c06f417f801e05fa1d3c00f07dd05f6007817c8743003c1d341e9801e07a2087c00f021d0e5600787b2803b003c00e434f801e1e921a2c2dd09f10cc604786f0865b0e14374431d8906015c00487be85c30b6418e413b883e0dd409d83a084630d3419985568413025c22a41db87021ee20aec37d0f71048e0ed87e2807b0cc41044039880e06f2007c039001e048c01e848880c7018c0c640398072123201dc37d085500e601c81ab001d00e6161800f007600e407b80ce82570b842264065880e0eb2031c3c5050100fe17387e6801f123401f800f00c6129c1e883e708b211b4196406387321264032806300760b04250839507161d8a01fc03f0256129a01fc00f053a057424e8499007e00e4150849b069e0cbc1a2823103ca127a1a7c00f02ba12741ec825908b211b4007832d865a128219bc0970e3104ae007815d093a0e6424c806500c612841ca812b067a11da095c38b07b200ec3b2835d093e04ac23b415d89320cdc253815d065e0d7423b84a107ae127a19bc72f0941003e251848d001e0a9a08ac115097a1f640bd83c508d2025c22281ab05da0a0401b801d01120e9219ac335066e1b641a7866e866f0d0c19b8668866b15742bd83350afd045625e87d902f60f142348097088a045423a44bd812e06ac3f08486897700dc1d241538f52054c3a444b98b0206cc26b447588ea0072234c1790fb110be1c081eb05da1f9215dc35d03ca0aec1f68405080e11a21dbc3b5076e0aec21744b78b560a842d2439f804e011a1cdc39b073e1e1a25ac18b008d12c616484af88421e4a255c05d020912a63ce820b0f410bee17d8304894b0adc24bc2e7050504263d2828080b3042402c449381521c7205cc0ff0e3a02d405480b90ea912460d08177032d11461508566888706ac0db436d9066110a0a2c25908b6112c228814506d909c635786d480ff09c403f42958f3e1e041b4879a84d309a414a4485882a0ba41d8824500de120a08cc38306b604640a081e889070914394823e857b0af40e84481857a119a23dc47b08b511fe038804288fb13ec1a084c282330464190432786e210f208cc42902320c9a23dc4390e1111e631882dd09dd0586179845e810f021c04a801c82b308e40b0414b8296056223ac2ed104d0c6e1be831a84e70dc4139409f85c6027a005c2e900150d2e1a5875a820700cc081413388ea083c09944758e8e0864110874088e70ba4238c38108cb078c11f445f882a205a1a4c4130691114e1bd835b07610f5e1eb812b871604ac19644518dea0962227c2eb0fa110f61e487ec837f06cc1bb81be886f1054174830684f3105c13c4435886a1b841c686e2886b0e241c586de88670dc41bc859a885b068415680930fc104a60b38128884b078c223407580ea0ec2211c37b064510260d18318869306b40c383b907e1037e0bb80de81a3023c068434782160c62126c1e30655071612681c480ab00fc02a420584920b8c404816e83f310240fc845f031904de09b8347040a0d2c19f86d6840b0d1c36e8317068e1aaa094c34906ee0e2c102812886ff105c1bf816d076110760bf818c87ff101c12442f785ee07f20c5c1770342024c0c543cf83420c620cec177033907160e28808863b0b7427b4069809e0934034427982da06e20fcc1df03e209e41f741d183c20c720d3c52505ba1a5a074c40701d104de33386fb0dde19d2011c023084a07e44034135849a0742099c20b04261d0a097c2f1047d04b609787730efe04b439f412f826604d4097873082671dc409b8732826304cc09841538422084c3af402b8056011a002c493034e0d04002833f009211ea002c1a709220d34002847880270bac077865c800b001400981528797042c1cbc1a10879054e2438153072d09d625782a10961096e12d82a104e90eae1c082ed03d6039a166c2b70f95054e0d38153009a0b3423e8353096d0b3624081a68093013c02481e302dd0ac60d782b084ff0fdc16f840a842f0cbc10b87ea84bf) (q (ReplayFast.packedGroup 6 0x3542108768819b06ac0398187077e00f402880bd854e0b22039c1ab00e609b401e407380a206ac03980a58fc21bac16480a480e700f40d584170ff601cc0ad81ab017a03dc0c985e0817b00f40b6803300b6053c02881ab019e05741644073807a05b4019805b00e604841914073807a05b4019805b035606c202dc31f03e501460d5803d082e01440c780bd0691014601e8359082e01443ef87d707721f6c019807f023a07cc00d813f02661722028c03d06b2016c0d58073074a002409f87db02120fac02881b10b9101ce01e84170179016e0d58279007b00f40d5805b0852041c0398079873e063a02dc03d033201e41ab82c9019a06ac0238199020e010c1ce805b00ba1b8c1c98350833306ac1b7403d8dd6033403c8357007a06641c7830300620abc3d18831040619c2181c6e3069619ca066c03d06cd029605280cc807b01e41f0803c855f0e3c3d183a70ce106660cc830283e71eb40f94199853a01e41574051835608040bb8051015a06621d3c79d074308743a6439d835600c41f08107085212c21cdc10708fe110a1bfc0f7016e12ba023c18f004e02d4023837580e6110a1b7c41306de085e23f870482a7085c0a94035806a00dc0c7436f869202ec0c743698e961cd41b4874e86db207c0b7435586aa088c10d873886ab1cfc10e878c842714bc109434b886a0e3c1b3834b0f450d461cd87a3073a1e12109c73f04261e421a5c355067615fa03cc6eb00f109a616e82d90a3501e60d5838f0d9e01e43b641b18f861e243e7403d84d20d2c1a8836d0dd61b440d8835d007a0dd4365403d853a0d2408581b106ba06ac20986cd007a1b2a1b6c00b0da50d4630f82c70356104c1f883b9031206ec053875c869709a41a8834b022a0ad437583578cc21a4c14f86ac86a30abc1a5c6eb0da50c0e37582c8855f104c0d582af0f761c541dc80bd03110abe20981ab055e1f5c1a4838f07721e540c48363063e0c0c37f8670860702d438242af88260abc05e8200855f0b142f442698ca2191c0b985dc84830f7c15780a104d1022634582db0a0d003e12083ab03d60bb41c08089049200bc007830300ae017440487cc85df117c3fa831a85cf0d2c319428d85ce0a0c37382ef051a0db21a5c2a10c750c7626382d9098909de27482db0c5d075e0eb862c841b1104225820d0cf209da069c0d30d0a0b6c28142d18cf60b7428742438a3e0b6c35a41f189920b6c2b4418d8d260b742904161806210f2026c08f009903be17482af06fa03ba026c117070a063402683c30ff9013608b804d031a0f9c1e1824281eb0b741a5407987d201e2077c42d02c2117c07a831d046d032615783508027004c000407b81de023c1fe80e500f60b4406440638112018c0f883a686a71acc16d851c86a303bc21640db87020b0c0f184730f72036c00f822c84530094114815686970b6427641ed87560c0c0f6827a86830ba4161823f0fea117a19ac0db045904ae0f5812a86130d9c166c1dd072a0b32168c08f05d603bc072847306120b443fa424d86b60932199c35b00010cbe1b9836f0b390bc620a83ac846308c419a42cd83ba0e82159c419089d09ae1ae83b683bb0c4c0ee409986821702022c045013108ce2c881b309c9021e043870083cf13fc16d867683af0b74275408783ce075c043834f059908ae27081b30b1907a627381198366164a018c00d00620ce41a98536806300c408c418b8d220b7428f4119801a046429d412f8d2a0b742914119868217aa03fc1ab04f100c603f8031000a04bc08c8117016602140c6412f80fe09ac19940c590221a3a059c3c302f205ec041c1e9088d01fe1a5818b06f600c4002832f05e2078c212866308ca0eec1e183b507ae020c3fb80c5046608ac059807f0f91031615980c5025d0d2e0c582530665062e197844d03150c1e18384f0868b036c2e2433f8b1e06cc27142058b6e0dcc365418b831600c4197833f040a09340d4c02f0351062e0188005065e0cfc1bd81ab0e26046c0898351031501e603c8188867f0fcc1a54323829e05ba04cc187031e02640bf42818866206c326426d882e06e20dac3e30b4e0dcc34d417588621a3a0a0c2b708cd02361408560806306d41f08323011a0cbc226808d028208c4018865f07a60d041a2852b08fa0cfc13681b302e90506046835707c20c8a046c005065e08c408b814106d6158c1e18313089200d4042801c80630bb41be832f03d610bc2b1808d00610d5e22a832f08990d4600c82ac867f15641a0866a864700041184217842e084410d8740860f06cc2cc428185ba1322135c32f06fd02f605b80bd037507760ee826e840b0dec21281e306260812097c22f01b620b4097816f00ba015a0bac37302e907661c1822481bb044c08d834f04d5003600681b501ba078c00681b501ba0cbc126832f01ba09bc1898468836b06d41f0872d0ab60d0433641b586ae0d4419f857c820711442b040cb836a0c1a018c32f0062001419083c107760ed4081400d801a0374197841506f60a043ff8003054d003606e800d0195062e002832f08e900361bd8005065e06840c5811b022600343e081d90559062e0d0832f0646062c006447583d20f5c190400d800a003404e83d688d300141f744578a1a1402102c16f040a019c40e41a980ae053c0d4432b822a0b220f7c2051032) (ReplayFast.packedGroup 6 0x68405e402180421ddc0978022804304bc39980a70ea20084057877b04420102057c1270ef202c43bd87590ede02bc3998215014e1d440108040824f049c3be40b181621dba097c759015e1dba020c2570081008e0118732814f1d64053876e82030dec1ac8813081e095408040b181621d62046c5cd00d60232090c3dd0271035e1ca8092811b091c1fb82d7011a0df42158478811b035c0d3808d025e062c04c818c81af023406b8175024204ba096c159021d048612383f705ae04b4090832d08f104b6094818a81af0b5c12383f707021ba423c404d8776013408b836a809b100c1c1812d009a0c7c0a68248809b01341df83bb07660ef41c180bf03c608a406b412d87760e0c08b81550de608f400140bf864a10041e340b588fe02d405f818e8057025c096802a828b045c0494141804e18a209dc0310e1904de3e3810b079d04b61e287da81bf10141ff4033856e074200ec7e10066044c00e80de822304b43f040a3822204dc380401d86260f7c0be80a3003904461c1831502220c9209bc3c1070e0d3a09ac4730702078c1a287b882670ddc19e838b03821fc2098c32f0b360ddc327412d87ba103c1f880ad092104ae3ee8123858e009a090c5a505ba134a08fc38d0cad0476176823e82130e2410641078b8e03b603f831700a7023c0d580ed0e6e014c37883a480ff171c018807e807f0ba40f0803f056e1c04252830b026a01b40b7407f820e042403f841b08c20e1409d802700161842084c6eb0bd1041e0838109023a1bac38585ba823b1644084c02702120c5c08385bf0836116c22083d103660bcc18682db023a0c3c3e383f501ca15942b581410ae5047620d845b062e041c2df810903660c3417980270dd60aac240869281cb0f441c480e4820f042403e810681c3078407041078972041a084c3d109ca132c1fa84be820f106c22d83d1020e0b6c0b4843d06e21642083c5890c0a0fd429a41038d720b6c29140ff8b5a0b6c26940e1856e038207bc00d087903d623d823a81a31054068407d87ee01f2079c265024503a613582ba81cb0dcc0a240cb8832032a070c2270519034616f81648147028c0cb40cf895a1982066c099067d031e2e985ed03ee17d205ec1ab0b8d024e1e78092816f105413f40938702171c01381e303561c82007c12b001d022640786928107044c0414087863a0b6c16e855e810b040c2ba408387ae020a03ec2e30075015602b806f00a901ce08f81fa80d3022416e82d90a31016e02d82dd05b6168a032c335047d016e26782d909a101561d782f080a3019411f404785ca01f2022c2d905ba142a01ec03d043e08641078798807b12a410d82110f2d00e6134868d05b6142201ac0f504ed00ae15f827d080e0fc2014c34f010d009e0d58035004e00940768073011e03a2013c035004e0e6c01a8073080a063c39080b506ea00aa013c035005201cc2028027020e11fc0db4027804a063c0ab80270f6900a601a801f007200a410b8115080a101c0f982488073011c01ac03900d600d201cc039066200d201cc035035600f401c804500020d640284045807a0ad42438035035600e40228019061100e601a88050072121c01a81ab007a03b40478737019a031c0de80e90512101c01780e502fe1d5c11c8146807300e41298034807300d401c880480a30f6c38a40398072060c08480f706c6021201cc185006b1bac01e82b5006a054401e4035835600e420b81b900aa06ac243828500a2063c0c4814f0069014601c816d06fa105c02a811510420144019828502de016c0684051807205b44108055050a121c0d58187006b00d40b7403980aa04540d58069090e00e40c7818902160f0c01a836701fe09bc09881370b92033c090403986ce06ac0288033050a121c01c81c3038e044c1564039806606ac01c405186ce0a1424381ab030e00d404980398b92014407080b7007101a602a81ab090e01a40c78189029e00d4142816e80d3045402a8487050a01a40a7803302de070c0e38105022e20a2034c367050a06ac01e8187023a05ec0bc8035059a024c15681370b9207fc0b7814b053214e414a821d06d101560d580bd082e06e424380bd082e0df40d5803d02d605c4079814f03760154034807502de049618f836481e700f40c78187078a0ee407981ba824315d429c83d104ba150205ec367035602f2070c23f02de10141c2836d01c104760c3812d02f2049207bc829083a0412079c0b7014e0a5a02ac05503120f141dc829080ab029c05b8292806b00d402a40d183860a3c08283a910510146068821f00a1034602880cf843208843a2406383f2018a01ec03d011e06ac067803d031e041c10340cf807a1c0c067803d083e0caa067c03d019b06ac07680d080a3014410d83a0807b045401e40bd84261722039c1ab00e502963c7820b0f1502160a985c880ef06b439187ba80a31e741118742807b00f40d58051008e06ac20b821680a301440d5803d010a07f40c383b9072201dc0d58187014a0f0c21183b9072208c41bf4077877e02f403b4085807a014404280a5835606241dc83910149021602881ab007a105c0198085019a03cc07b80b7014e0f9421082790372056c0c98487059a07cc11883a70b9103360d582d5007901460d5803d082e0144039c217008d01460d58073030e05ec02880cd0dd6)))) (q (q (ReplayFast.packedGroup 6 0xc343444057828a180a026c14500fe1792019c0ff00b600b60168032806f0e642d9803702ce0a9402686c080a3009c00186430026178a01ec5f1007a182409585ca807b015c30185f100a201fc0fe803d0c09015e0a2858900a306cc26e403d80da116c220803102161f1c30181450b1100de2d885af013214b2010c0c10ecd007601380030b8d006e174880c802b00541ac8076802b017c00985d68013009c0b68090800f001c00185d0800f004c003863902c61742003c6330b2a0de431a810d0a89000e0018005804e17b2001c1a1000a000c0d88319000a000c05c8009000e1f8405d803d06ca004c1b3400982ee0482003c09b063202e40ce82f902ee00140018189015202ec04b8149014900161e78005034200540018177006e124c07d871d0102025c056829b07ba0d94118801a800b00540d08177000e005405081a1000605dc07d800503be066c1ee8191004206241e78081015a049400d800d0012186c210805680371e4439f8215015500160d083cf07de0c7c00240158342064c24883dd000605dc0c381250172084a004c00d00c2186a001c00300120284418400983861cac2484003803a073c0048177002a006c0e5800300b204f402e809b0dfa07341ee802703420d540588365016e019c028401d83420072030c33b068608c4009808a803b0074255809a803b03ec1aa801d017a05dc1b2813f020a018405740bd8e5605dc20787df027e0a2c0cb401d86aa03ec05e8363027e0414030801d081102f61b3835481630f741b340478fee011c075402b8056025c23740a7858e0102051c36106ce0c7c11640638756025c0f280dd00c5026e02184b48123105c229408982460102042c3790879015e194878e808306b4209843f07e1003e032800f0dd6015c1ea82a1008200c412c845908da021434d840d0d3102162e381a10112015c150863680af015c31e808500ae02f42e34089861e0dc41a3813a810b015c02082e680af1bac00740418082003c02b80270185015e0a280da80830104007c065001e0f84018808904ea108404280570b8e041c06281450126046c25b8017054a020c138405780d60f3c03684570216116c0d98441096e1f1c0a280c4801f003c0188057028a019404483270189015e032800f0062022402b84b680cb025c08a871d0b8d003e14e8091001e0acc022c06b0b8d010614e807a801f024414e803100ca003c04d804505420f54051804103a601141ea825908b611043e3830f05ae0bbc03480e502120e1402d40a38d120b6c282409b801e0194048829d01360f5415180a3014e01040e98097092d029e05384fc81470a8c16d80a30cb6029e04b8032814701fc01883d504b2116c22083cb0f8d026e032809b001e0c3c03f83f9072e042c09d400f80ca0a740078045014e028c28740a7808a0b6c05186a4808b01140f3400f801e0194048829d0546029c05f82db0146050407080b10d7d029e05380bf85c2002c01a40a78062028c0a081e1014e170429440a381e60eac13d826701ad003e032809101360a8415180a305b6149c00785048147196c35e84b30d12028c06d409b8a220b6c353406580ca009c04d80c280cb024419b8065017e0a840648091019e1a6400980b10d41033e018838d0df1032e00585c68193024434d80130d461cbc34f40bf80ca0a8404882d7053a01fc05e815f0c6d02f6036845b088200c409b406581220fe41fd829d0062119c03282d100fe0f44036845b089602f413980410162074c340831b046a0c4433e40bd8a220b7433f4065853a02440f1846707ee0b5c1c081db00ca007c0ec81d68123024405e808d01370a741044091811a0a7404d8091104a0232048c0bd011a0b5c14e80cf01220a0c1e881d3008202340f582a8817b00c437c82ab071a090a05bc117030d02ae3b0879301561d4a058c0310b8102be00e81868117022c2b9407b80d601ea051c1e50145029e1be834080f70bac03d40838236020a028c37d00a1025606480ee81171bac2a74075858a092a037c06b020d01b6006841a80bf068c088403f84b617f2016c1e104c21c0415b803f01be098c016806d05f5004629f85f300de184c008860b01da0d340fe841b0216116c220860d0be601bc30980110c16069407640118b9a01bc309800d0836117422d81450b16017c1e485f3091e01ac08a84df0bfa023400881bf02320c32037c5f30256173202fc3730c1d01560d78736805706bc015404f804e17ca026c38b06721b6a025c35d056100be1ac83328027013c21b81010026013c21b82e906f6105401780b7081611ac1de83bb077e013405f81c5009500be027843705d20dec20a80b7081608dc026814f005e0ec2027c37b082a024c02a804f06b60ba42058001009a00ba02bc3730879013e20a837b009e0ea421383b106020bfc04980570faa03c4065814f00de16a202bc04d0e49013e1bd841508be0bf403a83b10752013c00182d280ab0dec1ac805706421054409806f00aa017c03a845e80df000c12780fc80af0d6420a83bb076a0fb402ac30108c500be1be831f0b5200bc02a404b86fa0914241806f0115010601886f6801f003c0f5838105da0ae404a80f303da092402b88030239004601381fd033e0bdc00880828033208c2dc83770da1001602580050ed5005e0d580118032004400b82ac8047) (q (ReplayFast.packedGroup 5 0x7415e800d007a00440038017003600740058306800f005c0038011007a00c4019802d087a00cc01e8011000e005c00d800d01a60b7429384d5054a003c294402d803600c400685a70d3610f415280d3001e1a7200dc08d001a00c4115843c802f001c008800d040a02542df400f81a20072003c011007a00cc0068017045600e400d800f0062050c00680d307ee0b5c01682dd0b4e1a6c152869d0076001a016c3f7001a149c26a82a50a5200ec278401b811a00340078031003608ac0a1401b836a16fc00780310502080403e80810059005e006860b001a032c00b4011807a004400e80310836116c1c282bd0036032c096843b001a034c0208151007d010612f8000807f0034300403d80d6014c2e340398c2a0dcc2c6403780520072019c0330b8e00d63758010806700cc1008081022a01b422d843902a21bac2b3808d007d00ce006854b0a92004c2a6872f01150036019810700da116c220800d079e042c3e38035092a043a01ac107001a01b422d844100660f3c08587c70e3a020400e82bd070a07540a8809f001e116c21c80010e1217fa019c0110dd601bc032807f00da116c220800d0066133426082cf09e500ce03f85ef05ba161c0068085020e01ac222402f853e0012016c0f50001005e01385d88003005c0138001005a0b0402084110fbe1752016c63f014e00060008017802e171a00ac417005e0722000c02d028a182400086050a7a0a942c44001805a0054303848b000202cc402402d80a6005200bc06b002b005c01680a70baa005400b812b00be068c0bb83dd0812042c32180730c81005600a8602802f005c35d80170c8a002c016c0030b9500560a28017007a005401680330b6a15b4363806300721a341e681330c3500ce0168015007a0d74074804b026a16cc04682f5006600d41e6855f0d0e0cf439340358d6a15a409985ac8067023434586a90d8a1b0c1e683d9023d00b60138017006600b401a802b0c8900ce0138546805b00540138017007a165c3218645005617bc1e681330c81005600b80150052000c2f3402986b60dec12681e303ba06a406f81ee802f00a400b8003005a024c1ad804903ba0fba016c01700da116c001804d007a180c2c4801102d200b40198086802f01fc2f280290126046c24380370106005c2e3403780520e640284029809a00f401485b302c100a6026802903e2015c043402985ae013401980590126046c0898381003a078c01b80e7020600a40344059809a0d4c0698057805a0072019c3f9009a0f4403f806d0006116c019801107ea00b402c404d809a015c1b88604809b013401e80f703020e8a02cc03d0a2e) (ReplayFast.packedGroup 3 0x1e01a8006800b0874002400185be0002003c5f9001a0454006800700660024008800b0c2e1864152858e801300240068007006605140058581001e196430e400f8132173a005c01d002a00da004c06b000e0514005800900da116c04680330792003c00c81f4801f08cc06681e8801300340038009003a05dc4028028801b001c0a2801d0b8e01b422d800b0792011415e8029011a111409881f48017003400880070026003c1f0838105d2002c00e81e30f7211c400f87c9045e0b0c051400d801a00460a28006801f1bac022400d85be001c1fb8381001a08942e3400d800e007412082c300f6036a005c093000f))) (q (ReplayFast.packedGroup 2 0xfc41d987aa8003001c00186eb04a2174c000802b058a174401780c70e7a1e3c41880050f15000e0b980068003008c00380250002015404780b50086011c07140018002010c03c40018002001c128804e8003001c038805d00060be4165800100e9000e00480710006009c18285d6801302ec0c483e90041) (q (ReplayFast.packedGroup 1 0x40ca806b013a035420480d901f21d9a001c5d70003001c000828700060d74160835f0dd614cc2fa85d9000a160c09485de800b001c00084110582) (ReplayFast.packedGroup 0 0xe06bc0038089000e000c0bb83dd032e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12676 : (runProg 6 (evenMask 217) (s12676,get4 s12676 0) p12676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h28 h31 h40 h48 h63 h64 h76 h84 h90 h93 h94 h102 h104 h115 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u16 := (R u31 (R u15 (R u7 Z713 7) 15) 31)
  have u13 := (R u31 (R u15 (R u7 Z719 7) 15) 31)
  have u11 := (R u31 (R u15 (R u7 Z722 7) 15) 31)
  have u47 := (R u31 (R u15 (R u7 Z725 7) 15) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s12676 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1813,(R u126 Z3197 126),(R (R Z5553 u29 29) u93 93)⟩,⟨Z440,(R Z2187 u122 122),(R Z4180 u84 84),Z5758⟩,⟨(R u65 Z843 65),Z2493,(R Z5014 u48 48),(R Z6220 u11 11)⟩,⟨(R u90 Z1316 90),(R u126 (R u102 Z2815 102) 126),(R (R (R Z5208 u27 27) u29 29) u93 93),Z7665⟩⟩,⟨⟨(R u1 Z37 1),(R u40 Z1836 40),Z3351,(R Z5588 u32 32)⟩,⟨(R u76 Z529 76),Z2245,(R (R Z4450 u32 32) u115 115),(R Z5780 u115 115)⟩,⟨(R (R Z940 u3 3) u23 23),(R Z2607 u122 122),(R (R Z5038 u48 48) u117 117),Z6616⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z2900 u64 64),Z5256,Z7828⟩⟩,⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R u102 Z1972 102) u104 104),Z3776,(R (R Z5627 u32 32) u115 115)⟩,⟨(R u76 Z590 76),Z2285,(R (R Z4908 u32 32) u84 84),(R (R Z5828 u115 115) u117 117)⟩,⟨(R (R Z1075 u93 93) u117 117),Z2675,(R (R (R Z5109 u29 29) u84 84) u93 93),Z6856⟩,⟨(R u1 Z1672 1),(R u121 Z2961 121),Z5300,(R u1 Z1672 1)⟩⟩,⟨⟨(R u71 Z326 71),(R u121 Z2112 121),Z3862,(R (R Z5689 u48 48) u117 117)⟩,⟨Z689,(R u126 Z2380 126),(R (R Z4973 u29 29) u93 93),(R Z5866 u115 115)⟩,⟨(R u71 Z1171 71),(R (R Z2714 u84 84) u115 115),(R (R Z5150 u48 48) u84 84),(R Z7288 u11 11)⟩,⟨(R u102 Z1749 102),Z3071,(R (R Z5447 u27 27) u48 48),(R u102 Z1749 102)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1817 u115 115),(R u126 Z3207 126),(R (R Z5564 u29 29) u93 93)⟩,⟨(R u90 Z472 90),Z2222,(R Z4322 u27 27),(R Z5764 u117 117)⟩,⟨(R u65 Z856 65),(R Z2505 u104 104),Z5019,(R Z6240 u13 13)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R u63 Z2827 63),(R (R Z5227 u29 29) u93 93),(R Z7741 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),Z1860,Z3498,(R Z5592 u32 32)⟩,⟨(R u76 Z574 76),(R u76 Z2272 76),(R Z4486 u48 48),Z5793⟩,⟨(R (R Z967 u84 84) u115 115),Z2623,Z5044,(R (R Z6749 u11 11) u16 16)⟩,⟨(R u76 Z1430 76),(R Z2925 u104 104),(R Z5273 u117 117),(R u76 Z1430 76)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R u102 Z1976 102) u104 104),Z3787,(R (R Z5636 u32 32) u48 48)⟩,⟨(R u76 Z594 76),Z2289,(R (R Z4914 u48 48) u84 84),(R (R Z5838 u48 48) u115 115)⟩,⟨Z1103,Z2679,(R (R (R Z5120 u32 32) u48 48) u84 84),Z6867⟩,⟨(R u65 Z1695 65),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5419 u27 27) u29 29) u93 93),(R u65 Z1695 65)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R u121 Z2121 121),Z3876,Z5696⟩,⟨(R Z704 u94 94),(R u126 (R u102 Z2388 102) 126),(R Z4981 u32 32),(R Z5992 u28 28)⟩,⟨Z1212,Z2735,(R (R Z5165 u48 48) u84 84),(R (R Z7358 u13 13) u28 28)⟩,⟨Z1754,(R (R Z3097 u28 28) u64 64),(R (R (R Z5490 u27 27) u48 48) u117 117),Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u40 Z1824 40),(R u126 Z3302 126),(R (R (R Z5569 u29 29) u48 48) u93 93)⟩,⟨(R u76 Z479 76),Z2236,(R (R Z4400 u29 29) u93 93),(R (R Z5769 u48 48) u115 115)⟩,⟨Z897,(R u57 Z2518 57),(R Z5025 u117 117),(R (R Z6256 u13 13) u28 28)⟩,⟨Z1387,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z5231 u29 29) u93 93) u117 117),(R Z7752 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),Z1868,Z3649,(R (R Z5610 u32 32) u48 48)⟩,⟨(R u76 Z579 76),Z2276,(R Z4596 u48 48),(R Z5800 u48 48)⟩,⟨Z976,Z2667,(R Z5071 u84 84),(R Z6796 u28 28)⟩,⟨(R u76 Z1439 76),(R Z2930 u104 104),(R Z5288 u117 117),(R u76 Z1439 76)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R u71 Z2021 71),Z3828,(R (R Z5648 u32 32) u117 117)⟩,⟨(R u76 Z598 76),Z2336,Z4929,(R (R Z5847 u48 48) u117 117)⟩,⟨(R Z1124 u94 94),Z2683,(R Z5128 u84 84),(R Z7097 u28 28)⟩,⟨(R u65 Z1703 65),(R u63 (R u57 Z3019 57) 63),(R (R Z5433 u27 27) u32 32),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z2128 121),Z3882,(R Z5702 u117 117)⟩,⟨Z800,(R u126 (R u102 Z2394 102) 126),(R Z4985 u32 32),(R Z6040 u13 13)⟩,⟨Z1228,(R u62 Z2777 62),(R (R (R Z5173 u48 48) u84 84) u115 115),(R Z7491 u28 28)⟩,⟨Z1758,(R Z3120 u122 122),(R (R (R Z5513 u29 29) u32 32) u93 93),Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u40 Z1829 40),(R u126 Z3306 126),(R (R (R Z5578 u29 29) u93 93) u115 115)⟩,⟨(R u90 Z483 90),Z2240,(R Z4422 u32 32),(R Z5774 u115 115)⟩,⟨Z909,Z2581,Z5033,(R Z6280 u13 13)⟩,⟨Z1391,Z2878,(R Z5241 u32 32),Z7801⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u102 Z1902 102),Z3708,(R Z5615 u32 32)⟩,⟨(R u76 Z586 76),(R u76 Z2281 76),(R Z4700 u115 115),(R Z5820 u48 48)⟩,⟨Z989,Z2671,(R (R (R Z5098 u27 27) u84 84) u117 117),(R Z6840 u28 28)⟩,⟨(R (R Z1654 u94 94) u95 95),(R u121 Z2957 121),(R (R Z5294 u48 48) u117 117),(R (R Z1654 u94 94) u95 95)⟩⟩,⟨⟨(R u71 Z319 71),(R u40 (R (R (R Z2053 u8 8) u38 38) u39 39) 40),Z3858,(R Z5673 u48 48)⟩,⟨(R Z650 u93 93),(R u62 Z2354 62),(R (R (R Z4966 u29 29) u32 32) u93 93),(R Z5855 u115 115)⟩,⟨(R u71 Z1158 71),Z2703,(R (R Z5134 u84 84) u117 117),(R (R Z7217 u11 11) u28 28)⟩,⟨Z1741,(R u63 (R u57 Z3030 57) 63),(R (R Z5437 u27 27) u32 32),Z1741⟩⟩,⟨⟨(R u65 Z418 65),Z2180,(R (R Z4140 u32 32) u84 84),(R Z5754 u48 48)⟩,⟨(R Z808 u79 79),(R (R Z2452 u79 79) u127 127),(R Z4995 u48 48),(R Z6188 u11 11)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u62 Z2790 62),(R Z5180 u84 84),(R Z7590 u28 28)⟩,⟨(R (R Z1787 u3 3) u39 39),(R u62 Z3191 62),(R (R (R Z5519 u29 29) u32 32) u93 93),(R (R Z1787 u3 3) u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1814 u115 115),(R u126 Z3198 126),(R (R Z5560 u29 29) u93 93)⟩,⟨(R u76 Z467 76),(R Z2188 u122 122),(R Z4184 u84 84),(R Z5761 u48 48)⟩,⟨(R u65 Z845 65),(R Z2501 u104 104),Z5015,(R (R Z6224 u11 11) u47 47)⟩,⟨(R u90 Z1322 90),(R u126 Z2816 126),(R (R Z5209 u27 27) u32 32),(R Z7695 u28 28)⟩⟩,⟨⟨(R u1 Z39 1),(R u40 Z1837 40),Z3353,(R Z5589 u32 32)⟩,⟨Z535,Z2250,(R Z4458 u32 32),(R Z5783 u117 117)⟩,⟨(R (R (R Z943 u3 3) u23 23) u27 27),(R Z2608 u122 122),(R Z5039 u48 48),Z6632⟩,⟨(R u90 Z1424 90),Z2909,Z5269,Z7851⟩⟩,⟨⟨(R (R Z164 u3 3) u8 8),(R (R u102 Z1973 102) u104 104),Z3778,(R Z5629 u32 32)⟩,⟨(R u76 Z591 76),(R u76 Z2286 76),(R Z4909 u84 84),(R Z5829 u115 115)⟩,⟨Z1076,Z2676,(R (R (R (R Z5110 u29 29) u84 84) u93 93) u115 115),Z6859⟩,⟨(R u65 Z1689 65),(R u121 Z2962 121),(R Z5305 u115 115),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z2115 121),Z3866,(R Z5691 u48 48)⟩,⟨(R Z699 u94 94),(R u126 (R u102 Z2382 102) 126),(R (R (R Z4974 u29 29) u93 93) u115 115),(R Z5869 u117 117)⟩,⟨(R u71 Z1174 71),(R (R Z2715 u84 84) u115 115),(R (R Z5152 u84 84) u115 115),(R Z7289 u11 11)⟩,⟨(R u102 Z1750 102),(R Z3092 u64 64),(R (R Z5481 u27 27) u48 48),(R u102 Z1750 102)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u40 Z1819 40),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z5566 u29 29) u48 48) u93 93)⟩,⟨Z473,Z2224,(R (R Z4392 u29 29) u93 93),Z5765⟩,⟨Z864,(R Z2506 u104 104),Z5021,(R Z6244 u13 13)⟩,⟨(R (R u90 Z1338 90) u122 122),(R u63 Z2830 63),(R (R (R Z5228 u29 29) u48 48) u93 93),(R Z7744 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1865 u104 104),Z3505,(R Z5596 u32 32)⟩,⟨(R u76 Z575 76),Z2273,(R Z4498 u117 117),(R Z5796 u48 48)⟩,⟨Z971,Z2632,(R Z5061 u84 84),(R (R Z6754 u11 11) u28 28)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z2927 u104 104),(R Z5278 u48 48),(R u90 (R u76 Z1432 76) 90)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u71 Z2016 71),Z3803,(R (R Z5638 u32 32) u115 115)⟩,⟨(R u76 Z595 76),Z2295,(R (R Z4923 u29 29) u93 93),(R (R Z5839 u48 48) u117 117)⟩,⟨Z1105,Z2680,(R (R Z5121 u32 32) u84 84),Z6872⟩,⟨(R u65 Z1698 65),(R u62 (R u57 Z2970 57) 62),(R (R (R Z5423 u27 27) u29 29) u93 93),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z2123 121),Z3877,(R (R Z5698 u115 115) u117 117)⟩,⟨(R u76 Z795 76),(R u126 Z2390 126),(R Z4982 u32 32),Z6008⟩,⟨Z1217,(R Z2740 u61 61),(R Z5169 u84 84),(R (R Z7360 u13 13) u28 28)⟩,⟨(R u102 Z1755 102),Z3105,(R (R Z5500 u27 27) u115 115),(R u102 Z1755 102)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u40 Z1825 40),(R u126 Z3303 126),(R (R (R Z5570 u29 29) u48 48) u93 93)⟩,⟨(R u90 (R u76 Z480 76) 90),Z2237,(R (R (R Z4404 u29 29) u93 93) u115 115),(R (R Z5770 u48 48) u117 117)⟩,⟨(R u90 Z899 90),(R u121 Z2541 121),(R Z5029 u48 48),(R Z6264 u13 13)⟩,⟨(R Z1388 u95 95),(R (R Z2875 u117 117) u127 127),(R (R Z5232 u29 29) u93 93),(R Z7764 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1870 u104 104),Z3689,(R Z5611 u32 32)⟩,⟨(R u76 Z580 76),(R u76 Z2277 76),(R Z4636 u117 117),(R Z5817 u48 48)⟩,⟨Z977,Z2668,(R (R (R Z5089 u27 27) u32 32) u84 84),(R Z6808 u28 28)⟩,⟨(R u62 Z1520 62),(R u121 Z2954 121),Z5289,(R u62 Z1520 62)⟩⟩,⟨⟨(R u102 Z291 102),(R u71 Z2022 71),Z3829,Z5664⟩,⟨Z632,Z2342,(R Z4930 u48 48),(R (R Z5848 u48 48) u117 117)⟩,⟨(R Z1126 u94 94),Z2684,(R (R Z5131 u48 48) u84 84),Z7168⟩,⟨Z1712,(R u57 Z3020 57),(R (R Z5434 u27 27) u32 32),Z1712⟩⟩,⟨⟨(R u71 Z366 71),Z2147,Z3883,(R Z5703 u117 117)⟩,⟨(R u76 Z801 76),Z2428,(R (R Z4987 u32 32) u117 117),(R Z6104 u11 11)⟩,⟨(R Z1229 u84 84),(R u62 Z2781 62),(R (R Z5175 u48 48) u84 84),(R Z7529 u28 28)⟩,⟨Z1762,(R Z3121 u122 122),(R (R (R (R Z5514 u29 29) u32 32) u48 48) u93 93),Z1762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u40 Z1830 40),Z3318,(R (R (R Z5579 u29 29) u93 93) u115 115)⟩,⟨(R u90 Z485 90),Z2241,(R Z4430 u32 32),(R Z5775 u117 117)⟩,⟨(R u90 Z910 90),Z2582,Z5034,(R (R Z6284 u13 13) u47 47)⟩,⟨(R Z1392 u95 95),(R u40 Z2884 40),(R (R Z5243 u32 32) u117 117),Z7806⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1923 u117 117),Z3735,(R Z5619 u32 32)⟩,⟨(R u76 Z587 76),Z2282,(R Z4704 u115 115),(R Z5821 u48 48)⟩,⟨Z1023,Z2672,(R (R Z5099 u27 27) u84 84),(R Z6841 u28 28)⟩,⟨(R (R Z1655 u94 94) u95 95),(R u121 Z2958 121),(R Z5295 u48 48),(R (R Z1655 u94 94) u95 95)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2086 57),Z3859,(R Z5683 u117 117)⟩,⟨(R (R Z651 u79 79) u93 93),(R u62 Z2358 62),(R (R Z4969 u29 29) u93 93),(R Z5857 u117 117)⟩,⟨(R u71 Z1161 71),Z2704,(R Z5135 u84 84),(R (R Z7250 u11 11) u28 28)⟩,⟨(R u102 Z1743 102),(R u121 Z3047 121),(R (R (R Z5438 u27 27) u32 32) u115 115),(R u102 Z1743 102)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2183 u122 122),(R Z4144 u84 84),Z5755⟩,⟨(R u1 Z814 1),(R (R Z2453 u79 79) u127 127),(R Z4997 u115 115),(R Z6192 u11 11)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u126 Z2809 126),(R Z5181 u84 84),(R Z7593 u28 28)⟩,⟨(R (R Z1788 u3 3) u39 39),(R u62 Z3193 62),(R (R Z5543 u29 29) u93 93),(R (R Z1788 u3 3) u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1815 u115 115),(R u126 Z3201 126),(R (R (R Z5562 u29 29) u93 93) u117 117)⟩,⟨(R u90 (R u76 Z469 76) 90),Z2189,Z4206,Z5762⟩,⟨(R u65 Z847 65),(R Z2502 u104 104),(R Z5017 u117 117),(R Z6232 u11 11)⟩,⟨(R u90 Z1328 90),(R u126 (R u102 Z2818 102) 126),(R Z5210 u27 27),Z7728⟩⟩,⟨⟨(R u65 Z62 65),Z1846,Z3359,(R Z5590 u32 32)⟩,⟨(R Z545 u79 79),Z2256,(R Z4460 u32 32),Z5790⟩,⟨(R Z964 u84 84),(R Z2611 u122 122),(R Z5040 u48 48),Z6652⟩,⟨(R u76 Z1426 76),Z2913,(R Z5270 u48 48),(R u76 Z1426 76)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R (R u102 Z1974 102) u104 104),Z3780,(R Z5630 u32 32)⟩,⟨(R u76 Z592 76),(R u76 Z2287 76),(R Z4911 u84 84),(R Z5832 u117 117)⟩,⟨Z1077,Z2677,(R (R Z5117 u32 32) u84 84),Z6861⟩,⟨(R u65 Z1692 65),(R u121 Z2963 121),(R Z5307 u117 117),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z329 71),(R u121 Z2117 121),Z3874,(R Z5693 u115 115)⟩,⟨(R Z701 u94 94),(R u126 Z2384 126),(R (R (R Z4975 u29 29) u93 93) u117 117),(R Z5964 u11 11)⟩,⟨Z1182,(R (R Z2716 u84 84) u115 115),(R Z5154 u84 84),(R Z7292 u11 11)⟩,⟨Z1752,(R (R Z3093 u28 28) u64 64),(R Z5482 u27 27),Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1822,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R (R (R Z5567 u29 29) u48 48) u93 93) u115 115)⟩,⟨(R u90 Z476 90),Z2226,(R (R (R Z4394 u29 29) u48 48) u93 93),Z5766⟩,⟨Z877,(R u57 Z2509 57),(R Z5022 u48 48),(R Z6248 u13 13)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R u63 Z2836 63),(R (R Z5229 u29 29) u93 93),(R Z7746 u28 28)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1866 u104 104),Z3613,(R Z5608 u32 32)⟩,⟨(R u76 Z576 76),Z2274,Z4506,(R (R Z5798 u48 48) u117 117)⟩,⟨Z973,Z2635,(R Z5065 u84 84),(R Z6757 u11 11)⟩,⟨(R u90 Z1433 90),(R Z2928 u104 104),(R Z5285 u48 48),(R u90 Z1433 90)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u71 Z2018 71),Z3806,(R (R Z5639 u32 32) u117 117)⟩,⟨(R u76 Z596 76),(R (R (R Z2318 u13 13) u47 47) u61 61),(R Z4924 u32 32),(R (R (R Z5843 u48 48) u115 115) u117 117)⟩,⟨Z1108,Z2681,(R (R (R Z5122 u32 32) u84 84) u115 115),Z6879⟩,⟨(R u65 Z1700 65),(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5424 u27 27) u29 29) u48 48) u93 93),(R u65 Z1700 65)⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z2125 121),Z3880,(R Z5699 u115 115)⟩,⟨(R u76 Z796 76),(R u126 (R u102 Z2391 102) 126),(R Z4983 u32 32),(R Z6020 u47 47)⟩,⟨Z1223,(R Z2741 u61 61),(R Z5170 u84 84),(R (R Z7361 u13 13) u28 28)⟩,⟨(R u102 Z1756 102),(R Z3118 u122 122),(R (R (R Z5509 u29 29) u32 32) u93 93),(R u102 Z1756 102)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1827,(R u126 Z3304 126),(R (R (R Z5573 u29 29) u93 93) u117 117)⟩,⟨(R u76 Z481 76),Z2238,(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z5771 u48 48)⟩,⟨(R u90 Z907 90),(R u121 Z2542 121),Z5030,(R Z6268 u13 13)⟩,⟨(R Z1389 u95 95),(R (R Z2876 u115 115) u127 127),(R Z5237 u32 32),(R Z7765 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),Z1871,Z3691,(R (R Z5612 u32 32) u115 115)⟩,⟨(R u76 Z583 76),(R u76 Z2278 76),(R Z4676 u115 115),(R (R Z5818 u48 48) u115 115)⟩,⟨Z980,Z2669,(R (R Z5094 u27 27) u84 84),Z6827⟩,⟨Z1652,(R u121 Z2955 121),Z5290,Z1652⟩⟩,⟨⟨(R u102 Z293 102),(R u71 Z2023 71),Z3830,(R Z5665 u48 48)⟩,⟨(R (R Z646 u79 79) u93 93),Z2346,Z4931,(R Z5850 u48 48)⟩,⟨(R Z1127 u94 94),Z2685,(R Z5132 u84 84),(R (R (R Z7192 u11 11) u16 16) u28 28)⟩,⟨(R u102 Z1739 102),(R u57 Z3021 57),(R (R Z5435 u27 27) u32 32),(R u102 Z1739 102)⟩⟩,⟨⟨(R u71 Z368 71),Z2157,Z3884,Z5705⟩,⟨(R u76 Z802 76),(R (R Z2450 u79 79) u127 127),Z4992,(R (R Z6172 u11 11) u13 13)⟩,⟨(R Z1231 u84 84),(R u62 Z2783 62),(R (R Z5176 u48 48) u84 84),(R Z7578 u28 28)⟩,⟨Z1765,(R Z3123 u122 122),(R (R (R (R Z5516 u29 29) u32 32) u93 93) u115 115),Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u40 Z1831 40),Z3326,(R (R (R Z5581 u29 29) u93 93) u117 117)⟩,⟨(R u76 Z522 76),Z2242,(R Z4434 u32 32),Z5776⟩,⟨(R Z913 u84 84),Z2596,(R Z5036 u48 48),(R Z6292 u13 13)⟩,⟨(R Z1393 u95 95),(R u40 Z2888 40),(R Z5244 u32 32),Z7813⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u102 Z1957 102),Z3756,(R (R Z5621 u32 32) u117 117)⟩,⟨(R u76 Z588 76),(R u76 Z2283 76),Z4724,(R Z5824 u117 117)⟩,⟨(R (R Z1073 u93 93) u117 117),Z2673,(R (R (R Z5107 u29 29) u84 84) u93 93),(R Z6844 u28 28)⟩,⟨(R Z1658 u94 94),(R u121 Z2959 121),(R Z5296 u48 48),(R Z1658 u94 94)⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z2089 57),Z3860,(R Z5687 u48 48)⟩,⟨Z652,(R u62 Z2367 62),(R (R Z4971 u29 29) u93 93),Z5860⟩,⟨(R u71 Z1165 71),Z2706,(R Z5136 u84 84),(R (R Z7253 u11 11) u28 28)⟩,⟨(R u102 Z1744 102),(R u121 Z3048 121),(R (R (R Z5439 u27 27) u32 32) u117 117),(R u102 Z1744 102)⟩⟩,⟨⟨(R u65 Z430 65),(R Z2185 u122 122),(R Z4168 u84 84),(R Z5756 u115 115)⟩,⟨(R u1 Z823 1),Z2484,(R Z4998 u117 117),(R Z6208 u11 11)⟩,⟨(R u121 Z1276 121),(R u126 (R u102 Z2812 102) 126),(R (R Z5184 u84 84) u115 115),(R (R Z7594 u28 28) u47 47)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z5544 u29 29) u48 48) u93 93),(R (R Z1791 u3 3) u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1816 u115 115),(R u126 Z3202 126),(R (R Z5563 u29 29) u93 93)⟩,⟨(R u76 Z470 76),Z2220,(R (R (R Z4316 u27 27) u29 29) u93 93),(R Z5763 u115 115)⟩,⟨(R u65 Z849 65),(R Z2504 u104 104),Z5018,(R (R Z6236 u13 13) u16 16)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z2825,(R (R (R Z5222 u29 29) u32 32) u93 93),Z7729⟩⟩,⟨⟨(R u65 Z63 65),Z1859,Z3375,(R (R Z5591 u32 32) u48 48)⟩,⟨(R u76 Z573 76),Z2270,(R Z4462 u32 32),(R Z5792 u117 117)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z2612 u122 122),(R Z5043 u117 117),(R Z6701 u47 47)⟩,⟨Z1427,Z2922,Z5271,Z1427⟩⟩,⟨⟨(R Z190 u84 84),(R u102 Z1975 102),Z3784,(R (R (R Z5634 u32 32) u48 48) u117 117)⟩,⟨(R u76 Z593 76),(R u76 Z2288 76),(R Z4913 u84 84),Z5835⟩,⟨Z1079,Z2678,(R (R Z5119 u32 32) u84 84),Z6865⟩,⟨(R u65 Z1694 65),(R (R u121 Z2964 121) u122 122),(R (R (R (R Z5418 u27 27) u29 29) u32 32) u93 93),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z2119 121),Z3875,Z5695⟩,⟨(R Z703 u94 94),(R u126 Z2386 126),(R (R Z4976 u29 29) u93 93),(R Z5968 u13 13)⟩,⟨Z1195,(R (R Z2717 u84 84) u115 115),(R (R Z5158 u48 48) u84 84),(R (R (R Z7297 u13 13) u16 16) u28 28)⟩,⟨Z1753,(R (R Z3094 u28 28) u64 64),(R Z5486 u27 27),Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u40 Z1823 40),(R u126 Z3301 126),(R (R (R (R Z5568 u29 29) u48 48) u93 93) u117 117)⟩,⟨(R u90 (R u76 Z478 76) 90),Z2233,(R (R (R Z4396 u29 29) u48 48) u93 93),(R Z5768 u48 48)⟩,⟨(R u90 Z895 90),(R u57 Z2512 57),Z5023,(R Z6252 u13 13)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z5230 u29 29) u93 93) u115 115),(R Z7750 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1867 u104 104),Z3642,(R Z5609 u32 32)⟩,⟨(R u76 Z577 76),(R u76 Z2275 76),(R Z4564 u48 48),(R Z5799 u48 48)⟩,⟨Z974,Z2666,(R (R Z5068 u84 84) u115 115),(R Z6760 u11 11)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z2929 u104 104),(R Z5287 u115 115),(R u90 (R u76 Z1436 76) 90)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u71 Z2019 71),Z3827,(R (R Z5647 u32 32) u117 117)⟩,⟨(R u76 Z597 76),Z2332,Z4927,(R (R Z5844 u48 48) u115 115)⟩,⟨Z1114,Z2682,(R (R Z5124 u32 32) u84 84),Z6883⟩,⟨(R u65 Z1701 65),Z3018,(R (R (R Z5428 u27 27) u29 29) u93 93),(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 Z363 71),(R u121 Z2126 121),Z3881,(R Z5700 u115 115)⟩,⟨(R u76 Z797 76),(R u126 Z2393 126),(R (R Z4984 u32 32) u48 48),(R Z6036 u11 11)⟩,⟨Z1224,(R u62 Z2774 62),(R (R Z5172 u48 48) u84 84),(R (R Z7413 u16 16) u28 28)⟩,⟨(R u102 Z1757 102),(R Z3119 u122 122),(R (R (R Z5511 u29 29) u32 32) u93 93),(R u102 Z1757 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1828,(R u126 Z3305 126),(R (R (R (R Z5577 u29 29) u93 93) u115 115) u117 117)⟩,⟨(R u90 (R u76 Z482 76) 90),Z2239,(R (R Z4416 u29 29) u93 93),(R Z5772 u48 48)⟩,⟨(R u90 Z908 90),Z2560,(R Z5032 u117 117),(R Z6272 u13 13)⟩,⟨(R Z1390 u95 95),(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z5239 u32 32),Z7799⟩⟩,⟨⟨(R u65 Z71 65),(R u102 Z1898 102),Z3696,(R (R Z5613 u32 32) u117 117)⟩,⟨(R u76 Z585 76),Z2279,Z4684,(R (R Z5819 u48 48) u117 117)⟩,⟨Z986,Z2670,(R (R (R Z5097 u27 27) u84 84) u115 115),(R Z6829 u28 28)⟩,⟨(R (R Z1653 u94 94) u95 95),(R u121 Z2956 121),(R Z5292 u48 48),(R (R Z1653 u94 94) u95 95)⟩⟩,⟨⟨Z294,(R (R u40 (R (R (R Z2052 u8 8) u38 38) u39 39) 40) u48 48),Z3854,(R Z5667 u115 115)⟩,⟨(R (R Z649 u79 79) u93 93),Z2348,(R (R (R Z4952 u27 27) u29 29) u93 93),(R Z5854 u115 115)⟩,⟨(R Z1128 u94 94),Z2686,(R (R Z5133 u84 84) u115 115),(R (R Z7195 u11 11) u16 16)⟩,⟨Z1740,(R u63 (R u57 Z3029 57) 63),(R (R (R Z5436 u27 27) u32 32) u48 48),Z1740⟩⟩,⟨⟨(R u65 Z415 65),Z2159,(R (R Z4138 u32 32) u84 84),Z5753⟩,⟨(R u76 Z803 76),(R (R Z2451 u79 79) u127 127),Z4994,(R (R Z6176 u11 11) u16 16)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u62 Z2787 62),(R (R Z5178 u84 84) u115 115),(R Z7589 u28 28)⟩,⟨Z1773,(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),Z1773⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u40 Z1835 40),Z3335,(R (R (R Z5582 u29 29) u93 93) u117 117)⟩,⟨(R u76 Z523 76),Z2244,(R Z4446 u32 32),(R (R Z5779 u115 115) u117 117)⟩,⟨Z917,Z2602,(R (R Z5037 u48 48) u115 115),Z6468⟩,⟨(R u90 Z1421 90),(R u40 Z2897 40),(R Z5245 u32 32),Z7817⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u102 Z1971 102) u104 104),Z3775,(R (R Z5625 u32 32) u48 48)⟩,⟨(R u76 Z589 76),(R u76 Z2284 76),(R (R (R Z4907 u29 29) u84 84) u93 93),Z5825⟩,⟨(R (R Z1074 u93 93) u117 117),Z2674,(R (R (R (R Z5108 u29 29) u48 48) u84 84) u93 93),(R Z6846 u28 28)⟩,⟨Z1659,(R u121 Z2960 121),(R Z5299 u117 117),Z1659⟩⟩,⟨⟨(R u71 Z325 71),(R u57 Z2095 57),Z3861,(R (R Z5688 u48 48) u115 115)⟩,⟨Z680,(R u126 Z2377 126),(R (R (R Z4972 u29 29) u48 48) u93 93),(R (R Z5864 u115 115) u117 117)⟩,⟨(R u71 Z1167 71),Z2709,(R Z5149 u84 84),(R Z7274 u11 11)⟩,⟨Z1746,(R u121 Z3060 121),(R (R Z5440 u27 27) u32 32),Z1746⟩⟩,⟨⟨Z436,(R Z2186 u122 122),(R (R Z4172 u84 84) u115 115),(R Z5757 u117 117)⟩,⟨(R u65 Z840 65),Z2487,Z5012,(R Z6212 u11 11)⟩,⟨(R u121 Z1277 121),(R u126 Z2813 126),(R (R Z5185 u84 84) u115 115),(R Z7595 u28 28)⟩,⟨Z1802,(R u126 Z3195 126),(R (R (R Z5547 u29 29) u93 93) u117 117),Z1802⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12676 ok12676)
