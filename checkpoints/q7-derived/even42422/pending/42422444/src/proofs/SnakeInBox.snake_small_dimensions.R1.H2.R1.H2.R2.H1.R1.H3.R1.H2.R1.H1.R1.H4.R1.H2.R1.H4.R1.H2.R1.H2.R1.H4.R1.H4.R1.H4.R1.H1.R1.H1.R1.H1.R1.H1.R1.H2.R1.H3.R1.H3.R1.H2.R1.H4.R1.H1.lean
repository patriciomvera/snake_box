import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s40493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 4362346525) (lf 1117015862219309152) (lf 4362346525) (lf 4362346525)) (node (lf 15369543813) (lf 8265123232001670463546) (lf 15369543813) (lf 15369543813)) (node (lf 65428391780423) (lf 6124994653782087483412) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 900799099506311300) (lf 3539313) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663433) (lf 8412616103305648078876) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 1026943867054456918) (lf 15772278987) (lf 15772278987)) (node (lf 131407411994831) (lf 1044925283570057238) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940553) (lf 126453166161960) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 123151745466408) (lf 3959857203) (lf 3959857203)) (node (lf 14497235092) (lf 8191020976244990836744) (lf 14497235092) (lf 14497235092)) (node (lf 1007707) (lf 882806692772347936) (lf 1007707) (lf 1007707))) (node (node (lf 102815008792731) (lf 109960223064128) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 1117018059967332404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195679) (lf 909828288926007304) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 7969930279830390702118) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 123156108116112) (lf 85766202261532) (lf 123156108116112) (lf 123156108116112)) (node (lf 1035937878814244998) (lf 1035937872303685696) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 127008828350631) (lf 7674566191972782178324) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1206980094371930122) (lf 3416479) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 129205167055019) (lf 8486511165991677591580) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 9150639022727563657306) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 891813891356016662) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 123154631229492) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 100059853537332) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1044917586049024008) (lf 53332287348809) (lf 53332287348809)) (node (lf 16040845503) (lf 1044943975939096608) (lf 16040845503) (lf 16040845503))) (node (node (lf 15944730714125) (lf 128649974513675) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 1035927976698970166) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738600452128) (lf 1044943974328483848) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211559) (lf 8191291214212866113584) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1035913683047710748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039078920) (lf 1053965465221333056) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136355080093924) (lf 891813891221798932) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187979) (lf 85765396856843) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 126450682724392) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 720658411603361814) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 8781623039076013375510) (lf 991349) (lf 991349))) (node (node (lf 3691241495) (lf 100061329932299) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841239) (lf 109955995140148) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 7674566185375712411656) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 7453277329477995986980) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 1117002668079775816) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 8412697182392592056374) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 6493920523659648335884) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 127556637884486) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 8264979100320919928860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668971721) (lf 8634058121173113978952) (lf 128107668971721) (lf 128107668971721)) (node (lf 130857656139978) (lf 1044953870738587668) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1140957193) (lf 3489988619) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 1026922976333217832) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 6124949611188743929864) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 7969732118148251156512) (lf 2039929) (lf 2039929))) (node (node (lf 2214764553) (lf 900822184887795723) (lf 2214764553) (lf 2214764553)) (node (lf 16644513974) (lf 123151745466420) (lf 16644513974) (lf 16644513974)) (node (lf 6510321755) (lf 7969741112153366380552) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 7674638259462424887334) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 1026940571136852058) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715075) (lf 1008908577555349562) (lf 55530236715075) (lf 55530236715075)) (node (lf 55531981545509) (lf 1044919785340747788) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506491) (lf 1044957172494745668) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 1117018060974129252) (lf 4362346513) (lf 4362346513)) (node (lf 56630151028807) (lf 8412724206189379584058) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219110) (lf 7305586274501646270484) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 1333091880732508168) (lf 981870486714236956) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129207314800843) (lf 1035953265466703958) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 7969741119849947774998) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252833928) (lf 100059182432267) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 1008926169741606952) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 5903633718300100444168) (lf 52232775720983) (lf 52232775720983)) (node (lf 893021) (lf 972878685319921696) (lf 893021) (lf 893021))) (node (node (lf 120409073885339) (lf 5771886603) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548475) (lf 837769590544482358) (lf 1548475) (lf 1548475)) (node (lf 14967070879) (lf 127555697967112) (lf 14967070879) (lf 14967070879)) (node (lf 3326235) (lf 1071984265803972646) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 1026906483658653724) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 123151745466432) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 7305649324896429572116) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10537246853) (lf 3539325) (lf 10537246853) (lf 10537246853)) (node (lf 11879669901) (lf 8634103132980131954716) (lf 11879669901) (lf 11879669901)) (node (lf 7449747535) (lf 9150639026026098540640) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 127555698081814) (lf 1007667) (lf 1007667))) (node (node (lf 7748434236364146507923) (lf 128649974415367) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1008906378532012084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401673) (lf 6493947543058389352456) (lf 5973401673) (lf 5973401673)) (node (lf 140753462083774) (lf 1044949473497317408) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 51129237020685) (lf 109960491614280) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325111) (lf 8265042165009354391606) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179297) (lf 1044949471886704648) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326247) (lf 891817192172601406) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275589) (lf 819740898383806492) (lf 55528894275589) (lf 55528894275589)) (node (lf 110514274869385) (lf 1117018059967332416) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080077512) (lf 7305793440084505690132) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695889) (lf 900805692213133323) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 100059853537320) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 101165808132128) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 828753601236353050) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488019) (lf 1008906378532012043) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 125351036977204) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357895706) (lf 8781370829800298774536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 936849888569327652) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228692) (lf 123151745466379) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5570650179) (lf 8412724203990356328502) (lf 5570650179) (lf 5570650179)) (node (lf 7181459523) (lf 7305577262904345001996) (lf 7181459523) (lf 7181459523)) (node (lf 3424565) (lf 127557308973136) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 9150422815860589019164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7969930299079227113608) (lf 8634085142770878251080) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1071985919098699946) (lf 6493974572352735019030) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731785) (lf 9060220968) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 119852807749672) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 5534689829625983565832) (lf 6107619411) (lf 6107619411)) (node (lf 206716307144792) (lf 7305658338692754096160) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1261056276323024916) (lf 102260353220619) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 34638576050203) (lf 136347495612468) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 828755799051681800) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 855785095410728998) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 1117012562409111559) (lf 10805829783) (lf 10805829783)) (node (lf 13490495683) (lf 8043681238323460374586) (lf 13490495683) (lf 13490495683)) (node (lf 13134604257418382180388) (lf 1044923083875680268) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277119) (lf 1044953874094030918) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548883) (lf 3424585) (lf 548883) (lf 548883)) (node (lf 87046201075363972919820304) (lf 1117019160485757030) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98530627489893313900199942) (lf 8486529196882861523002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726957799) (lf 1044917586854330388) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1053928081825906716) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027415693) (lf 8412724223781565628506) (lf 14027415693) (lf 14027415693)) (node (lf 7315529777) (lf 7231916392896497319958) (lf 7315529777) (lf 7315529777))) (node (node (lf 1812127763) (lf 4295393291) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1117012562409111592) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907527) (lf 6493929528659879837704) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249001695) (lf 1044939577892519968) (lf 17249001695) (lf 17249001695))) (node (node (lf 6862900449933387776138) (lf 119856096297024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 8412553067204515938358) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 7305793433487435923464) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 127555698294832) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 819740897712701468) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 136347495612480) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076843046387410583718) (lf 7674593213570546450452) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253969) (lf 100064618266635) (lf 253969) (lf 253969)) (node (lf 12685025445) (lf 100059182432296) (lf 12685025445) (lf 12685025445)) (node (lf 6375989319) (lf 666607519493423112) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 7969876227838769135638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1946329093) (lf 136348502523956) (lf 1946329093) (lf 1946329093)) (node (lf 101717107957927) (lf 1116992771199516724) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 1044919785072312328) (lf 8120967257) (lf 8120967257)) (node (lf 17249018081) (lf 828753601907441700) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164982626875768844) (lf 1008916276754251848) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819292319) (lf 9150485880549023481910) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441441) (lf 1044957168468213768) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457321) (lf 909834889216999492) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 8264961085922410414108) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125705) (lf 1008916274136924232) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261609034) (lf 7969885233938512265236) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302663) (lf 1008892087498440732) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 1026920777309929512) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 127554489901094) (lf 6510223433) (lf 6510223433)) (node (lf 7986798647) (lf 936849887898239002) (lf 7986798647) (lf 7986798647))) (node (node (lf 100066162565254) (lf 1053942377691824182) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653869361651925142) (lf 109956934729780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 7453223270889304653832) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7969885242734605287460) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 126450683002891) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 8634103147273783115830) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 8191020978444014092300) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 7969930293024530235454) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2751537157) (lf 3285391) (lf 2751537157) (lf 2751537157)) (node (lf 127005875364007) (lf 1008892084880932892) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 8634112164368642523208) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7969714098252183502870) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 109960491499560) (lf 5436088337) (lf 5436088337)) (node (lf 4362477615) (lf 109956934729768) (lf 4362477615) (lf 4362477615)) (node (lf 1728659) (lf 6493920521460625080328) (lf 1728659) (lf 1728659)) (node (lf 141303956185305) (lf 828755800662294560) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 1008908577555300363) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 1053962166686400564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001951) (lf 7453277314084833198088) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 936849888703545382) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 1026943867054456839) (lf 12819095707) (lf 12819095707)) (node (lf 1646789) (lf 8633977048683239768122) (lf 1646789) (lf 1646789)) (node (lf 128108474179749) (lf 891813890684928012) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 1044957173300052048) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 1008894837821505680) (lf 1117021359777448042) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 109956934729792) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805324288167) (lf 6493974571253223391252) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 8486484144393913319452) (lf 15772016811) (lf 15772016811)) (node (lf 114362766885004) (lf 8486529214475047567450) (lf 114362766885004) (lf 114362766885004)) (node (lf 202317387923504) (lf 1044931880639922198) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10403094675) (lf 5771788299) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1117018059967332392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038939215151126) (lf 7453160220494521352200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248805055) (lf 1044942876427452448) (lf 17248805055) (lf 17248805055))) (node (node (lf 1286173) (lf 125351036977163) (lf 1286173) (lf 1286173)) (node (lf 35738356211743) (lf 100061330014262) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332555735073) (lf 1044942874816839688) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195173) (lf 7674737344151785357360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 85767678754844) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 1053962166686400576) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608659657) (lf 7305703368091958116372) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385055) (lf 126452897726475) (lf 385055) (lf 385055)) (node (lf 96768433094796) (lf 5771788328) (lf 96768433094796) (lf 96768433094796)) (node (lf 14027448519) (lf 720650715021967368) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 1044943975268007958) (lf 1859795) (lf 1859795))) (node (node (lf 85771907383428) (lf 100059853537291) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 1008908577555300404) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 828750301493461000) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 8191102056431446442020) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 1053952271081603083) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 1035927976699150390) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564909216) (lf 5903624713299868942348) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244331) (lf 909835988728627270) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 56627600613411) (lf 9150404801462079504412) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912455598217) (lf 1117002666804428872) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962059) (lf 7969930269934786052116) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 1053928081825431563) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 900822184887795752) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 127556637384774) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 1044949473094664218) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972877333) (lf 102263641604154) (lf 5972877333) (lf 5972877333)) (node (lf 1515702) (lf 1035937872303685684) (lf 1515702) (lf 1515702)) (node (lf 122060489244826) (lf 6494001586253917896712) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244301) (lf 1071984265669754916) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 136347495612427) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 9150639002936354357302) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 828744804203675660) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 1044946177378304068) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899282953) (lf 3408241) (lf 4899282953) (lf 4899282953)) (node (lf 1035927981531652230) (lf 1116978477548437532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175328519692063694858) (lf 1026940568519524438) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030076833871) (lf 6125057705276382412822) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879456909) (lf 123154362794024) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 1035937872303685672) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14564352149) (lf 7305577260705321746440) (lf 14564352149) (lf 14564352149)) (node (lf 1153058410315186360) (lf 7674638256163890004000) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85231410240267290920763402) (lf 1053944574500093963) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 1053965465221333044) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393488019486) (lf 1044931879700398088) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424537) (lf 1071957877524906022) (lf 3424537) (lf 3424537))) (node (node (lf 14966841503) (lf 1053965467167572064) (lf 14966841503) (lf 14966841503)) (node (lf 13490495621) (lf 1026922976333447226) (lf 13490495621) (lf 13490495621)) (node (lf 125909249589412) (lf 7674737324360576057356) (lf 125909249589412) (lf 125909249589412)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 1035953265466703883) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 8412697184591615311930) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 6493929535256949604372) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 109960357789828) (lf 3359091) (lf 109960357789828) (lf 109960357789828)) (node (lf 26940786647049) (lf 8486403079600620503068) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698504387) (lf 1035951066443415638) (lf 14698504387) (lf 14698504387)) (node (lf 16040943823) (lf 6494001593950499291158) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879587985) (lf 128652189450280) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 125351037157416) (lf 3557187619) (lf 3557187619)) (node (lf 14094467220) (lf 1044916486537379848) (lf 14094467220) (lf 14094467220)) (node (lf 1007675) (lf 891813892027105312) (lf 1007675) (lf 1007675))) (node (node (lf 120407194837147) (lf 109955995140107) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844155546) (lf 1053968763756265524) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321423) (lf 936849886690279432) (lf 15101321423) (lf 15101321423)) (node (lf 3244315) (lf 1044949473899970598) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 900805692213231644) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 1053952271081603136) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805726941383) (lf 7969714097152671875092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10537279629) (lf 3441021) (lf 10537279629) (lf 10537279629)) (node (lf 129205167022243) (lf 8634085118581622439964) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 8634103170363527299168) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 936849887629803542) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 125351036878859) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 900819985864507444) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 8781325793804024987656) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753999085790) (lf 7674755349754201849888) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 51129237069845) (lf 136348502523968) (lf 51129237069845) (lf 51129237069845)) (node (lf 11732412989545260630046) (lf 1053942375476887606) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738332016672) (lf 1044946173351772168) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227943) (lf 1044949474571059248) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 1053928081825628188) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 1117015860944044096) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 936849887495585812) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187975) (lf 837755296490422283) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 128649974415400) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 101165137092630) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 7674566195271317061658) (lf 958565) (lf 958565))) (node (node (lf 5838725143) (lf 100064886964278) (lf 5838725143) (lf 5838725143)) (node (lf 100617327796375) (lf 5771886644) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 7969714090555602108424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7969786163542802956324) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638221) (lf 119855827861590) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 8486484158687564480566) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 828743704692031500) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 936859785516154954) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3539303) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 8412553052910864777244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013001) (lf 9150566955237920948296) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857656139946) (lf 1044957169273520148) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 2214731789) (lf 100064618266664) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 1053944574500093992) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 7305541231908302716936) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583256) (lf 1044925284241145888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972959253) (lf 900822189384204346) (lf 5972959253) (lf 5972959253)) (node (lf 2031801) (lf 125351037157428) (lf 2031801) (lf 2031801)) (node (lf 6241869853) (lf 8191102041038283653128) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 7969786164642314584102) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 1035947767908483083) (lf 6375596055) (lf 6375596055)) (node (lf 1459205866317692932) (lf 1026922976333267002) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13134604257418382426180) (lf 6493974566855176880140) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522875) (lf 7969930297422576746566) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 286731) (lf 286731)) (node (lf 6509830161) (lf 1117018059967332363) (lf 6509830161) (lf 6509830161)) (node (lf 56630687899719) (lf 8486511182484352008250) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777123) (lf 7674521155976508391444) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 1333091880732491784) (lf 1008892084881113116) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314768067) (lf 1117018059967332438) (lf 129207314768067) (lf 129207314768067)) (node (lf 1076488969238724782) (lf 8191102048734865047574) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 102263641554996) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1026940568519524392) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 6051207670890045292552) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711434936395595868) (lf 999900283084193824) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 120407194820755) (lf 9328836672) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107357) (lf 837769592020877366) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 1071957875511640072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375389) (lf 127555698245674) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 1035913683047612444) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 125351037157440) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 7674584206371291693076) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10537246853) (lf 3383707) (lf 10537246853) (lf 10537246853)) (node (lf 12684976293) (lf 9150611967044938924060) (lf 12684976293) (lf 12684976293)) (node (lf 5302214727) (lf 9150621013826612281444) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1071957876451164182) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 128651921014836) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 1026920777309929524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901719) (lf 828747002958528520) (lf 8120901719) (lf 8120901719)) (node (lf 135255903944894) (lf 8191327234213792120864) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10477894764999764770828) (lf 981894675969933319) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819325103) (lf 8412616117599299239990) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 8191327221019652587528) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375401) (lf 999903583229689918) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 10773132748219717271556) (lf 7379517370382741323804) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 119311039013063) (lf 1117019159478976576) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925227) (lf 7674728321559367811092) (lf 1925227) (lf 1925227))) (node (node (lf 1302667) (lf 900805696709787676) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 900819985864507432) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 101165808181280) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 828755800259641370) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 1035927978913873974) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 126450682822708) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 6125057697579801018376) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 127555698196516) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413228684) (lf 125353386082390) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7453151215494289850380) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 127557845844056) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 900805692213428252) (lf 100617059360931) (lf 100617059360931)) (node (lf 8560226109437932765320) (lf 9150593976835685220424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893035) (lf 828750302432985110) (lf 893035) (lf 893035))) (node (node (lf 3288473609) (lf 109955994943495) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 123151745286184) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 5903624711100845686792) (lf 5839151171) (lf 5839151171)) (node (lf 141303956300009) (lf 7969741125347505913888) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1261056275651919880) (lf 981886979388424203) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11585104751532957909034) (lf 1008926169741606964) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034775) (lf 828759097586614280) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 882806693175001126) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 1117012563415990362) (lf 12819112095) (lf 12819112095)) (node (lf 1614019) (lf 8265042167208377647162) (lf 1614019) (lf 1614019)) (node (lf 128108474425541) (lf 828753600296828940) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309887) (lf 1044957172628963398) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 548899) (lf 548899)) (node (lf 123705863954589) (lf 1117019159478976523) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 9150611983537613340730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 1044919785877618708) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 10994736881380318601226) (lf 1116978477548617756) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 13624713357) (lf 8486511200076538052698) (lf 13624713357) (lf 13624713357)) (node (lf 202317522370640) (lf 7305703369191469744150) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 3422740499) (lf 109960223064116) (lf 3422740499) (lf 3422740499)) (node (lf 837769598262853778) (lf 1026943867054456872) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641372183) (lf 828744803935240200) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249001663) (lf 7305793446681575456800) (lf 17249001663) (lf 17249001663))) (node (node (lf 8043492070650799079562) (lf 123154362794048) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244527) (lf 8633913996089433210934) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332689952801) (lf 7674728314962298044424) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522845) (lf 1071957878195994672) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 837755296490618908) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1008926169741606976) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 7969741118750436147220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647185) (lf 102263641554955) (lf 647185) (lf 647185)) (node (lf 12685025421) (lf 102258474123304) (lf 12685025421) (lf 12685025421)) (node (lf 7449731143) (lf 666607519896076296) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1044942875756363798) (lf 2023651) (lf 2023651))) (node (node (lf 3557007381) (lf 136347495333899) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091751) (lf 900822184887795764) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 6051252706886319079432) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 7305658340891777351716) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 1026930675263766600) (lf 88521223397525) (lf 88521223397525)) (node (lf 860289795624386718) (lf 981884780365398070) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345375905) (lf 1071984263790706696) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522857) (lf 936856486981271620) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 125355399856260) (lf 8412535038512355262492) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147913) (lf 1026930672914841672) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261609002) (lf 8191246162823429537812) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433735) (lf 1008892084880637963) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 1053942375476805672) (lf 7449468967) (lf 7449468967)) (node (lf 5436416017) (lf 127555160989744) (lf 5436416017) (lf 5436416017)) (node (lf 7986667575) (lf 127555698114586) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 1116992772206690358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 981894675969933364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 7969732104954111623176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 1044943976207532068) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 126453166162006) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 9150611981338590085174) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 1044916486805815308) (lf 15772475619) (lf 15772475619)) (node (lf 3408183) (lf 7674737355146901635140) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899020805) (lf 3309935) (lf 4899020805) (lf 4899020805)) (node (lf 819750800901554310) (lf 1026906483658850332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 9150620998433449492552) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960551) (lf 8191075027137100775446) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436219409) (lf 9060401192) (lf 5436219409) (lf 5436219409)) (node (lf 35737416572945) (lf 981894675969933352) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698569923) (lf 828743704423596040) (lf 14698569923) (lf 14698569923)) (node (lf 141303956185273) (lf 828759099197227040) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50029859676187) (lf 1008908580441292858) (lf 50029859676187) (lf 50029859676187)) (node (lf 105016045559963) (lf 1117012562409111604) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 7674638242969750470664) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 972878685722574886) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 1026943869403299936) (lf 14966579355) (lf 14966579355)) (node (lf 15369576645) (lf 9150485882748046737466) (lf 15369576645) (lf 15369576645)) (node (lf 127558718603460) (lf 936849886958714892) (lf 127558718603460) (lf 127558718603460)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (node (lf 123156108132508) (lf 85765396955164) (lf 123156108132508) (lf 123156108132508)) (node (lf 127007486189767) (lf 981894675969933376) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 828750302298767380) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550758563) (lf 8634058096983858167836) (lf 12550758563) (lf 12550758563)) (node (lf 13960298636) (lf 8634103167064992415834) (lf 13960298636) (lf 13960298636)) (node (lf 1007733) (lf 8781442895090918227990) (lf 1007733) (lf 1007733))) (node (node (lf 12013707411) (lf 9328836660) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 1117019159478976552) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103367511405016791359471638) (lf 7674521149379438624776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577847519) (lf 7674737335355692335136) (lf 16577847519) (lf 16577847519))) (node (node (lf 18143888236565) (lf 126452897726528) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148511) (lf 981884780365217846) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287299617) (lf 7674737322161552801800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 7969885249331675054128) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 981870486713958428) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1117012562409111616) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 7674638249566820237332) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647199) (lf 136348502523915) (lf 647199) (lf 647199)) (node (lf 103365905563788) (lf 119852807651368) (lf 103365905563788) (lf 103365905563788)) (node (lf 14966989007) (lf 972852294557827080) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 7969930271034297679894) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 900819990092513334) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1026922976333217844) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 7231844327605877866504) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 1044926384021225508) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186389) (lf 1117002666804314119) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 1053942375477067830) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564843680) (lf 6051198665889813790732) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260715) (lf 936857586492899398) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 837755296893321244) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906181) (lf 8265123239698251857992) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411962027) (lf 8191291198819703324692) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 102260353220648) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 5460866824533992112136) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 6125057710773940551712) (lf 2023655) (lf 2023655))) (node (node (lf 2214780937) (lf 102258876825611) (lf 2214780937) (lf 2214780937)) (node (lf 16644513974) (lf 1053952271081603124) (lf 16644513974) (lf 16644513974)) (node (lf 122060489179290) (lf 828753600028393480) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260685) (lf 828755801064947750) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 1008926169741606923) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 900822184887844922) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 7305586270103599759372) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 7969930296323065118788) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605864921497911300) (lf 3441009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 900805693153017884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 1035947767908483158) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 6493992586751244533782) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14026940557) (lf 125351036780555) (lf 14026940557) (lf 14026940557)) (node (lf 11879694480) (lf 1053952271081603112) (lf 11879694480) (lf 11879694480)) (node (lf 14161584277) (lf 7453151213295266594824) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315055288) (lf 7969786161343779700768) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85232590831888008332066826) (lf 1116994971229945914) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 1117015860944044084) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913148743045081579550) (lf 8781442887394336833544) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490073) (lf 7674737338654227218470) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 1053965465221333003) (lf 1318945) (lf 1318945)) (node (lf 1876165) (lf 1035930175722405946) (lf 1876165) (lf 1876165)) (node (lf 127558718357668) (lf 7969885229540465754124) (lf 127558718357668) (lf 127558718357668)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 53328528777233) (lf 1053967666190827620) (lf 53328528777233) (lf 53328528777233)) (node (lf 47833655337027) (lf 8634058113476532584506) (lf 47833655337027) (lf 47833655337027)) (node (lf 65427854647335) (lf 828744804740546580) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 109960827576454) (lf 3391859) (lf 109960827576454) (lf 109960827576454)) (node (lf 1333091880732508196) (lf 8633977032190565351452) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15772246211) (lf 1053965465221333078) (lf 15772246211) (lf 15772246211)) (node (lf 16040943791) (lf 828753600967917590) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027071633) (lf 136348502523944) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 126450683002920) (lf 3557187603) (lf 3557187603)) (node (lf 14497120404) (lf 8781316786604770230280) (lf 14497120404) (lf 14497120404)) (node (lf 1007725) (lf 909828290536620064) (lf 1007725) (lf 1007725))) (node (node (lf 102814874558611) (lf 109960491499584) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 1117019159478976564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321375) (lf 972878683709308936) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 8191327237512327004198) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 981870486713860124) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 1117002666804314176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 8191075026037589147668) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10537279629) (lf 3473789) (lf 10537279629) (lf 10537279629)) (node (lf 8633913991695749628042) (lf 9150593952646429409308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 9150612004428334268512) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 972878684648833046) (lf 1007715) (lf 1007715))) (node (node (lf 12013756563) (lf 126452897726516) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 100061329932340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510288983) (lf 5903651732698609958920) (lf 6510288983) (lf 6510288983)) (node (lf 140753999085758) (lf 7969930276531855818784) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 18143888187405) (lf 136347495432203) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 900819986804178998) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944727638820388896) (lf 7969930263337716285448) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260711) (lf 1044953872617635888) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 1116978477548339228) (lf 55528894275619) (lf 55528894275619)) (node (lf 119310502125765) (lf 1035953265466703936) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117020816129425608) (lf 972878684514615316) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302673) (lf 85766202163211) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 136347495333928) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 972859991139221526) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 7969714100451206758426) (lf 958517) (lf 958517))) (node (node (lf 5838921751) (lf 981884780365135883) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 119852807749684) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 8191075019440519381000) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 8191147092427720228900) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 119856096297046) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570617411) (lf 8634058111277509328950) (lf 5570617411) (lf 5570617411)) (node (lf 6778806339) (lf 7010429357724455305228) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 972891881070067792) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 8486340029205837201436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035209) (lf 8412724213885960978504) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857655943338) (lf 6051252714582900473878) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288473613) (lf 100059182333963) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 109955995140136) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 7674476113383164837896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161204) (lf 6494001599448057430048) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5972860937) (lf 102260353220615) (lf 5972860937) (lf 5972860937)) (node (lf 1531963) (lf 126450683002932) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 1044926382142177288) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 1044931881713664038) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 1035947770391609434) (lf 6375858207) (lf 6375858207)) (node (lf 11953940559313576148996) (lf 1116994970222854202) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426148) (lf 828750301761896460) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211583) (lf 1044949476047454278) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 6510092321) (lf 1117018061242564708) (lf 6510092321) (lf 6510092321)) (node (lf 56630687883331) (lf 8634085135074296856634) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608643271) (lf 7969669061156398088212) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1026906483659030556) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 1117019159478976598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449976881) (lf 1044926383081701398) (lf 7449976881) (lf 7449976881))) (node (node (lf 1812111379) (lf 102258474123275) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1035947767908483112) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 6124994647185017716744) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105533) (lf 127555698163744) (lf 2105533) (lf 2105533))) (node (node (lf 120409073901723) (lf 119855827861568) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548445) (lf 8043618185729653817398) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 7969849198544423469064) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 891813893100847152) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 1053928081825529884) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 126450683002944) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 828753600833699860) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155205) (lf 9060024331) (lf 1155205) (lf 1155205)) (node (lf 11476967565) (lf 9150620974244193681436) (lf 11476967565) (lf 11476967565)) (node (lf 6375989323) (lf 9150639028225121796196) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7305793441184017317910) (lf 811059) (lf 811059))) (node (node (lf 3556941843) (lf 128649974415371) (lf 3556941843) (lf 3556941843)) (node (lf 11437512784544503480342) (lf 1035927976698888244) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769417) (lf 7305604282303086018568) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105593) (lf 1044953871543894048) (lf 2105593) (lf 2105593))) (node (node (lf 10478164982626875818004) (lf 981894675969933323) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819325087) (lf 8486403093894271664182) (lf 12819325087) (lf 12819325087)) (node (lf 141302345441489) (lf 1044953869933281288) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408169) (lf 127556101013566) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 819740899860201500) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035271) (lf 1117021358502264896) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076604459) (lf 7453376399873705295892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 85767678558219) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 981884780365135912) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 972865488697360416) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 882806692369694746) (lf 8121147447) (lf 8121147447))) (node (node (lf 86871553228934) (lf 1035927976698888203) (lf 86871553228934) (lf 86871553228934)) (node (lf 7010591510958326464662) (lf 128649974513716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 6493992579054663139336) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 1044942876695887908) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 125351037157387) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 9150593966940080570422) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 7674512144379207122956) (lf 15772459235) (lf 15772459235)) (node (lf 3506485) (lf 127558248497246) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 85767678853148) (lf 127005338427555) (lf 127005338427555)) (node (lf 8560262138234951729288) (lf 8634103157169387765832) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742821) (lf 7305631311597431685142) (lf 7315742821) (lf 7315742821))) (node (node (lf 5435957257) (lf 109960223064104) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622121) (lf 125351036977192) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794259) (lf 6051198663690790535176) (lf 1794259) (lf 1794259)) (node (lf 136905775456473) (lf 8191102054232423186464) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1261056276323024904) (lf 1008908577555300359) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 11585104751532957909018) (lf 1026940568519524404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034767) (lf 7231916385199915925512) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 891813892429758502) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 1117012562409111563) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 8412616119798322495546) (lf 15369543875) (lf 15369543875)) (node (lf 128108474425509) (lf 828755799320117260) (lf 128108474425509) (lf 128108474425509)) (node (lf 3350935) (lf 1044949476315889738) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 1117019160754192486) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 9150620990736868098106) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 6051252713483388846100) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 8265123215508996046876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027366541) (lf 8634085152666482901082) (lf 14027366541) (lf 14027366541)) (node (lf 202317522370608) (lf 7674638250666331865110) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 5570224147) (lf 109960491499572) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461703204) (lf 1117015860944044072) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 65426780905495) (lf 7231799291609604079624) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248936159) (lf 7674728328156437577760) (lf 17248936159) (lf 17248936159))) (node (node (lf 8043618172539944263818) (lf 123151745286155) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244511) (lf 9150422830154240180278) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332555800657) (lf 7969876220142187741192) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178785) (lf 7305793455477668479024) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 85766202359836) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 1026940568519524416) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 1044926382947483668) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 109960223064075) (lf 385035) (lf 385035)) (node (lf 12684927117) (lf 4295393320) (lf 12684927117) (lf 12684927117)) (node (lf 7449862223) (lf 675614718748180488) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 7674737329858134196246) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 136348770959412) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091735) (lf 102260353220660) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 6125039683181291503624) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 7674593222366639472676) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 1026930675532202056) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 1008906378532274230) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564909264) (lf 5534689831825006821388) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162411) (lf 999906881764573252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8486322014807327686684) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 1035937872303800392) (lf 119311039013061) (lf 119311039013061)) (node (lf 109412288176133265261412394) (lf 1044943975133790228) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695879) (lf 1026906483658555403) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 1116992771199516712) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 108864000188486) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040055) (lf 1044942876024799258) (lf 2040055) (lf 2040055))) (node (node (lf 2214780949) (lf 1116992771199516683) (lf 2214780949) (lf 2214780949)) (node (lf 9076653869361651826838) (lf 1008916274136809524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 8191093033839028895752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 7969930278730879074340) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 128649974693899) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 8634112154473037873206) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 8781316788803793485836) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 7969885260326791331908) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2751602697) (lf 3342703) (lf 2751602697) (lf 2751602697)) (node (lf 1035923583015338118) (lf 1035913683047809052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 9150639012831959007304) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 1044923084546768918) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940489) (lf 5771689995) (lf 9731940489) (lf 9731940489)) (node (lf 4362477609) (lf 1008916274136809512) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 7010429355525432049672) (lf 14698569875) (lf 14698569875)) (node (lf 136904835801273) (lf 7231916398394055458848) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738724379) (lf 1026922976333217803) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648939) (lf 1026943867054456884) (lf 103916399648939) (lf 103916399648939)) (node (lf 105784551419033653416149022) (lf 7969786148149640167432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 999900283486847014) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 13490495621) (lf 981886979388653626) (lf 13490495621) (lf 13490495621)) (node (lf 127558718603428) (lf 999900281742016524) (lf 127558718603428) (lf 127558718603428)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 1008894837821505680) (lf 819740897712603164) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927851487757353094) (lf 1008916274136809536) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526599) (lf 7231844334202947633172) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15771984035) (lf 9150566931048665137180) (lf 15771984035) (lf 15771984035)) (node (lf 13557596300) (lf 9150612001129799385178) (lf 13557596300) (lf 13557596300)) (node (lf 1007735) (lf 855785094336987158) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 119852807651339) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1117021358502264872) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 7969669054559328321544) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577847487) (lf 7969885240535582031904) (lf 16577847487) (lf 16577847487))) (node (node (lf 18143888236557) (lf 126450682822667) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 1008906378532094006) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738600517712) (lf 7969885227341442498568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309861) (lf 1044943977012838448) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 1008892084880834588) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473106039095364) (lf 1026943867054456896) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136904835899593) (lf 7969786154746709934100) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 647215) (lf 85770966990876) (lf 647215) (lf 647215)) (node (lf 103365502861452) (lf 123151745187880) (lf 103365502861452) (lf 103365502861452)) (node (lf 16040730831) (lf 666609718516678668) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 8191327228716233981974) (lf 1728691) (lf 1728691))) (node (node (lf 3691175955) (lf 100061329932295) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669463) (lf 1053944574500094004) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007624) (lf 7305631303900850290696) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293443) (lf 828759099465662500) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186381) (lf 1117002667811340360) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 1116992771199778870) (lf 1597507) (lf 1597507)) (node (lf 1153045214162190496) (lf 6124985642184786214924) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309867) (lf 972886383511928902) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 7379535384781250838556) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502109321) (lf 8412697192288196706376) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411765419) (lf 1044949472692011028) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7600842271574581133446) (lf 1116978477548142603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 981886979388424232) (lf 16040468655) (lf 16040468655)) (node (lf 15101206729) (lf 5534653800828964536328) (lf 15101206729) (lf 15101206729)) (node (lf 2023607) (lf 6493992592248802672672) (lf 2023607) (lf 2023607))) (node (node (lf 5972959255) (lf 900822184887795719) (lf 5972959255) (lf 5972959255)) (node (lf 16644513974) (lf 1117002666804314164) (lf 16644513974) (lf 16644513974)) (node (lf 120410617757850) (lf 7305658325498614562824) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293453) (lf 828759099599880230) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 1008926172627337306) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 102260353269818) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 7969669056758351577100) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440955) (lf 1044949475913236548) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663461) (lf 8043681221830785957916) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198019) (lf 1053962166686400598) (lf 13893198019) (lf 13893198019)) (node (lf 13503516619794991923246) (lf 7305649325995941199894) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715081) (lf 125353654517800) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 1117002666804314152) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 7674512142180183867400) (lf 14564237461) (lf 14564237461)) (node (lf 1121531562716496056) (lf 1044931881311010848) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85232590957989897477251082) (lf 1116994970222805003) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816351084699) (lf 1035953265466703924) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195727) (lf 882806691161735176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522841) (lf 7969885243834116915238) (lf 3522841) (lf 3522841))) (node (node (lf 4362346527) (lf 1117015861950873696) (lf 4362346527) (lf 4362346527)) (node (lf 1613957) (lf 1053944574500323386) (lf 1613957) (lf 1613957)) (node (lf 1892455) (lf 5903633724897170210836) (lf 1892455) (lf 1892455)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 1053967664244621323) (lf 53330676293661) (lf 53330676293661)) (node (lf 56629748359235) (lf 9150566947541339553850) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400242012121219142) (lf 7231799298206673846292) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1138699) (lf 3473779) (lf 1138699) (lf 1138699)) (node (lf 1333088032240467976) (lf 9150485866255372320796) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15772377291) (lf 1117015860944044118) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 7305658333195195957270) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 100064618266676) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 136347495612456) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 5682272789415183171592) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007709) (lf 936849888300892192) (lf 1007709) (lf 1007709))) (node (node (lf 120407060603027) (lf 9060401216) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 1117021358502264884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 999900281473581064) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 1044953871946547238) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 1008892084880736284) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 119852807929920) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 1044923084412551188) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187981) (lf 3506557) (lf 1187981) (lf 1187981)) (node (lf 11879669925) (lf 8486529180390187106332) (lf 11879669925) (lf 11879669925)) (node (lf 6376005711) (lf 9150621011627589025888) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 999900282413105174) (lf 1007699) (lf 1007699))) (node (node (lf 14161240211) (lf 126450682724363) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 981884780365135924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 6125012661583527231496) (lf 66526426882121) (lf 66526426882121)) (node (lf 140753998954686) (lf 8191291205416773091360) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 51129505521685) (lf 109960223178824) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015911309471) (lf 8043681236124437119030) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179345) (lf 8191291192222633558024) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 1071984266475061296) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 6863008536317934354460) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147973) (lf 1053967664244621376) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 1044939577087213588) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433745) (lf 900805692213133319) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 837769590141796392) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 909811795379175450) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 1044923084815204378) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 1008906381149601846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 123151745286196) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961242) (lf 1044923083607244808) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 1044931881579446308) (lf 3514795) (lf 3514795))) (node (node (lf 720662262378037388) (lf 123154362794070) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644359235) (lf 9150566945342316298294) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 7231790286609372577804) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 999913478834339920) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 8633913981795782049820) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107668906121) (lf 8486511190180933402696) (lf 128107668906121) (lf 128107668906121)) (node (lf 129207784521898) (lf 6125039690877872898070) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5435957261) (lf 102258474024971) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 5771886632) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7969624018563054534664) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 828753601639006240) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972959241) (lf 102263641784378) (lf 5972959241) (lf 5972959241)) (node (lf 34638576115755) (lf 128649974693940) (lf 34638576115755) (lf 34638576115755)) (node (lf 1567305453124927516) (lf 6494019600652427411464) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3260687) (lf 8781442903887011250214) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 1053962166686400523) (lf 10805829787) (lf 10805829787)) (node (lf 13490495683) (lf 900822185827434554) (lf 13490495683) (lf 13490495683)) (node (lf 13134604253569890156580) (lf 7969714092754625363980) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244351) (lf 8191327255104513048646) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 1053968763756265483) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687948871) (lf 9150593969139103825978) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643239) (lf 8191029990041315360788) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 1035913683047989276) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027415749) (lf 1117021358502264918) (lf 14027415749) (lf 14027415749)) (node (lf 7449747505) (lf 828759098526138390) (lf 7449747505) (lf 7449747505))) (node (node (lf 5570207763) (lf 9060220980) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 1053962166686400552) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 6272568599774962565128) (lf 47834326425623) (lf 47834326425623)) (node (lf 2097340) (lf 1071957877122252832) (lf 2097340) (lf 2097340))) (node (node (lf 120409073868947) (lf 119852807749643) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 8264979114614571089974) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1044939576281907208) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440925) (lf 936849889374634032) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 1116978477548240924) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 128649974693952) (lf 48933703852103) (lf 48933703852103)) (node (lf 8781695141208057757862) (lf 7305658332095684329492) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1286285) (lf 9060122635) (lf 1286285) (lf 1286285)) (node (lf 12684976269) (lf 9150638988642703196188) (lf 12684976269) (lf 12684976269)) (node (lf 7449731147) (lf 9150639029324633423974) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 7674728322658879438870) (lf 679987) (lf 679987))) (node (node (lf 29139004465171) (lf 128652189450292) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091763) (lf 1053942375476805684) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288969) (lf 7969687068957837836296) (lf 6510288969) (lf 6510288969)) (node (lf 2105569) (lf 8781623044573571514400) (lf 2105569) (lf 2105569))) (node (node (lf 10478164982626875817996) (lf 981894679258415176) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819292335) (lf 8633977046484216512566) (lf 12819292335) (lf 12819292335)) (node (lf 123709622460577) (lf 8781623031379431981064) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424553) (lf 891820490707484740) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 15369281699) (lf 8043600157037493141532) (lf 15369281699) (lf 15369281699)) (node (lf 128107668906183) (lf 981894675970048072) (lf 128107668906183) (lf 128107668906183)) (node (lf 58830516477995) (lf 7674737328758622568468) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 981870486713761803) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1008906378532012072) (lf 7449468971) (lf 7449468971)) (node (lf 6510223439) (lf 127554087247904) (lf 6510223439) (lf 6510223439)) (node (lf 7986798679) (lf 891813891624452122) (lf 7986798679) (lf 7986798679))) (node (node (lf 100065692762246) (lf 1053942377423388726) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 136347495432244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 828752500516749320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413179532) (lf 126452897726550) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 7969660049559096819724) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 7969885257028256448574) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3260783) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 981870486714056732) (lf 127005875298467) (lf 127005875298467)) (node (lf 8560262142083443753096) (lf 9150611991234194735176) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 893029) (lf 7674566193072293806102) (lf 893029) (lf 893029))) (node (node (lf 3288604689) (lf 109955994943499) (lf 3288604689) (lf 3288604689)) (node (lf 3288719401) (lf 128649974513704) (lf 3288719401) (lf 3288719401)) (node (lf 1728707) (lf 6124985639985762959368) (lf 1728707) (lf 1728707)) (node (lf 136905775456441) (lf 1044926383752790048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1261056276323008520) (lf 1008908580172857402) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 11585104751532957843482) (lf 1035947767908483124) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001999) (lf 7305703361494888349704) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 909828290939273254) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 8486403096093294919738) (lf 15369543875) (lf 15369543875)) (node (lf 125909316706469) (lf 828759097855049740) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 1044953874765119568) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 88521290514576) (lf 1117021358502264843) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 9150639005135377612858) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288199) (lf 6125039689778361270292) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1663115) (lf 3539321) (lf 1663115) (lf 1663115)) (node (lf 12550791339) (lf 8412697168098940895260) (lf 12550791339) (lf 12550791339)) (node (lf 13960298692) (lf 9150593986731289870426) (lf 13960298692) (lf 13960298692)) (node (lf 202317522141232) (lf 7969786155846221561878) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10134659219) (lf 9060401204) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1053967664244621352) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 103367511432038939215151174) (lf 7305586267904576503816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248936127) (lf 8191237162221244547104) (lf 17248936127) (lf 17248936127))) (node (node (lf 8043618172539877081226) (lf 125353386082368) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211759) (lf 900819985864589366) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332555800609) (lf 8191237149027105013768) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277089) (lf 7674728336952530599984) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3178845) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 900805692213329948) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 1035947767908483136) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 828755799856988180) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385031) (lf 9060401163) (lf 385031) (lf 385031)) (node (lf 103365905563812) (lf 109955995041832) (lf 103365905563812) (lf 103365905563812)) (node (lf 14027448523) (lf 675614719150833672) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 7969885235038023893014) (lf 2023603) (lf 2023603))) (node (node (lf 10537312389) (lf 100064618348598) (lf 10537312389) (lf 10537312389)) (node (lf 135802505339063) (lf 981886979388424244) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 6493974564656153624584) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 7969741127546529169444) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 1035937872303685643) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028272) (lf 1026920777310191670) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 5682263784414951669772) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195179) (lf 127556503666756) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 30239321546787) (lf 8633895967397272535068) (lf 30239321546787) (lf 30239321546787)) (node (lf 128107132035269) (lf 1053952271081717832) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288167125515646877738) (lf 7674755343157132083220) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 102258876825640) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 122058139721822) (lf 14027448521) (lf 14027448521)) (node (lf 16712130791) (lf 1044943975536443418) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675913) (lf 1116992772475125814) (lf 1543675913) (lf 1543675913)) (node (lf 9076653868811560468630) (lf 1026930672914726964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 1044925282630533128) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195149) (lf 1044949473765752868) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 136348502523990) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 9150620988537844842550) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 6493929530858903093260) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 1044943978355015748) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899086345) (lf 3375473) (lf 4899086345) (lf 4899086345)) (node (lf 1035927981061849222) (lf 1053928081825726492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 1008926169741606998) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960495) (lf 8781370837496880168982) (lf 7449960495) (lf 7449960495))) (node (node (lf 10805715085) (lf 119856096297000) (lf 10805715085) (lf 10805715085)) (node (lf 4362477585) (lf 1026930672914726952) (lf 4362477585) (lf 4362477585)) (node (lf 14564352197) (lf 7231790284410349322248) (lf 14564352197) (lf 14564352197)) (node (lf 1153058410315186392) (lf 7305703374689027883040) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 50031738740763) (lf 1035930175722176523) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 1035951066443415604) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 8191147077034557440008) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408153) (lf 127555698212902) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 1035951066443415563) (lf 14966579351) (lf 14966579351)) (node (lf 15369576645) (lf 1008908577555529786) (lf 15369576645) (lf 15369576645)) (node (lf 1044961022799544484) (lf 127555697999884) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 123156108132496) (lf 837755296490520604) (lf 123156108132496) (lf 123156108132496)) (node (lf 8486430125394151096454) (lf 1026930672914726976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 7305631310497920057364) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1206973497100812292) (lf 3391869) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15772115115) (lf 8412724189696705167388) (lf 15772115115) (lf 15772115115)) (node (lf 13960249484) (lf 9150621008329054142554) (lf 13960249484) (lf 13960249484)) (node (lf 974947) (lf 882806692101259286) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 123154362794036) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 837769590141796404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 8191029983444245594120) (lf 1777753) (lf 1777753)) (node (lf 16577716415) (lf 8191246169420499304480) (lf 16577716415) (lf 16577716415))) (node (node (lf 51129505521691) (lf 128651921014848) (lf 51129505521691) (lf 51129505521691)) (node (lf 11732417495893935505438) (lf 1026920777310011446) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12986944728738600517664) (lf 8191246156226359771144) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162407) (lf 7969930285327948841008) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 1026906483658752028) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039095304) (lf 1035951066443415616) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1117020816129425608) (lf 1044931880505704468) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723245044590002182) (lf 85764591550475) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103365905514636) (lf 125351036878888) (lf 103365905514636) (lf 103365905514636)) (node (lf 13893198023) (lf 666609718919331852) (lf 13893198023) (lf 13893198023)) (node (lf 135255098540210) (lf 1044953870872805398) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5838659603) (lf 100064618528822) (lf 5838659603) (lf 5838659603)) (node (lf 105015642841255) (lf 1116994970222805044) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 7453205256490795139080) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 1117002666804314123) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 8265123229802647207990) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 6272559594774731063308) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 999907981276201030) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3424615) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 8043618171436002656284) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 8486484168583169130568) (lf 128106595131529) (lf 128106595131529)) (node (lf 129207851638955) (lf 8191327227616722354196) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 9060122664) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1008908577555300392) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 5903588682303826657288) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 828752502127362080) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972877321) (lf 900822189115768890) (lf 5972877321) (lf 5972877321)) (node (lf 16644513974) (lf 119852807929908) (lf 16644513974) (lf 16644513974)) (node (lf 999919527894007962) (lf 7674593206973476683784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326221) (lf 7305703377987562766374) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 1026940568519524363) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 981886979388473402) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 1044953873959813188) (lf 3473723) (lf 3473723)))) (node (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 8265042150715703230492) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 1117012562409111638) (lf 14698537163) (lf 14698537163)) (node (lf 16040943847) (lf 7969732112650693017622) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456905) (lf 126452897726504) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 119852807929896) (lf 3691421747) (lf 3691421747)) (node (lf 14497235140) (lf 7969660047360073564168) (lf 14497235140) (lf 14497235140)) (node (lf 1007723) (lf 855785095008075808) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897410068490) (lf 1116994971498381370) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 1053967664244621364) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321435) (lf 891813890416492552) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 1044943976341749798) (lf 3162395) (lf 3162395))) (node (node (lf 6509830175) (lf 1117015860944044043) (lf 6509830175) (lf 6509830175)) (node (lf 15369543813) (lf 1116994970223034426) (lf 15369543813) (lf 15369543813)) (node (lf 56631493189671) (lf 6051207677487115059220) (lf 56631493189671) (lf 56631493189671)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p40493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa528b0c6f50a7943ee1c483828f0b43ec3c247eb907e1faa3d1c7a311121f9a40ec7ed1039457e025904c8eff22643bf409b81120394020809aa2bb0af48adc0f905f5456604981f32295455e1239002a2ab07a406e47b78f6e0a528a9c06700960202873c4c50c6902fe2bb80bf21ce20f23b3c767017d45460259020a29f114c040514d820e12e406e514b820e452625d80dca28f1d0404f50998296006c84c514581ba009c0a6514385ba0bea8a0c08d216944fe853874ca27b017c047873f224544ee44087fb0ff20eea89cc781100d44de035844d0c36108a89ac3c3223d42ce85980be90fb0b2c43e5133820e44c240bc89b102d44c604a82d701b91d8602f80bf0ec222643a6807b000a2012246c097091944be03582d901b944b621b84d4a25707740458111064242d2894c037013d449e06482faa247128c02f83c32245449602f91238862104a3b2c0bf0eca1d4403d51218b5e13923b5c76b017d447e326847a8e77017c39d511d8ec202fa402d09d04c51ff640288990ffa0f8a88bd117017d446e37a835c910b228444286b0a233015409c50b3a166099a88bc7670fd321c43f451158ede1e0a852c015017e429439b47bd907e1ef2854c0952151444e08b910e829f01a40a7511181b61392887c06903ee0532884c069022e4422400c88910014436129910b84620aea884c1e90299203e3f6880e8e831d0405f47638ec602fa806c0bf09aa40343b05107a1e20eea857c22f215d44163a88758851f0da414751038ac213a42b58546a1f3035c87c5101811a0a3a87fc7b1112543f608190f28fb722843ed50fb90e21eea87cc0c505f543de37a8362a1eb20943f6875e8ebb1ef441f875ca1e70b6417d50f1911e1fca877c2d904e543b637290eb8e162234450889ea1d30fec2fc47b190fe1ec2873c8710ecd439606280d100f9438e0348117029d20be450882e8fdf18dc2fa47d98fb222ac3f790e185ea0eda447c891111d1da63b480bea0871b1418083168f6b1ed482182f88e971d2c3ec50df86020c5286ec4bd01b9434e36290d2a1b701a40fa83350295434e18090d28f6f02fc85287b6a1b322643da504b8096412a86bc2290c0609a286ac8890f451d464448750a16b018405f90b5028d434e18a907106d9434645587d8a19f04142d7821ea19b1b1418a90870dc9432e024807e8eaf226c3ab50058d621c2c8028882a1830234031822921820a44864c7a1218f226c3db50b3a1661e8a858c06321811e9e0e9819d0f3f02fc04e87418ec222643aa473f901e02fc3a0876a8e6b1e7c3d387350e7e1d3440690b090131d9405f473b817e1d843b287350e761d3440490b1a16201ea862c8891011430e3d3883f101943061148262a17f06fc10b50bd8786144c20b50bb8096406a03ec04900f942e604b90b7896e03723b7c8890edd42d63b790b391121d923e1c73f0f8542c60038412a15f0b94035833304e542b64388784a14342843cf50ab91321e7a3c0c89b0f0142a611882a4a14f226440250a591361d8a0cac0930329428e08b814a8ee31dc443887a4a14322643a6502b812e40aa84fc73f0f4d219e4508866a13b1e9c05f873f0ed1065e049819690fb08a41304197823e065a041c06701051d163a2887ca13701b41e5842088b3013422c489d913a1c2a84cc0fd00f9425e26584968faf024c0cb47498e921f5a838d0710fb1425611c823b0d7d424e29c90918c761bda847c5650406167a846c0a5093d422e36486e2a11305d40d6505fa0be1f62843c88d0f8f22843e3508589da420e1f884fe8e87223c3a187f3076d420617583b6a0ff1b3c2058516a0fb13b4280474790961d1c3fb83b8a0f740bc019474b8e961fba83cc20d077141de1dc832920eb1fbc3e8c8ab0fa141ce10383b88f931f241dc87430fe541c645587c4a0df0c5c818c70b20621f22836c145065141ae17f825b064d20b641688ab0f1541a636a87248ef71d1c3bd506780f214a468e5065881601e46bf5063906621343f05061915620b282fc8ab1115209e4558826a0bb1e3c82dc8910f9141663698525028a1462104c2f704120eea82bc5370e621bda82ac487092d414e4478891108d414639686f8a09f08cc1188384a09b019c07f807ca097019c2338082a093046c09c5047812e12fc1e9848ca08b04e40168252a08722643df504187120e1281fc0c50192162a81ec0c901b2086220ec06d083901fe03380fd00fd40ee405903990e21dc281bc41f206b183430b86bea0671c2c42a90319122228a817c233046a1afa816c06d097e1072815c4c1091940a603686f70dae1092813c4c901b9409625d902383da162a810c0fd203f019c03e501d81fa019c22e807e9073226441c42218186034410e421b8442031410d501b80ce119404050198daa1bea80bc5ab202b12ec272501380ce03fc040501180ce117c040500f82060bea806c899103d402e36a86db0c7d16ce2d9870e888712e403684430796107a22cc0670202116403f50098e160edc44f88a10fe1401e1c6870ea00b22ac44e50038d821b942f29001911a214e45088529fff047409381c889b7136c27180dc8dcf1b04365852b0dcd3ff609381929ff71b0436686e69ff313bc27880329fef1c0c183839106d53fd611b82df04f53fce2b087010ad613a42a246e38d821b8a21ec40b0879) (ReplayFast.packedGroup 6 0x2344939245913a0c048688370a4871b144935241853e0dfa91fc977124e48f61808370a477023c0469228a473223c4345237a1d61b8a91ac71f070148ce04580892463081c0d7522fa20620c4916c88f0dc548ae045808d06e148a62e18656a44f130c345522580c62034862909f1012002c1315223812203dc06e52218796111420e46b18c122184358521f86d20e8a90ec48d079a127a90dc05504a54866209913f00f5485e0f68105229148560308513113240ec0a352138ba619821cec2c7076a1da43f5839ca423039402190448297047c0a5520f83de047c0c8520d8aa23ff2905c0ff2023013480852098232079c0d98190a25b0b2c114912ca40f039c021809ea40b06440ca81270aad480e0258467010148063a6807aa3ff07a410f51fd8b621c3a8fdc463010947e60fa814ca2df176c8b746238a7e162a30ec61d0c461afa8fbc4ed0ab947d62ee86bea3e71b7439147b787ae0f5435f479d811a0b341b487b6802b1e7400a50a1a142098a8f8c2db23c947be2fe8420a3db12e420f51eba04207a400d814ca3d307a40a651e7a14209828f2c10705f5478e223841ea3c3129c40a51df80d207d406e51dd8b56087a8edc02d0271476618e8150a3af441404e51d583ee054a8e9d075076d474607f911ca1b7436c8e7c01b203d47362e685f2a39707d416d8335076547262b08836a2ab01a48aa51c781ae085a8e2c2db201d470e29f817ea38307e41d951bf86d207740bc51bd85b60bea8ddc2db03f2452a813c1f9204d46e62e98666a36f166c26a51b5877e10428bac1f500d245d28d9c3bf0e6d0d261a483410d7d46c62628424a04f0ba481351af898a108a8d6c5cd0ccd46ae0fa90d6a3530f2c8d3c4c50839469601b80e12259468e180836aa3431174041501b8202406a8cfc4b90839467618a87c70fe20eda8cdc613084946668178252a32f03dc10b51958dea19228c9c2b50e1d46461e5841ca31f20543b5874d101e01ec8c6c0070821462e2898146a313169c27251878e321c3a8c2c1f90b1545f68be83b2a3070f2c212518186ca0eca8bfc75100f545f61748722a2f70efc20951798b66087a8b3c4b90849453e337884ca29b207c26a5147866a44f60fa81508ddf224482481390bda047435f83370dde0d7a89ac7bd052144b604e875d05211ed604682270f6944ae38587f907710f461e883cf0d7d44a60ef8814a24b1cb480c511f81fa4476024901ea1cb045c872814ca1af045c0a650d3889e108a860c4270a790d5637a8646869b0d3435b8354a17b430c20950b3a2ce1e1a3dac2c30f6941160449146900b018c402503780c642ca3d3c0e30f4d22ae0369036915312ac89e473580ca1cd2147c08d051d229e076912c914b023c88f48a3811e44d2450c2d12255226e03290d6913312b485e489180aa4112444c06d229d221e036914c90ff12948924875811244a2439c2cb218121c638190d280f7017c03d46558dfe195232bc6ff0cad194e37f86528ca31bfc328454d8e0215322a4c7010a91151638085448bcf1b0c2f34179811605e2130c06304c1027e044809e85230234148417b811605ea0bfc08b02fd104e032841288ef023c23b441180ca104220bc065082d1056032841482fb022c0be426580c60992134c06304d1098e031826284cf018c133414780c2051a23ac08f08e911e60478478813b022404e40a18112028218cc6c506310c5e362831686371b1418d43158d8a0c5214ac08d052911ee047847a8dcb1b04372436b8e060daa2a5c7010a95151e380854686e31c0c1b8436f8e060dba1b6c70306d91ba636086e88527023414945e98d8617a22f1c6c30bc5179636185e480fb01a403e485f9122217a414c8911051204644888108fab22443ea47af91221eba3bcc8910ef121564488854909b2284443478d91421e3239cc8890e711e6e444879a902b226488e473391321cca3fdc89910291fe63fd87f88fc71fec3f147cf8ff61f3a3d9c7fb0f651e4e3fd87928efb1fec3be484b909a212a419c84d10651e46426879090d721fc435486190fe2182409c87f1025215e43f88568e7b22ac39e48659156219242dc8ab10b51fb63f6887490831fb442048258fda2092401c7ed100520fe41f88728f3b20fc3ce483d90e220f23cbc8710f2d1cde44d87368fff226c3ff479991361e62385c8a90e15227e453870a910f227c3854883914a1c2a41bc8a30e151ac644386b08e7b220c3584567906e159a00ac73d00291ce639c80148e6f1cdc00a47338e66005243ec06310f944de25c9136a1df01ac87750df8d8a437a881c7012205424e36b9092a09301548245017820a405a139c06b04e509ee035827a84ef01ac13b427580d609d213cc06b04f10a9604a82a4883f01b420f415380d2054a042c06701090536034814c8103019c0404ffd81263ff20c9c093032506460498190884301b4210442380da108a816c3d32059404e0259012a177040485d501d809a40727fac06b1fe945de397870ea2eb0ba486e47b58f6a0a428b9c5cf07b945c60f490a380d2428a8b7c5d9006545b60f4815180d205420a5c06903d2052a8b5c2c701de0ed417c509980d207a484c50258b5640928b4c04701ea407a3c2c08b0f09459e3f583a28ae715cc88bd117074545960278138a2c716a410d442580da10923c2c17f0f0a)) (q (ReplayFast.packedGroup 6 0x4bf629a84fea5f7215c3e552f985fe04cc18b52f785fe0c5a97ac2ff219940c681890dea5e71b34876c6c121d94bc604b80930afe156a977c5c30bc941b6369906ca5db025c04991f6a5d7024404981caa5d3182c35f52e791061d1434952e59106215c2f152e38576033406082faa5c300640148252a4b7496c32952df86524b6437252dd8e06213296dc6cd25b54b4e3e792d2a5b70ca437192d98e92225a96bc4e509354b56180906ea5a7225c37252d18e7e1042967c2df046e09d2966c2d9258908fe11e823f0d7d4b2e386830f0d7e08fc1c252c9905e21142cf52c7811a0b0c3b452c5845e09d2399c063044a1cca8f1c3cb23c54b0e25783c30c06105a960c60308294afe04784ad10294af62c78578a577040c95cc1eb01b94ade08192b583da0372959c4c708454ac6337927aa55f400437252ada53203740498384a55748e432952a98d2a4a9e3a28892a54b17042e38bd0a547373c0af8db4a5430d6437d432d820a03dc6e64325864a1a8c196529f8a8611d294ec1db022205e294dc84b113d4a6604a82e101b94a5e09287d6a52b1cdc3a7529380b24a462f88252a51f0164019528d8e5e1c8a945c5d525131b7c35f52878586089c148528581b6032413a801d01014a0e0f7811f02a549be25f926ea50307c41bd82e1076549fe82d87f2a4fb02bc0e7527b8b82179293cc85b10a149de08c8190a4eb0fc428252738d7217ca938c4ed09fd49be1e9841ea4db2154434526b91061d1434c52678ac2167a91dc66d247549962768502a4c302bc91fc1890399377e2768cc787f6140a509c3f70a09283e441886b0cad280e3ee905b208527de14f904093c715a42ac49b7814e126a4cec5cd0cc125de3c8889e929b21142ce49278312156246bc5d1006522e63ff882090db08342d247df8fbe280c493886d133a1cbc4fb894d0fc21e4491988d721a21cb450986c11172021c045808f011225dc44e866b141e02bc4db89e3090e46b424e8ddf053a0fb41ff8187006526de3ef8a03124e25343f088330fba416c045808f24c2152c357923e92ef022c04787010e061bfc4f18977136e283a3efc92710da267439789f7129a1f843c8923311ae1f7c43590d10e5a284c360808b011e19bc91d889d141e1c0438189e312ee26de2438189198d249e4a687dd10aa223c436872d14261cbc4fb8709124e0f7c1fd83f1140626dc29686e30d3e178a493c86d0e5e27dc2b089e309da25343ee888f20b61cb4509850309fe04ac28f892713a3499418b494d93a222343e3894d1406499c35e82fd247f0fec281812b062e249a4a6c86d133a1cbc4fb89d1111a1e3491988d710ce214c4a6923f13c61c54337923b141e19bc45c8087090e13b42ae8661030e16fc2ec85db0bc600cc1ef9269826e140a933c86d133a1cbc4fb89d1111a1e3491988d7247e278c4a687111172021c27683fb0a061afc09b813524c717442e78032a49f02bc24f52338aca48ca4e8c86d0e5a284c4e886cb0e5e27dc29186e2a47f21b44a687110e2a15a43968a130d821cbc4fb808b011e0234380856124c21524419889f0cde19ac5018a0f0b9a1afc33182fd053e493a4a6d23f13c621b43968a130e5e27dc931888d129a148c4e8526390da1cbc4fb808b105e440c4e8494da47e278c930886d0e5e27dc2b087010e5a284c360870d1ff6253436e92630d7e499c4bb83a90e560dfc338865b141e19ac92d8654a4cf022c046837124cb1a8c37152638116023417e8309249d4986436872f13ee1584380872d14261b044ce808b011e139c2a58835106620bc3c9889f108a48cc33788d7140602bc1fd89d1093e15ac29184cb0b3948fe91f9259141d49762438556a4b3121c92bc4ed0aad48fe436872f13ee022c04692570aca235c2768559031248fa92bc86d0cd61bfc3968a130d821cbc4fb899d0116023c046889f113a1e4443292330cae235c356837112ee49460c4924d89da1562436c86d106a1f8c387808b011a0e2491f4655811e02343358654a48743c41dc4213842a084c06e486da48627dc92688b9010e495c436925113c6121c2ad925d0aad49462b19250a49b022c04785690afe278c4e8922b89d21532436ca0f0e12022c047808924b221b435a86c70daa155c50989e30ac6235c372888d0fb6219c91580af1bbd21b6507808b011e02343938723071e19c432a886d0fc60dbc9265259941e4964393872309860ba434552598daa284c36386b50e12022c047808d24b21b9444688672456195c2ac86ad13c60dc42b189770e1e0e2c46b5259811e02343ee87df111e21ac32a8657247619c434f8a030e46497c36a851f0dc6284a92bd25724b2278a92ec6b50e4e07c439182e90d061c3c06e837309c2481410a85baa4b3490c4fb857f09da155c2ac92590d8e1b5450986e5111a1f6c243925d0cd6283a92fc3fb09fd4976360924313ee15fc2438a0f0dfe48ac92dc86b110548ae047808d0caa195c33886ad0e521c3c915837312ed496692189f70afe13b42ab87270e460ba426184870d15495e045808f0a9613a44e85255871e0ee2921d24b12ee401c46b92430e12022c0468927133a0c04919837121a21e2a929c29f0cc5490e921856524a3401c46b524f86e225da921d243249b25dc925c3890e1d49263c78793111e491e385869d0dc5490e92187030116) (q (ReplayFast.packedGroup 6 0x3fac06880c3043e4ec49ca80691ce94f76009800524314f5606880c3043e4f647f593b1272b14e49c74feb81a2030c10f8d7700da01ac0348feb0daa4f549ec8fa327ae05149c893950c6218cc35d872106ad4f5e03480671a414f56036806908623ae40ad8f20a72b0344061821f00da4f5c9ea88f311fe4e549edc40b1e414f5606880c3043e01e49ec820d1f464f544fa53d980ce351a9eac06d00ce4f529ebc06d00ce23a44c3899b00f24f562058da0a0a31b5482849b38486091c2fd89b28fff0f943ff874e99ef01b467b8431086e392267bc06d00ce33e42148cf6a74301a403393a0827b050409e90a4a79f10c421b8faea79719bc985494b8642252a7f5c06d00ce3fac2188db0a7931b5437b53b1a7624ee61ac9124a7634f549e793cb1aee1b649e493b101a2030c10f80d3002e008c9d7827f05024ee4129863d271e0bec77d53d5a79e4f2c06980d1018601ac03380170046358436a872d0dee087c6a1938f0c7a0bec6ba82531aa609f49ca53cfa7964f3c6bb53d38642238a9e7c0d10186087c9e780d10186087c0338d4301a64e54268899305f64f4617a8d74a79f01b403484311d6e4f360ad8f1ca793132c0368067279223b29e5cd771f0a132c036806727930fc4234519d85fe46729e3c7c70fe24f1617a83baa787243c12389969e6701b403580671aba3ccc1418f5e9ec301b40358067085e10ec6ae4f3589da162a6afc06b00ce357c79a82831ec14f0612393aaa77f0bd449b53bd84fa09fc6ba53aba5623e0e97d83149cf30efc1f14da780da019c6d786031b3935de06880c3043e3e0c03480671aee39e49d593bd02ba346c6d38d20a77b4eac36a80671a82369c9d8c72d0ded4eae034815f02ce39bc6d38e749cf339e49d58f251b4e3cb29d5c06902b63aec6d38ebe9cf3019c6d28da71b5935de9d5835901a2030c10f8d770daa3e0c0698067002e008c1298e7927624ee49de8da51a864e5413e91e51ae94ef6035806904fe23e447488df272a168c7388845109e055c3e387f9062e0ee417e93bb871e0d5a9dcc06900ce4ede73f8d5302b63b829dacced02b2342a9d9cd1102b233c29d8c0d501a2162c8428f849cf3005c0118253275e352c73c852511f2247c12389f2a75f01ac03480671ac23a240ad8eea9b4f03540618da69f4301ac03480671f4234340b28e009f4301ac033815f02b233ba6a5c06b00d2019c6a54e79802e008c129806b00d2019c47989171396091c6a5cd4b02be39e27c2cf85138e14bc4d34f858a4a14a44d84da78c7a13926bbcf831b4e01a475e8d771b3e03440618f2b843e056c7954da79f0635dc6d38d9f00d20344061821f02ce39ca745c94713ea096c47c4da79f0635dc0af8d9f80da01a40338dab1a3e142c6cf4d7780d23e0c03580671aee3e146b1815f1d1535de4798d7701a6030c140827f05f61b547c1872d0dee005c0118fa11e8a4df431e82529aef1b54396872700ce369c8f88d77275b23cc17a8986a7573e0c89253a98a16269a9d3c9cf127e096c47953a59b0a057468953a1a73e4e84679806900ce4e8e0aa8d12a74301a49cf80671a714e7e9cf815b02c238129cfce1b02ae39aa9cec2690ee2051a9cdc0d10186087a9ccc15702b638929cbc06900ce347c6a281551a014e5647c820d11d14e4e13e8d78a4fb0e3493e5391928e083449b538f936208344c0538782b605847055385a0b6211a7d1c9c7041a261a7c1d3850dea14e439680d501864e3c272806b270e4e447c182811f460ac4387539180ce36a29c7c0d10186087c47c88e9041a4df4794538d81a6030c17d538b80d601a41d4830906ad4e1e03580671b523e0c13f8f56a70b1b54828938708c24e129c4c06d00d2019c7508d7f02b63c0a9c3c0d5018613949c24f3d850209fc79e538581a2030c10f806900ce3a8c6c1815b1e0d4e0e036806b2703172c3184f8d85023e329bfc0170046094a9bec0d5018613929bdc46701094de632e865f0c554dde16288048e6b1cd4131507783b6077483b5375a0ea0ee29b9c30926e30e241c0536f83de05329b6c3bf085610429b5ca8d0a462a7a9b4c22526cf0b4c131534189aa45fc4114047808e4d028d0c04d23414d9623a83e326c7200440c5361898e107a9afc5d30cd14d7630d92c4a6b73bf49acc2811ddd4d5e06c80c9043d4d5636e8724a6a715443eb5351a12a09ca9a7c38b0e1d4d362a1817ea697076c0888146a69301840f18768a68f0f6c35f5345818603041e6805700654d0e1658268a68303d4040533f880201542fc533da4861ba299dc38d0396073c08c87d6a673084c2dd514580d2451299bc06b04ea00a406e5167911a214c2f1482d905a06ba237c6db0e4511b6236916708dd4cd60248082a6671b6432186f6a6631ab418c532f8b86178a996d32d10ae179434f86ad0dca421c18c532d8f96224c18c86a30dc94cae0f59298a6530aac8d65327890e127298ac5cb26294c9633985c70ca14c8e1c680af05754c861758694a0631b14818531f9ab63dac2168f6ca63b215443d531b806e411298cc83720b60c52850d0a100f54c5e2b485a0a62b18e42f953138da2171c8025311871e1c92987c5c10d864012986c0970126156a985d29b0b3d4c2626e85bca5a74b4c8215307911a4c163e39042a6070c5c980c7cf112e1b8a97fc66b21d9) (ReplayFast.packedGroup 6 0x1b403493951d6e382498085b302ce39b29cac113271a08b42b4806d272a36ac71c539599e20a04089822d0ad24e549d653e58dca421c18b53ad80da36ac7285399850223ca9cac50911e533c61168cf102264e2e2b48daaa6031c348c4c1c10b7133c69c6811300da01a40338cf119f233a428993ac9fdf01b47f791891ca210ec7275189886642c62188e589fdf01b403393f719f13f9e28988f29f7b034c8f24d9780da365c7de843308623f127decfbd08763eea79ac0671cc63cd42178da89ef73f5c21c8fe89cc710cc7314f6180d2019c6a18da51a3a164c7a7c513138d3cd60338dac9cc710c47f74e618452201272fd2fb0bd10c7e16590b082270c7c39781130e1d396e17582811e65394e1468ff69b571cbc2dc870f0383008400b81c10271365e03680671afe36142178d829a0b0e240c84409858a0894822809f08121d6486a82629a0309f49bb411399ee044a67dc70f19ef008400b838d027133d60c48309070133be36e938a99774c04821494b848e247a18fd3e7063e4e5445a89fd00da01ac4a58431086633bc67a89f527ca271c36586e3111a224c429874527ea1b6c31a86710cfe27e4658c66b0d25252e9ca894b116a27f403389c70a4e36b24a5c31f272a22d44fe86c1022601a40338cb11b56347465d8d9709f633d44fa89c70a1e14544a586e300da01ac446885327ea18d435f867f05fa27e444285c307f627ca67ac40b138d33be2168431084e035406184e51fb50c7e9f3831e9413109c324431f863e0354068806d19623f9c79a84fe863f4e54089806d00ce008c18f84cb09fa18146588a08863f4e5408980d50186109c272831e99db1a8c18b4cb1a72a22d465889fc996722343e392f6863f01b4035806700463dec6cd84fd063d32c629389c69413367418fc32327d60c7c1e3460580da01ac7be8f611ef50f1e7a8843b1e9d0c8e7f2843b1fd1044e191811300da019c67c9395078d0c8e089806d00ce33e41918e4f0876019c0368cf900d238247298e510b52056c70f432380ce01b40898cf91ca601a4704822d0b4e057c728422d884e4df2089c42701aa030c0898431086608b47308e5d2312398a116c113272a109c116937d085a10c41918e4a878f01e447c432386464dfc715432380d638c418fc27f11f108b60898433086201a4116831f1cb216a49c38e20863f01a42d385ab1c1a056c711422d80d2397c72d8e0f0b5e4e62089c0671a02109c08988b51f0a14f467f411380ce01ac677806919d233cc02e93f919d607540ae8cff0b4e33f467b8feb094a10a407886f50226102c2878515045a0c8c18f8089011e336c2498cfa8647019c0358cef01a6030c16282fb19e10c7e0ea8769213e0c7a116c06719fe33cc37a8cb300d633bc6588225045a04546768851111617c42f386e314110c7e0a28268822b08b4115873c8227019c659806b19de01a46748cb100ba22dc4eb831f06460b441908809216a43140088113022a105c30283c58bfe4fea191c06719ea341218fc60305a62024862841700220f1c1e290b506460c7c9fdc6e30e7a222a9fcc5a90b564fde67f842f19f933d63908cf4a7eb0f7c2df85eb0ba627cc4fc866d0bc54fce2728cfca72b16349ca53e384b624129cac8b5272a22d426893e3084e0354061806709ca14f46d253f18b8619b42f253938b9617d26b2d3931ac9236e46d82071345365e06a80d100ce13fc276858b1b5610ac6cb53e98c92191c2e585f8827b0b1402e8769213e04f413053e3a7c64f9e21388b50a794f8e268842727d210cc9f186e9112a212c9f385a2a7df205c3d053ed8b82178a9f3c0d5018601a4272815b1d754f8e9f48433085a4f9c9f184d1084e22d406a80c300d6008c2728f811fb64fac7aa827f12094fae2f8921aa7d322d49ca84d1084e4fa29f2c42701aa030c21993e4a7d30354061806d27d54f9e9f393e8a7d713947f153e9884e22d49ca806d116a14f47f453e7884e22d4216843327ce14f47ef53e788664f8c268842701aa030c27e93e589ca3fba9f1c4d1084e035406193e309ca3972319c7c7063518be31986b30c5d4f8e268842701aa030c03693e309ca393a9f1c4d1084e10b49be8e4b07f622d432453e188663f029ead37d27a94f7e74f815b1e014f567dd93bf885a3eca9bfc5f126fd4ec603680691cda055c70f53a7890e19829cac52d0a42275a6d3c3c308e9252e03580671ac201a468e86dd0e361b6c38f8da7129636329c8c88d26b31f1c18a5307848e437a6bbd3070dd126ce06880c3043e4e8245ac0d10186019c6bb93b113661bd445a821f26b210c42148d7d09fa4e829acc6f527113e8e9e78d7e916b4ec44d986ed0dea0344061806b00d2087c9d0812b116a0d341a9838f061214e44af8981271e244c471c7c9208522d606880c3043e4ec44d986f501a622d431d82fb1f464e4447193bf1de53e8e03580691f46261c474899b028a096c7424fa381a2030c10f806b00d24d647d1820d028a3a2c742535980d601a47738e6b028a4e9a45ac0d10186087c9d889b30dea35dc036806b00d2019c02e88b5271e24ec7818ee71a7239ac78584a5064203b40a081451dfe1c8478782d30e7e4b027f5c0671a0526ce06880c3043e4ec40358feb27aa4e540ad81570a7226044898e2709fa23b44d9831b0f8e1fc49ac83baa72b)))) (q (q (ReplayFast.packedGroup 6 0x16342d3939703c612c42898406941328242138e4d02263cd40ab81c09e7f156424641c180ce36a40e08d469e6b05540894a09822605545044d01844a340278ac7a104c12826726813d1c5e10c478a83fb27364f6437a843114124f6278ace4d1b5736ac7174eb98afe16ea75ac7430dd13ace94d85a49d63169c3114eaf8aa6064a756d1010f7a4b1a743c31d250139360898157022605647264e7d87761694731c84b0fed396e09585049c9b019c08981551a8603440618e4d043d395e35a86bd06ad3936033811302aa350c06880c3042e39261c691769c5f044c0338e2f1c92055c0ac8d849c9338bc09e806900ce344c2198ea49c7316a410f4e2f822604ac9d080d1018639244d94ddba1e21ba209ec13d022601a40368ddb02ae3a82703c757013d376e6ed8113027a055c7034e1587f6190a703c06d00d2059475b4ddb9c5e044c09e8e15271a00e403680691c724dfc703815700ee3a4c034806d00d63a1c9bf8e7d044a0b1437a80d101860d7410b831d033209843d08757013a38a46ed4e3982ae01b40348eb89c5f385409e806d084e38bc7bd81c11c6538be70a813d0226109c0368e391c5e1bd429e813d00da044c70a8e391c5e03440618e498b621c3c720c38d042d38e6095842703821412719cfd7086e3f92717ce2f087610e47e94e2f9faa10dc7f14e2981a2030c9cd82171c3716c40e1870e9c2b044c09e8e1502564ec270bc72d0e1d385608981610279382626888d09a0b134470441bd81a200840de8d049c1306941c688d09c0f396c0368f3304fe3cfa071c1a501c5380e04682290e6d038e071809c9c03056468b4dfb8a3e41f209ec11300ce01b40348d17027a05646ce413d80ce01b409e8dab1afd365e1ef926499f71ad428044418be60c8e35c8502827b044c033806d00d2345c06880c302aa087c69e4113884e0354061844109ca044c09e806d00ce0c8c6bf8d7d0852360a191c13d02260c8c67d4d3b80da019c69d8d41085234f267dc06d00ce36842dbcd99085236a2191c3230882365a203c40701120b14072876a8883044c09e832300da019c2208cf31afe35f421485b71b0533de2d6870e901701a40338d150852346a220c113064645dc03390f719ee340a089c441064601b4089880b0b5a36ac67d8e409b5714dc1b1480b845a044e089843708820c8c0368fbb21ee3f920e0c5af26f9044e220813d0646044c0368faf1c92202c6d58dfb1e2607048fe4dfb8ad207ec39785ba9b5701b47eb8d978dea4302405c42701aa030c40584e499e3172c2f9480b827a110403680691d5a0c8c2d7815b1e25181644986e8888301e4218842d022604f403484411fce3aba220c441085a04f419180690b5e1814703815b1c39181619184410b6f16b467d4441886210b409e8323084e01a422085b702b6458475945b781a2030c9be821f1e291106213806d27a904f619184fd022618141918cf11b2e36ac09e8feb1cba16bc0ad8e268813202c41e8578827b044c30283230b6e33c46cb8dab0a260f7c28f86f5027a110440988930dd2275a09ec3230b6e044c3028cf11b2e36ac28981e3096201ac9c684091bf612542498e311c76395c04783c3027937ee6e685af1bbb056c6dc4409896236ac0f186f5271a37742d780e1006e078c213806b00ba19242f88dfb00f2056c70b84091c2937ee0ad8e189bbb377471d4dab8962034c0348e0b092a16bc6da8dfd03b236ac8f28e029b5701a40338ce901c200dc0358dab1c01365e6788605084e044c0348d970a264df47054d9799e2044c30284b1084e01ac0348d9726fa382c71881e31bf637342498e5707864e3471d808f027b0b1414080eb00ba202403990c5027a105c007825d216937ee213937d1bba4e3471d4ddd81c200dc0358e311b57017416290449b2f019c06a80c327e533c61fd8605086216dc0338d0306461bd450446058b6e0c8c089806d0c0a33c4727806d00ce33e472a8dab0dea01a470481e3094e03b40358e2f084e01746cb880921aa19242f88e2904fe0894130831d06b936ae035806d1c5e0b149c68e389b2f01b4044808f1b92124c7264cf189fa0c8a302c323045a13f403685af0c0a387a45bc0d100421f5c3cfc38b03251816033806d19f201a40ad8e088b6f16dc213832301aa030c27e86052242386a302c0691c0a019c0ad8cf28b6f0c8c036806709fa33cc72084311c85101e4208578878f1b2c3714323822615a49c68cf11b2e3fbc1918407078e16dc39785b48b6f0344061821f1ec10f1e2038f350ad2109c28383c71f09101e03680670ad201a46cd8d9d1a2e36842c78509138e0f1e2da86f30a66275a191c06d00d2101c302832308763ad47cc850927310c8e03683230c0a15a403480231fc63e6c75b843701da129c16281e31faa4fac1e3803b0b6e4e6c9e645b781a2030c036805d0b6e085c0cc81bf1bf602243cf440780d601a401184b11cc610b421984311fb63e0475d8f9f27d6078c28980eb05023d5445b8073044a4ddc203813c99e34e34089856900d201740118cf1045a4e5421684331b5638cc7068e971d623afc98080eb05024fac2d98e7f1ce200ec24a81d908123772719c113272a144c9c68cf1045a10cc6d5938b273238f26d5c56900d636ac7195395822608b42b4806d00d64e546d58e2ea72b044c678822d0ad2) (q (ReplayFast.packedGroup 6 0xbfc5c8548b8de2118429e5489a8561b8aa43c0971ff213fc28083cd026a00ca843d0870dd152162b5930aa907123425b849ea903080c759547f840629caa3ec5310a663192a3dc66f027951e61fe9268a8ef046409c54758d821b0c5c05473a41216e2a38c20728df13442d254138722504aa36c72d27f126f608689bca8d704344c0546587e25192a34d3e90bf5519e36086c51261519609c8502a7b31b2c9ec546385ae0a92a30c02d005e0a9406d848ca88b035c06c94449cc7398c1dd494d905e2532a2fc1712479517633793e6a8b704ac18b545989a21a4aa2bc4df01b9514692782eb09963d82012c02528a15156398870ea20f441c37152298cda48a2a29c6cd0dc9514606a848ca89f04140e5544d8e5e11baa25c6db0b9618d296ac7030d8a4b52a24c4c305c65112a23c6db0c695116152803109193e163648f8526494c561f99314a88707bc08f8192a883090c2fc543f820a1392a1ec84b0b4950ee9c886e899db213441b888d20b633b4372542f8c6e172ca1754398b8219bc9724cf18c6e33c2a1bc867286b21e434954338dea34e2a18c5c3211150be36b862aa85b1f1418a4ddb9bb60eeaa15c633111950a693f83baa84f43c43724843a0c2210aa12c01f04a5508e01180d30549508606b821ea0a7169482986e8a0e348f483890dea83f212c3fc941d8b4a1a441dd541b8816181a839c7f120e550661f985f8a82f0fd424f54158f9e0c5a659ccb31ff5504e9218ffaa8230ffc12885f8a81f1ab418b540da0b60c5aa05c1e701b950261ff849ea80f19bc3854913821a244aa02c2d705f5283e3618a0ea807081c0d653ff88c24ffaa00c23705be0a929ffc44b0c5d4ff606380c5054a00b40c853f98daa1c9a10ec1e704394fde1188252941f1bfc3368a0ea7eb1abc18b52458e064912507c5c3141d4fce3378caca7cf43ac3744a058cd619bc50253dd8e061bfc59e53d98a4648da9ebc66f0cd62dfa9eac2071d654d060769340a4931b04924479d83ba1e7239fc4b10e7d4f3607e8084a65b19bc99652bd894e4af290ac1e32429487e166921e915303b445450898cde4222719c4cb1c654f2608191fea763010404f4e0380c6380a9a6c1df26994b0625992c0a75b039c04e52bb85b64aea930c38b24c10a3e166828e914b12bc45248a38956228a44dc2cf1135226603288989a2b128c68a539983e63aba071c03f01c54e5616e900ea6df047c9b753258cd64c9286dc0ff21b5222607f888890eb038443a4dab83e636aa65ac60f19694e2e39693c8a41b07cc90650698e5a41a29c3c3cd0a054dfe3018734a6cf06242ad53538116023491e4f41899235c617180dc9aa335c46a882811e8135c613e827f1ae14d0e2629220a60304ac281529b8d8a1c0c44151fd8d6e0dfa8b3c12b0635458629a85b4a183223c37245f78c6e1be437b862d0c560b9419984c5244217dc85fc22f04e54296184834ea113091c2f24fef85b209e27f5c02d0036094a7f3c22f04ed3ef633785e29f0b48e43714f818d7618c27bdc5cd0be93d8634c92a70dd13d5626182e30cba1a2a39ad3dd0e693cd611493429c9b1cbc3934e33886238ca720c0ff05f538be15383849c53351c69081551a05382698e86949b57049c9a94d3f844a0b441304d3b83e649da692c5632111347e35f83d11a33175c0194d15878211d2687c61326c1341e07e937a9a0b07a407b90be99bf47cc1d943db8bb212143304343812e01a41a58343212a1afc1ed8032996f0a7c15b4cb58d661ae484a88b985b209d23fec435008612941df88b90ffa4db245cc4350086039c29283e31172135245bc08b0222076c852473f8116019428381df0e7e4db2405c3bf094a010c90390450eb2050c86284108b6f03fc9bd422d810a020c06481c1803e107209ec6c90b82459c37241138c064d9a086c069084e044c09e81c1021a08b421984311d764df408681c1027a044c034822d086616dc3d3c1611ce116de116843300d210c475d80d1018639042d9422d80d2019c0358d1d1a1a10bc2158d1b1a2a34847de8d11045a16dc68f850726fe342c13e88f28b6f01a40338d1d0b56101e0b18d08821b01a403381c1027a36ac086840727363422203c42701aa030c272843100d24e6c737410d8226058408641bd8e9e1e64126410d822607040348067037a33740d281fb021a36ac095842701aa030c0e78e0909ca346a0dec067038201a465a8cb71b56147c7178113045a346c9eb84d10dea4e344fe8d11015e23440d386e9111a1a44426410d9b56070409e842701aa030c08683df085a1394405410d9b564e6c0348067038204f408980d300d6017401184071a1a34242db8d15037a346c24a848f19ba346401f81a509560f0c07187550efe1fec23a84770a7e192c45b8d07021a074c3d3817905960d941528d0e837b019c0e080690226134466f8cdd037a341c1c6819b11a1337e6828112880f4e6c034812b086208b42034a098eae02723cdc7590f3609322dbc06900ce02340448d0f055e3372203d3871cdd07060898157141239340898e2f027a04ac0aa81c10a0613b42038d3b1c52127a203c0670b5e16b42d38d451f7a144c69b89c30e1e22dc69285431a7e12442038cde8383430421380670dea16dc26581c0941339347178a09084e1bd41fd8648880f019c0358d3500ba) (ReplayFast.packedGroup 6 0x583e057849aac1b1af41a752458d8a4912b05c2f5157958267ae8f3d1ad5581e18983d0ac0b046c08e86beac0718dc36b8630ac030c341a755ff83da0722afec30105fe2e3aafdc7c921bd57e637a8fb2abef08a43ce533b84260374051933aabeb04344c082f511d957ce27a8558aa930d8caa455f18b9a0a7c33380970cc60e3405794112646121415e82dd049e0bec0618103006606140e555ef871a5412af6c71d0d7d11f624d921d08fa40aaaf2d0852bc957ae35e84feabd3397c18a55e7983205145cb55978d7a51e40c49596abcb0fc426e90830a0a13bc39785bd0b6a06fc8158498abbb0a34aee55e383121572af0c4ef2bbf0fac27f55dd88e2195aacbc6bd25da565c2ae55db8b6a16f42c18212abb3170c32855d7828a3a92aeac6df0c59574e2bf8926a83719cca0d543590a650d2ab7d56f1139424636b90909057218441550918e6214ec84855d18e6214ec98455cf87160eb40c08380aa3b0eaca8e837eab9b138426c80dcab9714ac64053d98d824f62ae4c1451985571e1c792da9f0719b47c154f7a9ee179268cc5d51a3157160c48380ab870fac28146058c0a1792ab0c5692ac157061ef8504ab7f08340a28e6aab7b19b4ad8522f8a4648baaddc6cb0d9a2ecaadcc38f225556de87a84d4ab6b1fec3aa460590ae1812977d2ef0dd13ab61618eaca7f71b349fd55b38d865172ad8c6e325df400497755af841a350c0ab8e70a1e30ee487886e6ab5b55bc3e255ab80f20a2a2bac767107a15d2704c66d05ea3824977557190b2214c3fc8879076e55c434a55a98e5a4fe4ac3858aab4f02ac0e755a5828a14a42058eb6ab470d6482855a190aa4ac2acfc171039156762e08884a593158429292c91fe5566e2b0906eab33170c3295595848e5652819c6ff2065565e241952aab2b52b497d92ee9f073e0c9775593906e416c42a83150d5a179289dd13b0d3155f6abe83b6ab231c0437f8c9aab1f0834a1e527fa0f249fc18b558d8f8e1ddaac5c5c70da219ccac4c25b0c11561e396906909924fe2a42c56129095616260858aab07130c9a3848ca8af135ca2b51f7831247daa4cc6c329314d461739350ab0318f49c5557f89a23d82abec7450fe948be365922e8bef172c2fb557b8ce255e62b494b0aaef0bd47b055758246053aab9c6db0e4955c6338838f20d153fea7f8ff2a12f11c484b52a7a54e1a624a6c561129a1512ab7d0610a8d55b6106930aaad715a4ab4c38f28d9559e274856b20b15596199837e90ef216c43b55639126218430455618ce21c8aaafc2e704e5557617f906eaab7089c39c87b9220155662b48726aaaf08341dd52898b964a22aaac6a906294aae95586e4a81302aca045553803e02ac1ff9482aaa30bfc3668326aa9f12ec23f8496a5af024404b80c1019e4b5aaa6d52b06fd552e082908caa8b1584aa25549829a0d32aa3c52316a15516881856b129953f626094fcaa87171c3398652aa831c0437f8b70aa7f1b343658b24aa7b14f427f553b8a5e14945a85273a4e613faa9cc5310a562d82a9bc38b2a4a0e04a9ac1eb03914f9e36093e6aa670e041c180952a5554c60498095070554be2928c7ea5d70304065821f25d554b6295853318a154ae1878311006554a62e88240aa4f1b8c36686cb173141be362906eaa4b07240e680f7043d548e38086ff1941491e44b9246a907520c24e5521893a03ec272551f8e5a4a82a8ec2e30e49546e17f86cd27c9546635e86b507520d42a8bc56b129a3fca9fad3f50a8d1bf631b86fcaa2b147c282545b89ce1abca2d55138d6a13dc37b55118c6218b4263841caa1f04ac981545ba8b6140aa86c1710a954e1e1ec9386aa170fec678550986120ea41c05507851a541618483a906fd540e42695018fe20eea68fc6db1a3d53fe4148830a9fb130ca58c72d29615036a06869d0d524c0aa7dd003111a53e63569358a9ef1a8c7c1542ba8561ba2a7ac5650ac22a6aa79c203035953c6281812b280553be362878f0f26416c38586a9062d53b697d927aa8071594a0154eb8b8e32aaa74c6df29cf175c35f54e5993a158465254e3a9c6325c2b18aa4a9c715842b28a9ca9c301e40b754d58d721ad4a6a54df87fa127aa6ed4dd147a158c5b554dd8ac2159451d540d8d825032a6dcf710502360aa6cc5611449459e3e39166a9af29bc2b08a70a9ab09bc31a52378d8248daa69c6bb06fd527680086e2a81b527441b86a328194c061ef9300a9a32dec2b28a44a99f13b4a66c05900aa140aa65c3090db21afa3a1c7430dc953261848386a55f19b4957932ea9670baca59519d848e4672a49d4930dc540ce819932ea98f1f3ca6353fb85fe4feaa63c6a3062953161038c90a6331b1498c54c39a0236f2a60c18d075a156435a8726a97f07ec92a54bd8b821b2480154bb85fe1b4439e4b2d8d922cb246bc5fb0bea0ffc46b5081871e4202a5cd2fb063552de36f8352a7234e447fd54b5813206c2a59c1fb077552c636a8722a95f1b2437254ad85fe0c529a3c3d9268d52ae26180dca953081c89554a784860c52a52c4f5031e1562a51c24724f552861d4949f8dba1c9aa4ec6c5246d526e184928aa3fb47f439354998dfe170c3369497a06617929c8c2ff2721525624784b709fe13bc276848ca92722344178ff2a92312dc272548f8dae18d2a46d043062e))) (q (ReplayFast.packedGroup 6 0x234437188970ff21b8406880c300d601a4033820d20f2087c1dd835d1a723b9c735828127a5490603680691d3a144c7d4420f912e1fe444a884b041e168c07983ba84bf097c3045201871e55228abc20d1e153e9e0c4838b07013d9e259822517893d7e034890f2b7e241a7a7c7db12493cce1f885029d3705d48814e8191a2148c08689a70d6a3a6a492c30106d90c9e183832691bf249412d88de93fb10b47ee49f982ae05546a349f38d761acc1a949c78e060c0439e49b18f8e1c0c180945b0e7925be6ad86031afd1cce01d8733240123e694a807a91a3234447c494b860e0e441934947a796090c14682b6923f1b7cb2086bb06ad2346468891f021a26c44e389fd1e663a0431c89f30cde091c4a589f90b864fc48ab88590d9a1f3c4a390df19de25ba4a5c8d10cfe252a799c6db11a13a2e1c492409d03271c4fe891f11a201b40358631270616fc2e989f3140a091c7af8604938f04344d8891f11a201b40348017004622d44e3863b13e6094c1238e811e9e3d4a4fac2eb048609f479949c78b9601b4035960291a323444fe89f5021a26c448f899313e61704123908910b21f3c86f896f19de52b44a349938a725602468c9f5129619c4364810d0dca26c444988970e8a1fe44c982f50d2a1a5c33784cb077627cc1f9924f04022342191c3230bf1252e035806d138e512ca2389f30c5e04344d8863b13fa3d7c745894b128d3d7e08689b10d723a6e28f9082938f264c06180d305f627d44e38f5f13fa1b2437288970ff23a6a4e3c9c713fa3d7eabc88b4938f27d406180d305f601ac4c982f51ece19cc4fc806d1ebe01a47418fa70a16271a7d3c99313ea1b2437288970ff2224c3d8810d1362030c06982fb05ea3e9c035944913e6173474d8f63050a116ca204e9b85ea01b403480671d3635bc749939b02b63bda74dc06900ce180c74d8d7b02b60eea7d3c06d00d63e9c7ce86031ec95126370806d00ce177c337813d0c8255dc1ef84cb08d53a2e4c982f50186034c17d85df0dc201ac18e944913f251d474586411ec951d6036806b0ba6511aa24c6cd0cde170c8ab891e929701b403580690dbe252c31a86bb06ae0e3c37488970ff243844c9494b8cde19fc4fc85c31296181290fc1dd243d50a6057849ca7f319b4aec53cb8cda56629d8c65d28914cbe336932e996f0e2465b531381ca4ec24a8c72d12a148b636294749017018440550c38dfe4c4a83bc6c327953b160e99076873b075c1ce45f78dae17da5eac6032586430c1334bc58c0642f4089494fa852410a0e2c1c510630e248bb41c5aa3e253c75c8bc517aa2f643978b930b7616f45dd85690a3e3b14418856314ae253c397951f0b7a14d42dd858502a23ae45ea870f08fa0d740e28047273d20c641884e90a8e05d4b334ec58d9648b275cc72f1d712f56397894f2a3e14dc2de494f8e5e13745d78bbb0a5259945d18ec510f6220441487f9129e25442b4857f178a13a483f8bd50d1241a4569838f21c1254636a872305d24fe24a7c72f2cca253c4a895cd0b0a2e8c9fc838f1d8a22043fc83b90402295cb34c38d28a93b165d196650daa132c3978ec50b4e1c8c33896690d2d3b16b398ba309ba2ebc5dd852909c21364a8f872f12a2253c2dc91f10afe16145e280dd25320eac9918b93032a295c10081751d8959ce5d196650daa13745d78bbb0a52138426c84cb2a3e1cbc4a8894f0e4a51b433885850b4e03743448bd508461a5c2058f1d076a3f3ab32d51f0e5e2f645dd86e7111a1f1c597967320865992b39c12b026649f452b56718db61a2439252a7a54e1b92b37c72f0b71598e0ba8546acbb16142dd551f8e5e25444a7965d2a3e1c8c72681eb05d2598cb36c10521b9598eb318bd92a3e59ae39785370b6959a617a8ad2acc75974a8f8e4d071e2e8c0fd83b90fe6223c3738bbaaa3f547c5ec8bbb0d9615fc5e284e90ad21cbcb319667a00e295ab31c5632cc6151c0ba9665a4962e4ab31d0c110615986692965fa0ba410aa8fc5a92a3e597636a8bd90d8e1cbc372888d0f8e1c3c1c6924b14ae2e4c597965b8266410a921d2430dc95966180965782664c0ab2ac47f0aad594e16e92b6aca3081c2b2859eac9f39146c281571d4959360268082ac97024404b849cac93024c04b855cac8f49bc8f68496866f0cdc35f56458b9e0fbc2f946258c4a1afab21c5690b71590636f8630aa6f54aca9b56098dbe3fe4b04563f89da13c43eb5537aa6e00cab1ec5d1049e17d2b1dc11d039950860639420ac73079c3eb53a380660614a99433d867a1afa9cfd39f1a724e8c679563787f6127aa8bc5612a2d58d61f784ef0a0558ce14691a2ac631c340e7562b812e58aaaf9c1872be558be16b82dd0cc54eb602193acac5b07c43eb562b879a00ca706c7a71c4633fc0ad8e0c8f4f58a43d38d1cac5305540ab8d42ac4f0b8415256258c9a0a428fcc35323f20d3ab11c4ed2a791f263e483149f330b9413a4f978906125a6b9cd731f2e10b47cc418383061562a9bc135030a54dab10c10d1e7a23b2b0fc6df2c13585435f4f3dac12353c79e8f30aa5b14c4a96561d86a6586e09186beac2b0c2cb0d5609ac2a5822b0dc30d0065348669085131b41586608688ecac2f0b9c13a55ffabfe5492b0ac28304fa356a7c8cd891f22584e1408f76ac233fe401981350a01) (q (ReplayFast.packedGroup 6 0x64285bc1f702a13ea625484b31bf11ed66e08dbb0f6a36fa7afc031005e581a7a7c1551b853cce7b683211f51200e401875e9e5704048fd4aa19542083453a4f1f81fa47fa78bc10108ca139402384b709393c4e39885bc8fdf172c3f74eed846e0b7c1394ee9aa4a07a40e44ebd81fa087a750c151029e031400d80809cff12fc1e984249ce7003400988049cdb08341018a6c9c1f10bc8db4d9f896a19f2662c06100c60caa660c4870ab9275e2bf855893970b9c13c49b38ac6598a4c0c9810d3e53da4c0d4fb0dc925ee2b5926692cf1b149fd49538aca4c2a4a3cff909fd24fe2b1884c9263170c42b886b128e179248bd4370ca1242e02c962a920f1cc429d86f691ff4e2c28f884d26161fc447cc5692ad20ee246fc703290122ee57c867315f522ce0f38093020a42da458c1b503ce064401092228ecb017c3b248af812a024415c47e78c36478a3e9c4b126d91e9e252850b26d91cce080806703f245222c8c09505be0372287c4ab078610421e2c1e3231508862e68662841f3d3c3f841ff83fe245c10789d706c6234429886e9111a1f1c110812b13650886821896719de32cc49f420f83fe04344d3853911a208840ff8917021a269c45a820f00d2019c00b80232b024e6c4e588f304a6091c9db432982b639fa107c72d0ad21c8c338851f0b1e4e2cac0863b139623cc4e785c10cde50d484441ff844223440368069041e07fc1e286c505fe143c45a872d271615a4393939b0b224e6c45a88d11a8a164c0a2838f116a1b4c036806b00d2019c75b8d1d1d1233141948ebb0a1a1f4c9be91f1110a18ec74b85ff050223fa287c8d1041e14940a281ff041e0c74034835f1d490f160ff820f063a23440358069122614940a28e891d4a0d7c9c5863b11bd07fe10781ff078a14e448943c5828a1cb411088b50ad21c9c1c788d10da6043417f83290faa1fcc29c9079130107fe0ff820e873f0e3caac420b81d601ea0ffc1450a3e0c7408688d101a2030c035806900ce087c1ae93a11ebe39ac6898e85025613f417f820d03fe082c74f89a3007a1b9c96d89eb111a0b443e3839f06321f9c13f917e841f043446880d501a2030c035806900ce0f142b4858b116a087c287851f0f4e241c458835d126e254c9d09389041a1b9c365812b09fa39ac69c8ee7041e441ca448f01027e1cca3d3c0d101aa0f142c58569116a2344061821f0a1e13b429e8cef0f4e243c4d188bb12b11e9e068806b004208343d389310dce225c3fc920107711e9e068806b00421e9c4bd830107e2140c095920124fd1e9e37388970ff2480483c450f80d2019c29287a709da143c67788af2106244a457c8af210626f2457c525021a27ac841895e8a1f0d7449b820d1e110f1628788f911a214942b5810d04420344061806900ce087c1e288af0b2608349c7898d126e33bc4ac853913461b2c4f588b302c2055422a8d1a915f143c06180d1043e23e403688af0a264e241b186f51e4122be28780c301a2087c47c80691cd60d8c2b7c6f51ce90f16292856f021a01b4035806900ce241c4878cef041a242c3818e0f115e33047368d091b3e144428683b907760e3c1c9828101d651b41ab873512620bf41e248af841a383c457856f0ae20434036806700ba144c69e81571b3e387c1dc83bb09fa0e4c14080eb1e26202401e917e9c1f01b403580691cce144c7744d9f92261fcc44786e70a7224c247cc8d10a4a03440618d9f11f2243c10f820d1a89367e46885250ad60344061806900ce008400b821f1c1a04e46a2820d12b249444c64d4580da01a46a248f991a2149406880c300da01a403388f9043e1e9c4f589a3041a351673885131e3927ae3658cba91f351b41c788f927160c04a3595810c7623a44cb93c32756266a47cc30111a20344061806900ce49fc10f95ae91771b2c1f888b38a3e32ec2d1c12b24c9143e46880d1018601a4292850f1b3e3cac75e450f916a519c08688d101a2030c036806b00d2019c02e85a31166254c45d8cef1346087c4f5897b041a04ac27e8703129e39cc6a28eed1e3e3c5c821828101d6143c09f8515007a0efc3e2811511f122ce2d188d10a4a0f1c36588b3116a234406880c306ba24dc10f9156916722343e388d1021a0344061806d00d6019c677821f1c1e04ac27e8cbb12b222cc106820f062e0c6c8838d451dda3c7c78b83050e670a0c1df87328b47234429288b528ce0344061806d00d601a4033805d126222bc48383c70d9633bc4458895112e243c10f890b10961fe41068e0f0e06441c1dc8e730b4635147768f1f09fa0b1c07583950a1e04fc2528f170ec6045401e91b29d03174c9294e2589da3cca707c069272e3a04712815b1c1d3a060ab81611ce527ae46880d1018601a410f89a3272e083471281571ce5164628485070b2239b246dc1890d7a0e02110c6d504423a0411089d70a4a2342110d2952706088445a89eb0dba236a508c6b70d6a0624493838b2469236e4a988d101a2030c03488da93d74a5411088b513ad088694a82210daa275a46dc21f06ba56fa110c6d5252a1b7436d8a110d6a0d6c4a988d10ad627ac2b480d301a201b4035806927a63a847b6832124820ecc49388db04423c0a9e9c06b00d2144c9f18e84a7071b544d15295a52a243c37086c70dba24dc1ae82ff2a1e26ca94ac6dd0d8e) (ReplayFast.packedGroup 6 0x774b6656f98d1e3702b7bd1231b96130c8f556f581fa0cb466d96e5050600ecb73502182a636d245bc4531ba51e6620e80c901011cce25887331ba1092eb778dbd058a03f40328d072022373c6e383bf22a240840428dbb006a1194112827d1b9a129407987a7116e201c4068db7218e1e6484f8261063a0c846e2824b2de74a046df56efa03a3754173861504ea0074810501d8ce25bbc6da901d2de6370280ed20b1b8e12cc80e8d071b9e4db4406909f22be36ec87e8dbd05a6180c1128269064247146e256f381fa021423296eaaddf03f4b778dcd2de3119404256ef9baa03f40f491eb1b82408400c96ef01b6403ab77c067225e44c46de8fa91b7d47ae3478dd4a03b40748f556ed877e371a80ec50b0a2640746e78dd10b6e12ec6e096eb8d1e3732b74c50f1a0e373c28591ea80ff01fc80e91eba3d636d280ec50b0a26373c6e8901d0b524994811407f81b213246e885070a26373c6da8467029a006c03f56e781da01eab72c431085e10a466d8dcf203a371ab71c3391b855b86260854eadbf0ccc6e156bf87860f046e48dc708925afa730c08d1cc15b7685d8dd2adb709f41408dd31b76336c34790bb1b995b6607982d3050210c49bf56d784fa21ca399c4ab094a372c6e680970e655b562478dc6a143000c00590a0ad47184c6e952e9a05a372a86dd2831b6d42f60e881509f53374cb5e84272416371c22984651b923ea430183bf217a482c6e380ff011a0b4c0318603113612cc1df831d213236e46e190db1b8a0214213846508265a8c6e6529d8c060efc25984168497089c1259101140624923e0d16b076a075c3e05115a696445494e46118c224ba2b69c4471a1d3f6e1c680a3039d3656b698d9508623f6ab69c429085a3692602c6ff18095b467848d3902be39aa6fec15f02ca059c6fe56cf87123a32602c7010e0630129efd3df1af95b361638764ad97208440b8476ad930c7444d4e99898e109273ec5651cf9004600884109d1b41040f8837e9c6b38d49ad8e291d1a0a0474c535ba6b6351ab63cf2b1ac938fe71f820d0406288271fcaeb0402289a71ace3f1a060a0471a4e9982aa3a62746c1551d195b160928190ad871b0c4264e63841a398c2cf56c1886210a46cc56bf809a0202b5ec0ff01095aee1038d24ad731b0480456b7812e025404983870d7a157282fcffb20be3fda47ec9032d1623f2b5ac1332819277697689dd0a6a26bab59c3fb2c95284e29a8a12ad631b841b1535f812e02549af462b8d6e1aec31554a98aca52a270cc20102663862b57d057043d5ab606780cb25da14dc2c556ab8aca1c0c1039502ad534b5c1f9964aa7ab15949ea4f818d6e3e02b53c09501260ea4a6456a5a18a104ab51c80f27a543ee04a809321f544e644c913926995a8636d85d32b7d5a7e17d82b8ad3b14e493a4313806200bc189559587f60c8aa0ac66d2b2939c699792af10b21a8ca0a456f9ce215bc7355423857a0afca119130ad3700bc27991498aba45242ab5699814e0e2415e82bf0536041ca6f8032ad2f28d48448a20a93b527499756958e125662b49d6931802159452f56938ac6158453054d7a9ae15942b18c32ad230e24b47829b2a995a3e019818f2a655a361f58483093915f623f857d0aad5a2e04a809723595a1e2e8824f21d1522e92583fb015e493ca1494950b5a5a1ca41948b2c895a261be86bead0f0fec92780af071249440c481cb03da433a097c305025e0c5ab42c56510995a0e3378694ad0311c49fc567f8ad24972800d00125614d6642993590d5a179ab3ec553204508ae112822b06290996112827f04c94bd636692f4acf71ab418a56798cde2602b3bc2c504c559d6118890aa06719b481952438d9a490ab39c153005a09eab33c5d30cc556263689588accb3ddc75483211f594aae2e386732555598e2e996538cfe198ab0ec7032011583617589308a9f0f642a7848ca10f04ac8435607869e0d4c0fa961d0299421e821851f210d34ee2ae8d3b0aad57e6afc8fdaab5f4254ad7560385364102aecc6710d2556fe33f862aab5f0b9419f8272ab33091c4c055798b9655a61fd85f28bef1cb483485f72961556612190e8aa3f1324b29550f8cfe52c27b2c4c90982484a79dc6db0cfe18b2193c25b064d359679d8d651aad3cee79d828104fe3d1a79dcf3b05063d9268bc05f1a2d53ee18183169a2f01840328d16a9ef164c1085481806200a4011801d07165532a3ac4ed1981519ea5891bb20d14d8e1e0847726c60f92a24c05709fd4e6614f838306fe1aec09293990ccd51063d08757262550de08c811d0ab150d624183dca7f71ad4b06537f89664dfa9f1c0e100f54f4e0eb80f10ed54ede34584c90e4d4e9617182a4a7371b4412d894aa72f12e4211538f8b6a04142dc5389803e02029c1c42b077e08a42598bc49c27389c6e9819d1c253b1e0d281a11d8d1e6e020879b26253a261408e888f8308443cb87c09d4b4e940b3815b1d494df69be816702b63a5a9bed3831a210ca69be816706514e0e0ae8d74a6fb354c0ae8d0a9cbf09e413a833b21290c6672f8318a52b015c09c5267ac0a04e2920d02f243548d6088817aa40307c41bd92049cab39742188e54a3ff08dc30a8274a3f7150c2bb51b78a7e064a8d9c3310676462e30786bea2ff1b343658ba4a2af0c1c1b6514983e6))))) (q (q (q (ReplayFast.packedGroup 6 0x74406c916b2e82107c93783bd0796372c6e3808f007a4e1c404880107ca370c6e985df232945ae8088dbd05a245aaba0d741270d478e8f18dd2ae834af46e4937b889e374a95ec7bf1b9a40446de806303a212949bd8db503ea07bc0fb81e91b8a36dc6e88db905a2022c2c980f1102a207c95e8cdb0862135295ed2bd2e815d1e21491b4a57b1efc6e684a526f636d40f78db7011607448088dbd00c607a46dc80f103ea37141688767107a07dc6e897451b9e141c95e574588ce374a9bdd7471b72056c66d97451b9e03149bd8dd2ae8f1efc6e684a5202236f403f81e703da07ac66d8db71ba23714076851311415d163df8dcd094a40446de850b02ba36e403f81e703d6336c6db8dc501da22823dfc7bf1ba512d625884b51b911efe3df8cdb08ca5d0606280848f7f1efc8b5d7411b8912d625a84ad1baa45ac6e55739854e36ea8b5c3d31a1d1efeba28db503d236e407481ef1b6e022c0fb8dd1202236f41688dd300c6074406c93872e72372425888150f7e5d1c6e0828122d55d1e06b91e4ae8b374c06c80c5270e056c2309121a24236e2ba1c2a71b815d060f581f52e7636e2b9fc23f0549470e152848d06ca470ab88c0ef01d64e766dc807f19b5404680880d7273a370a808d0112e2236d2b9ed6df1b895cd630d8274a02340446ea90d319b54046b9a9010ae77056c6da5735845e08dc062914305715cbe22881c183820202b88c07f1b725bb60628dd302ba02142338dcea023035c3e9d71104e91cfe6e780c501ae4e1c66d807f1b72407c0ae801d1b6a370c39f8dbd067209ca39fcdcf270e336c03f8db902ba36d40f78db7018a0b4439f8dd28813141c20487d28e7f059c66d90111b8e021422984651b923734078873ea1a7434c9c3cdcf2546059c0f48db8a1a7434cb978db8a1a7035c0ad8db51b86434c9ce8dbca1a70364b9a8dd302b636d46e186f52e72372407481d100be07d46e282d503de36dc0458767107a1da441f8809218a07dc6e890d31b3e192c9c3842708b65bb420953879ba236dc0e880d90a7a163492685770a86372c9c3848cae73113c910841d2e6f0f5428150d38bfa180c8698dc8ae5f5cbc6e95735896a5ccc6e881f725454e7619c939cae6712cc25484af1b9237346e5844b20595cc62898414ae5f036406280d7201e37043478dcd2e5b1184890572b801a36fc20b85fd259d5bbe776808d1b7d5b5618e8272a5230cb46ee454f8cc6153a1a5d01f19b50d163138e98847307d40a94035996a129416c80ed086208e4b6a8035007600f46dd8dc7045e4a4211cc0650e9a1d4485384130bfa4b3c13a82791b7e00b411c834506961afc6e296ff03a207940ee8dd11b6e154490694810fad5b5621880ed094a019416c96e726de36dc045936d0bfa18542098dd5218a4e741a28dc505aa0774404539d84e600b40a7536d85b24b3413c96fb1b7540760819154901b128c1e0847684970b9c263868a80ff374cb958dc9203a37549ce8d071b9e01fc25884a51ba23734232901680ff03f48088dc72dde36f480e8dd523fe01fc9b6824b101a36d484f9099063a4544b6a8dbaae57114c9e656d5844a098413e939da72a3702963c5fd273a373416f8dbf05b237041738dd500c20b0496396ff107e431433e864d1ba6372c30d8dc9082e0efcb6a539d85b2370417391ea801f078403083210012202485a90d5001e09a2004c00900164e72b94c2c105b20b6c6de8dc504520c849a5c2690ee24d2ab93cdb52e4b0d146e257238a265c863908dd0ae3f0d140a9961b8242586ab8ec227059609fc131571b820636e407f971982b6336ab8bcdcb1cfe3722b8ac15b20415c4e28990209feb5b7c7fa97118c2a374ab87cdcd2e1b11346e9570b8c960a92b84c019012e03046e58dd3010211946e684530b6e3722b83c06701fe0372b82c2a71b7d5c0e21884331b9a169c6e7570183ae0b1c40a56ff811a0b344045133858a0b2c6e091331b7d5bf619684a5094612a46e48dcb1baa5a8c73f56fb84fe370c19c8dbca51f0f4494754c383c247ee6e183391b6916deb3980f100ca128c04785b71b8247fc8fd880903ae07646e28dd10d1e1e9e3908dd48b6f530c6e8920b1b8e03fc07884a30b6e407c6e7801b1c1e208c86287a7221e36d2a61c0f10946164c26a8823218a143c28385b71b9d47ee25190c50a1e03c4032808f23fe530c6e881d90b26144c3b38db5107a4dbc8fd8db6a987530c0ea81d32def36d4b74d36f1b6d530e8ff8065011e128c0788763102e205440f94c301e2128c7078dcead9b117cb2654c38946023c233904b1b76530c6e496cd0b1a46840428dc7018a03243118d14a98746bc2fe861b29855b36251881f2342371c21484d4a3ff0b0416182c5059236fc6de91ff1ba959ce2148dc7009a109c041414b84fa089416284a500ca03cc06484c9098637446e5808f029636e40ec8593102a207c6e99673085240446e35673894a13520a5c08f094a0194b729673101a431484f880904c2078c0ef831d1b6a052c6db5673add2374a95fd6e500ca37040798283007601ec3a690ab2ce636f416282252db209846ea831d0992130c6e88dcb257e436e0f181df21b636d2b39d6e51b8203cc141803b00f61d3485384a12dee17f4b7c8dd50992130c6e88dcb011e143c2898db52ce64dbc1a28db71b8a) (q (ReplayFast.packedGroup 6 0x180c2a180b310de206c6cf88a3040b192c3148dbe816703b46e684bb1ba212dc6e58543016642b441e817b0aee06642c68205207a36e23ddcdd50f76047c6db808b016a077405c8dbd00c65b243b5881d0ed220fc84f802f2dc63744b7486031b92374c73f84212696372c2238dcd0a8634546e356e9871e02e46de8121023e02d401681c11b3e192c3148dbf23b23cd2b71d6c9005e46c46e490b7017236f43018063023e36dc04580b503ba1da484f831d1e6a09a481b8dbf044a5b6cb65d7431b755b2625984af2e2d1eee36d8dd5023e36dc0ee838f017236f4031808b0246048405a810b005e00b435f85d30c5236fc11483690f760a543268dcb2ce61d9c856817f0a7e40ac3955673805e008401381c1095212cc6e68dc928ae467a3ddc08b016a042c3dd90c7215a1d8c0bf84b3095e14fc6e490471b9518a69b882a481735b8c05c46218c4218a435f516b88f60d94b85503b838205423e9c02d04e90d160178344817300b413940b5816a0b040168273016a02e46ea82d52e7918960a3903b0a1d02f6218967319b502e605a82c1005a1f4a05bc61f0c4902d6160802f0036008401381c11b7a0b4c16882c51baa37146e080b525765c1c6dc8cdb017254ac05e868b016e44ce3088dd2817b36f41688dc505a63754b908dbd059636fc1698dd50cba372c32582d11b8a02e41bd8db706ca02f40858543269a1e2440e8478817336f41628dc10382009c16080b52e0e336c1688dc500424aec6dc82cb1b7e0b4c6ea802d054a0ecc18696c9016f048cb9d40b59b7a0b4c6ea84c31b96131c6e483c30992374401091331b9a0b2c6df82c51b820b446e280bd017202dc05a82c1021600b434182a5054e0d941bd8dbb1b6e08942a1934d0f061e2439c8841007615dc66d859322d544ce1698dd5038212f489956c98e3a196c35f56a58e461acc330562583ca42f419a8dc4a7a7078c0ef96f6a72b017c2c784a701da205440f88a6a70705346da536d8952372c9c1864d07825b2a9a0c031084a39fc74c8421094213146e58dd51ba24d046de82371b7e19346e9844f08a6111c6e78cdb1b8e163c1e096cb114d4d062628dd10942374c213844f08a6111c6e78cdb1b8e163c1e0803d114e4d04410827f102e36ec23b82310c9a36fa9a5c44d233d38e616985130c064d2a701c4a905aa202265acdc50e7f07846da81dd2dd110260e0814c84170a0410543438bfa1cfa02dc59303b237242528dd308ce10246e740359b8e37241df84a500ca025c21380ed038213047018dd51c7236e401a806701fe5c1c897913105b636f46df8dc50c06075cb5296fe806b025c2608e031baa38e46dc8dc91b8e109c26581c119b611ac01a85fd0c0636f496682d9225e32d402d92cf1fde09d4016971b0a9e0d0c6da4035877e1294032841302b6203c6e18db5006a42dc9b78dbd066a36dc1698dc501164f4a71cc4cb038201fc0818e3908d1380e2608dc91b8e109c26581c105ba5c1c2358e03201e36e2701c1c109820b74b838cdb1c06056c6da8069221e42dc00d802f0246182cb0f4e03807a0efc252806501da3d543908dbf1b8a02340eb82cd0eca1d8c0ad8db526da443c6de810b1c05383e2528e0e867b0c34091833ca70f184c73f538381da372c25184d486ab17f46e9846706a94af61748e40a38b11940838084a1bb0b7486e519584fa5b746dd50fd82ce36e487e8dbd21e65b6c6e050fd877e12cc21585fd08264314032851f21fa370407582831b764a8c85783391b8a3bb485e96ff1b7d43f60b390fd1b7143ce03f8cdb020e07046de90f322f309fc6dd82b122f143ce6de85fd201e0b5c6df88732706193481ccdc70e77123c6e54011802207940ec8dc5238a36e2008c43101da12cc03282cf011a1d9c40a876b20721d3440790f30e76180c6de92cd1fde36ec18e803b00f64db46da851300220f1239dc08d059e12cc879806501da1da484f876b101e10c40e0873b2e6236d49b68dbd2d920542879c06501da1dac4078431038217f439d97311b6a05340a8830d02465bec9448feb1b75434e326867ca0230b3cb12479d8f3a1efe8798dbc8f3b1efc66d85fd094a03b403281c10c06375426482dd0d161c843258dc5202244c406e8dbf012608a43ce8db6a02301a46da93951bb91efe0e0807f1b725c242db8dcb098244bcb838dbd05ba180c6ea473f8c064b3c6de441f820202120e8d09f1e6907068698cdb03a2109c95e8dc901b203140e041d18f7e37340e884a71ba207dc0f68db51b725c643df8dcd03a2128c6e592bd1b92107c6e784512059107e3df8dcd03a2129c6e881f71b6a07b40ae8db883a31efc6e680ed083e46546dc90d319b61cfc6e281f51b6a4e1c3df8dcd01da4af46e490111b7a0744062815d1b9e11448a996bd1b7634046e0473fa1a6336c8ca8db9257a372406c80c52dda36d4b9781f70e7e37429cec15d1b9d4e1e3df8dcd01da4af46e490111b7a0364047808b016a372c6db83d303de07c40f98db51b8a37440078509083a11446e750d39ba64af46e490d31baa184c6e19387089e0d528cac7bf1b9a03b420f90111b7a074403f81e703d6336c6db8dc501160b443b0828121a637049ca8dd481db03b4078939ca2d701fc6dc441f8bfa4af46e4841f19b622dc95e8dc901b2108a20fc5fd257a37248088dbd00c6) (ReplayFast.packedGroup 6 0x374c58690351b912c366de8063038212cc3b180ed01d237346dc90f3219e373a03ac8ab0f4202cc0e98dc105b236f4031811f1b6e0b5c6df82290172022c05a96c90ec62c346e481131f5201d466d4b0d8166036c01784249157047c6db80b303a6370416d8dc505ae36fc1b482d91b7a08a405c80db016a042c01790c70f020a540bf864b0c9a229629f848d1b95074e0e98dbd1b860ce481d47a58c32462a0e9d6db03a51e16b8886031a0236ec34796dd1b99074e01781d3095212cc6e68dc92696374a0e9d7110036074c66d868f1ba6406c6e641d38172047c6db808b016a02cc06d802f0382074c6e4860323b240da0e9c425083a17f42138760817302cc06d80c7023e36dc0918121016a00bc01080270162077c0e981dd1ba236e46e2902700fe4aec1728dd519b637046de8281115637249bf96d9084e5c0c2728dcc8167009c01081c10f0a03740598db9065a22946ea901d2df102ce4528dd52ce6047c6db81d301662c346e588a51baa1e94013802103821e1406e80df017236f4031808b016a042c017802d0ece1da4856883f1cc219f46df864b238502ce0598dc9161a22a66e585fd1cfd02ce4528dd50f4a009c01081c10f0a037406f80b31b8a02e46de811f1b6e02d430184b311512c364528dd50f4a009c01081c10f0a037406f80b31b8a02e46de811f1b6e02d42578b0d1b92180c454cb0f1b72074c4544b0f81be01fc19696e526fe336a586c7850246048401788ab884a1b6c35f860d1ba522a60459037063a44f2452c7a5004e00840e0878501ba037c0598dc5017236f4031811f1b6e022c0918121016a042c017802d0e3a1c8435f8dd103be21fc6e584ad0a861d9c3b590ad103a4d341b288a5054a36fc73085fd0d15229632585d32bed1e9601380210f0a02cc6e280b91b7a048c090802f1ba61e946e488ab08a6113c66d8dcf0502370495d881b82ce36e23d2c027004207043c280dd01be02cc6e280b91b7a018c08f8db7011602d4085802f0f4a375430196db09663704b8392bb020e336c6dc8dcd03a6370c3b387691152472c856883f1b960d940bf853f0cfa192c24647a5805e047c09081230f0a009c01081c101ba02e46de8dd30c22206c06f80b31b8a018c6db808b016a1c7435f87211ba2077c3b5881d0f4a372c43fc6591e7d1e961e1929e8f0b02cc6e280b91b7a018c08f8db70116048405a84a1161a42f43d287851b9245acb6d8dc11b8641048e547858f4a02e46de8b0d217a36fc11484a1019202cc6e28063023e36dc04580b50216131425f84c71ba2372c6ea81df0a8619343b58785103a0d9445296bf19b60a046e191cb1b811e9605c8dbd161a42f46df811f1b6e048c43f8dc9098a12fc2638dd10abe372c6ea81df0a8619343d28b0e90ff452c6e680b91b7a2c3485e8dbf0942018c08f8db7011602d443f916b9baa13242618dd11b96077c2a183c30ed6207423a487f8452128408f8db7016a006c08986030f52398440781df10fe37441e184c11b95452e58690bd1b7e128406480b31b8a02e46de811f1b6e02d401384b922ea12ec6e48dd51ba2180c0ef8e60961b02cc6e280b91b7a047c6db8123038203b43dd8dcd1baa12e425d84b71b9237442af8dcb0c06150c8a58b0d19b603ac0748dc11b72433c6e7850721e631ea586cdb701da373425b8dcb097637442a184b91baa01fc6dc80ef1b822c348e2862e961b36f40768dcd097237243018b0ca2975b6c8f88dc0a17b02cc6e2914b1b860cd485e514b8942032405c8dbd00c6047c6db808b016a006c3b3876910121dac856909f218a20741028dd522d612fc25b8dc91b9a180c43f801302265b6c17d8dc090ff1284064841310fe452a8b5c11f1b6e022c05a84a1017236f40318767215a1dac40e82051baa202486280c90216006c0168dcb0f4a0a941b2934d1ba2131425d8dc91b9a180c1e191230826452e66d842701011e966e584a1011602d4031876b103a192c3d285431ba213146e483c308ed1e962508478840b1284085802d098e13242618dc91ba2372c2a1934d078645aa059c0b91b7a018c08f8db70116048405a810b005a0e3c0ee80b30f761e94856914b0942131c26484c30ed637246e88dcb103a150c9a683c306d2081423d514b8166048c0909133005e02cc9b087bb023e36dc04580b503ba02e46de80630242048c40d87690f7a0e3c016914b0c5236fcb71c229051d452e031864b0e361afc32d914aa6c302cc3dd811f1b6e022c05a81dd017236f4031802f0242048c40d876b103a1e94856838f021600b46e893611b96150c9a683691b7e18a432595f788f60f0c43753619b6e3cfc031864b0cba452eafb8dbe9037206c6e884b110df3a646e4481b9d3237249b084ab1b951e9605987bb023e36dc0ee80b91b7a018c0458123024202d43b387a5094a128c6e48dcb0c3a39fa3d2c02f0242048c059811f1b6e077404580b5017236f403187bb0ece009c01081c1094203744378dd10f4a0e3c0168dcd229604046e08cdb0502206c6e484ab1b964d842fe831f1b7e197431453618d1640f632c8d9f8e361afa437c4a70962372440dc61d2e1e4d823ddc021004e070406f80ed01ba12f46e640b3823e36dc0ee838f017236f409080b502160084013802d038237543dd80df01da03746e684b9097612dc6e48dd11b96))) (q (ReplayFast.packedGroup 6 0x1eec43781131baa01d46da81db01160d146e48061016a128426184c9097a1dac6e58dd11b9a203c05c40b38226375403a8db503b6022c1a28dc900c202d46e0971102f21dac40780b30986132425e8dcb1ba2373405cc3c30a2602f420840b39b825c4403a8db503b602d4045806102f21dac4208763218e02e46de81150642371418e80b3022637543908dd1040a36fc05c8dbd04520d146e480751b6a144c0ed80b5005e07042bd853f0a86372c246864b23020a52102c3451b9201d46da81131baa370408a80b91b7a0c846e287211ba2144cb8881db016a022c03081790ed62104017857b0a7e150c6e5865d091905e603a8db5017236f408a83211b8a044c6ea83451b9212c4b9041159b8202cc1a28dc900ea36d40108027038205e46e2820509421294399811501b908166e081791b8a5c440898dd500ea36d40ed808b068a372405a810b2e4642d20bcc0b32e22044c6ea80b91b7a01d46da81db01160d146e48061016a00b40e085090ec61da4450876102f21e0440b87eb0a26142c6df83651ba2373c10282a50c9619746e583c308f614fc2c585a907420ed46dc4509868a372403a8db50042009c0e084a1094a037425bcdcd02020456196878681675c440898dd5017236f403a8db503b60d146e4810b005e036c17482e31b8a36fc190836901661d840bf84ab0a7e372c342848c822702e46de80751b6a076c04583451b9202d430184b3022604546e097110f0a142466d83212036371208ac11301b60d146e480b91b7a180c03a8db503b6042c0e082d705b636fc6e282292e520da41908e390a16226c2848dd11b9e1e8407687811b9a3ac40bf4113868a372405c8dbd0c0601d46da810b0042009c0e081150226037c076839d01ba373419084bb096e37146e88dcb230244e2089c3451b9212cc05c8dbd0c0601d46da81db0116018405a87690ed6427c40785090a2a3704b6d81130026051420b451580ea36d405c8dbd0a120c846e283451b9212cc0ed80b5011601843b5880f0ed220fc3b18781022a180c085802f03820ecc1b2867d02fe192c29f8e4119b60bec8f280c91b9a12348918dca8a130d146e484b300ea36d40ed80b5011601843b5880f0ed2427c05c8dbd0c0640dc13496db002608946e084131b76109c03c901319b504561a28dc9096602e46de860300ea05c46da81db0116018405a810b197a32fc18e830d0252139c1ce87690ed642d481b909f101e1454b6d82690026089408a84130f5656aa1cec3451b9201d46da810b0042009c0e080df01da03746e684bb096e374490a8dca817300b41ce80b92e2222e46e040b9873a1424016879905be0b9416c8dbf1b8a370405c87608f330e743e94509868a372403a8db50042009c0e084a1096612946ea8dcd05ce59b406e81010f0d0e76016839d05ca5b7c139439d873a03b4b888dcd1b820b648f2439d9ba6183c017801b0042009c016839d1b825824877439d80ea36d42fe8dc51ba618546ea860f0a1201841a28dc90966076c05a808b0ed220fc3b08dbf02f20d94a00864b0cf905e61a28dc900ea36d404581db021602d485a850b1b9e144c6e880610ec61e041ce81791b7206648b14761868a372403a8db50116076c08580b5216a142c6e785131ba201843b18781237e0da40cc839d22c636e2284c3451b92375425980751b6a076c0458061016a042c017802d063a0d2c6e0971104e63bb43b1876901b636fc3c0883f06d205fc29f8663091a434c6e5441b897237321a2c41b00ea36d40a080751b6a106c45b8dbd064237143cc8cdb068a14242fe831d016a00bc00d8021004e070480d87611b820ecc36d952b110e09fc6e98dbb0c1a1afc09383891c5d221e01380751b6a106c1908dc5016a14242fe83450f32336c80d831d03821d846e088871b9a03b47308dbf250236dc0458805044a5ce23b0c79919b60d1428485fd016a00bcb888281203a131c20e842721421d8280ecdd31baa00bc347934b1b99406e16d82e11b8236fcb8882811cc122de284861b1ba51e6645b802f00361e62452c0c908390d1620d80751b6a22946e684a9094e37546e883451b7a0c847d4c7211b89229601784a111492c366e292991b7d22ae03a8db50042009c0e091bb020e371489783211b79142603a802f1156108220dc0751b6a02d4085802f161a128426284bf097237446e58dcd03c6023c07690b50a12373c20d937b0841106e58684c51ba201d46da84a103c612e46e680ed016a12fc6e5808f00c21da484f80c9003617f420d808119b6374c30d8dbd1e6a099c1328dbf05025b2a586c02f161a10723f3c7e71ba50d1625483451ba92c3e587807a9a030a041058b0f800a0982586c075115736d44558cdb26f64a8a455c07f08a24e746dc48a5ae1a10723b8c7711e6921be06e970702061e1e6ee8cda86970b6401696d483a742d405cc31d04ed02ce3c387bd2dc501d601780751baa074c43780b300ea37541738dbd01720b8c6df801b018e0b746e0811f10fa0c7481d411f85020d2a05cc0b300ea37541738dbd00c6047c6db82e91b8a0b8c6df836904520b746e097110172036c04580b5021600bc3d090d5218e1e04404829502fe12ac32588a483a701d46ea8123024244ca03ac0b90166047c6db808b0246048405a81d31b820b5c16c8dbf1b7a22ac03a8fa919b6) (q (ReplayFast.packedGroup 6 0x429c1a18412801f12c46e4844d0969003608390dc801300bc1a28dc9016636dc09281270012128425984b1095637546e88dcb0aa640f4246400980ea36d40108027038200246e8800f00e2375426480dd096e00340588db8801b0d146e496e500e237540048dd1023e01fc66d80751b6a02d40308013001e003408a8347231d047e0388dd503a636f40048dd10042009c0588db900fe547c66d82811b8102c603a8db50036056c2848cda80e301d46da801b00e237040588db902b6413466d40b1801e01c48078dc080e30d146e481d31b7a180c0048dd1001e003400980751b6a02d401080272db602e40ea8db900fe485c66d96d91b99003e00981d31b7a0d146e480751b6a02d405880711baa180c0078dc505b60b846e08dbf2db61a3c18f8dcd0f52203c961929d207102c606d801303a636f40048dd1068a372403a8db5021602c407697111b9a370445582dd05ae051c6ea8dbf0ee6180c0e840718026074c6de80751b6a02d408582e905c637146df81e106424502009c1d31b7a00246e883451b9201d46da81c10a16373c00980ed2e2200346e68dc101b6169c45582dd05ae162c6ea8dbf0c063cd49f7839c80270d146e480751b6a142c6e781d31b7a00246e880b31b6e0084013801303aa07846dc8dc500fe16a43908cdb1baa01c490b8dcd2db237049ab92b680e316a406380db2046061c10e401383a636f41a28dc90026371403882db05c20ba46e08dbf1baa023411486032db64dda038c071022a099c6ea407180ea36d40e98dbd00e20c740098dc5068a37240048dd1016636dc03080b503821d8c863811f04b2095c94083b31b7e0d94880425983a636f40598db7016a3984b79411f8c061e9a038c0131b8a00246e8827b0f4d004e1a28dc900ea36d42858dcf03a636f403080b50642047c13d8dd5022a20243b1875121aa004c205840d1ba601c469f8b0f069636ea038c1d31b7a01d46da80610216006c12c873700e211ec66d401380ea36d405a80611012435486281d31b7a0d146e4903704d2004c1128dd3082636ec03c834ba096336a13dc11f03a636f40048dd1016636dc1a28dc900ea36d403080b50042180c1338809206e431486a96db04d23704009822522b2104c6dd8dcd0862457c66d4267868a37240e98dbd0c0619c40048dd1016636dc017808d011e1f7c6df8dcb0982154c246865f288d047e0e98dbd001237440598db7068a372401780db023e02340478dbf1b960b8c2a9848d1baa197c30194470fbd047e13d8dc1018e074c6de80751b6a018405a801b101243541338dd505c636fc08f887c84cf0d146e480b50c065b6c133427b83a636f41a28dc900ea36d403080b505ba0b5c6ea8dbf0c06023484e8f3483a700246e883451b9201d46da8061016a070413d80db05be0b9416c82e71b7e37146e08dd5011a0784b88876b103a0e741a58db903a6142c2c585a91b9d074e0e980751b6a09ec16c8dc12e220b946e281e1258d0d2e13d81d305be36fc04680b505b23704b8880751b6a01841728dc503c21da43f583b507424b1a0e9c27b05be36fc04680b505b23704b8880751b6a01841728dc503c21da43f5810b005a0d2c6dc83b503a60e860f0814507410e760598db7068a372429f85531146372a1a5c27b05be36fc04680b505b23704b8880751b6a01841728dc503c21dac40e82e71baa036c0048dd1016636dc1a28dc90696142c6e785a90226408c6e5853f11450d2e13d82d91b825c4403a8db505ca37140f082df1b7e023405a810b005a074a1a3c1e11f5109ee0598db7024e00bc00d8021004e00b413982752c3e183c6e94113898259f2006c021004e070406f80ed01ba12ec6e64009805a00246de811305ca5b540048dbd02260b9403a8db503c60d146e48513016636dc0938125016a042c01683c50eea203c1a590b5011a023c0068dbf1b96105c1bd85fd280209ec32f83470d7d0d2e016839c822700246de802d1b8a044c1a597111b820b641cec39d0bfa09d21a5cdc506960d146e4810b00ea36d408983c50eea203c3b780091b7a078c28980b31b6e049403080b5005a42d4b7f800d1b7e105c16f85fd04f61b741a8434b868a372408580751b6a044c1e28775101e1dbc0048dbd03c6144c03080b5069642d4b7f972a869702cc6db81272e22370416c8e5f0bfa0e72089c0091b7a0d2c6e09711063a01d46da81e3068a3724289802d04ee4b1c13940098cba044c6e083451b9214546ea86030af601d46da81e30a2602d4085839d001242d232ec5150ad20c746e194b106c115ee1a28dc900ea36d408582d705b636fc6e283210ee20f1228ac1131b8201d46da81e3068a372428980b31b6e02d408581c105ba1eec08a90b50a2a0c741908db91b8a040c1d98185042d04560598db7005e00b4046808f1b7e04546e545158226370416e87bb00ea36d40f183451b92144c05a810b216a056c1908cdb257a3712089c0751b6a006c0898cdb00fe36e4284c15d1b9e11eeba28082840b19749d241798c065b6c05c4113ae2201d46da81e3068a372428980b31b6e02d4017802d050202e43018dd51ba6044c046808f1b7e372c171811589861974152818f0919044e03a8db5016a078c6e183451b92144c08590b525460c7488d40b9a44a39cc20b40b38166044c6ea80751b6a008401381c105ba) (ReplayFast.packedGroup 6 0x373c27b8dc6843b02d46e6806b038212e406e802b1ba6186c22691ec83a702d46e6806b002200d466d81c103a6374425d859101ba36fc0078dd50c9a087421380b11b764b149af8902843b12ec01a8cdb09ca5c0c47841d3816a373400880090382003c6ea81d305920f0c255808f2e2200d466d805f0012070440490c5043a22641338416843b0b24b88808f006a336c02f876b103a19cc23b41d3843a078c81040b59ba6004405a80ed8c2a47aa05ac0ed1b92004417581c12df209d412b9336802337046e980b5056237340088dbd05b203b630d81d280230ac46e68dc1016a01b40e0834b002212a42518dd51b960b7404b80dc8023370400891431ba900466e08011068a36fc16582b11b9a03b401a8cdb00be0e74046880921aa3cd418e834b016a01b400481c1078a372c04b80dd05b60d546e243c59b8200441a28dbf05960ac46e680ed006a336c02f839d011a1dac3f690d2873b37048de8cb486970d146df8229059600d466d8dc3056237340768dc1016a017c25084c5097e131c6e88dcb1baa0d2cb1281e31b690d2e04687690f7a40421a2c03519b60d1413f96ca868b0ac46e680ed1b8202d403680110382370c1a291312e86128426284bf098e36ec6e88dcb1baa0894047936905a6427c1ce8804868b370c1588dcd01da370405a806d0022374c01a8cdb00be07046df808d05960c7c86a909f06960d1406e84a1098a1da46e8839dac4a4d246da43459b7e025c48083451b950d2e6df808d01da00d466d805f05ba0b6c6ea8dc5196a380a1a2c60d0c2619a46ea864d12050ac66e081c11ba602d425c83451b7a01b48988dbf04521134272800f1baa004415887a1218e404497442b1806a336cb8e8f351b760c741588dc328aa0d6a1a2c2d90c364cda05ac7bf0696372401a8cdb068a372c2478dc7085a37241a583451b96123c6e383bf001e37542598011006a336c02f8413078a43148f8839d05f637146dc82d701d202d21cec34b006a336c0e09178868b37241a5800f1baa12cc1a28011006a336c1e1839d01d236e41d08413100e431c17d82d71b7e08a480843c589662f147b382292e0a36ea1d0c03519b6109c21984e50b5e373a1cec08f0696003c6ea82d31b9212cc01a8cdb00be47c417d82d7196a36fc3b4864d045244d21a5c345073a0d2c6df439d873a372c6e48dcd0f7e004401a8cdb2246201c8638229228640446ea439d9b923734252803519b603b41a2805f0012070404b912f1b7a0d2c6df82fb22860b6c6ea8dc5196a5bfc86a889b06cf0c741aac32120410d2e0e0938d22610d1606d82fa868710c4b734011802236f42fe91431baa180c6e4834324de0d146e6844309390d16a028344868f5c546dc43459ba6450c6ea80111b7a180c6e485fd068649bc6e5803519b636fc1a2909b1b8d0d1632684af007a10dc9b185df0c850d0e21380111b7a374c8a18dd505a6113422784471b9a371c1a181c100da44c46df8dcf0bfa39fc6e681c126da16342cd821f1b710d0e26284bf1ba2372c04784471b8e113c6e7803519b64f4c9ca41bd84fe089401d81bd2dcd004616c801123ca3732008c5fd1ba64b3c6df81c12286375416c93370686372401a8cdb00221e746e8434385b2074c20d427ba12a09d2133d1fb2e250136026901e806b374c1338dd5006a372403fc4531a1e007c041403584ce375401a8dc123fe09646e680ed00fe36e40388db503aa0184252815d1b9e119c7a7964d2096371c6dd842904f620248628355029509ee04688ef1b7e09f46de8615259d099e01a8dc104b25baa02dc4530c364a142114035ad7a482c6e382591b9a01fc6dc84531b92016c2db8dd1006a372a12cc465083d052e252842922f502f66e48dbd017a36ec0a591ea817b0b1403280ed0942032400481c10d1e375426184c91b96374404783c3017a4f4c3b488151012427c3a690c51ba61044b898507063a373c587920319b5052e16282eb0986372c2648dd1017a023c07684a101b607040a58cdb00764afc3b281d91b71095e6ea84c31b9613246e880bd0786023c111806501da128400481c1197a32fc12a822f046e36ec6df82c304ae1da44048ead0f7a431494384110826193cb8985110a1a144c3588db506ce5c9212bd0db043b078c0f2972683a7374c9a0973483a3040c6dc81539b860ce4b9d4127858a00240e0875121aa3404951831d02a5047e14082c52e22017c2fe90a1102a12a46e986131ba904566e782c92e2210cc08a8dbd2db64dfa08acfe706724a8a05cc5cd0bf102c601d82c92e224dfc03d8dbd0e9a01ac86c80b0816b36fc0eb96fe81630704164928726fe36fc2c88dbc801f003c0808cdb1ba602d46dc80090382056c9c1400f897a374c0e0811f016237041628dd3022a370c05a8db92e2212f400481c1024e373c23086f509ca191c2d385fd0c2637446e4800f03b202e42899382824f374cb788cdb016a206a08ac4bd038204546de8281232a336a08fcdbd022b0b9c30a9336816b045405a8dce822b041425e972c816b01fc66d80090382147c0a692a281670f2cb6940b185ba4792038c0090811004e1e184af214e104c3018dbd0bfa01943fd90d9011e00240e080131b7e228c326853f00e2370416c827504460a541b2836900eb1f5c6db407180120704b88881503c24e0a009c3c3095e)))) (q (q (ReplayFast.packedGroup 6 0x21f46e88dbf0556461a005c08d0116002c6df8db71d0e0982039c0711b6a003c01a8cdb050202c2008d2211b91000e0388db5001e00d466d80b1000600d466d801105060a0405e8dbb045e36f2008c00f01be00d466d805f00e236d46e281e10022202486a88150e9a000c06480bb1b8e01ec6de8321206e340405a85fd00e60d0c8c18dc880f7000c0388db51b8a078401a8cdb00be003c06f8011102a1d3405d8dc7018e00240e097151b7242fc03d8dba8023000c6e280711b6a003c06380c300120234047800b1b7e372c0088dbb0462242c6e380bd01761d3485580ed217e36f2076c32104c102f600780c7006a336c14082731b7902ee007803519b600240e08075065a0d1a008c00300e236d46e2803519b60a0c0088dbd06422392008d6ef0007371400180111b7901ee00780c900f500460388db5001e00d466d8011016337040818ddc802300440468dbf00e236d4007803519b64a446e980ed259d00460388db503c2003c06f80c7006a336c02f881510121d3486280b5002202c46e08dc700ea0a0c6e98dbb26ba4b146e485fd029502d60388db5096e003a058c0711b6a078401a8cdb00be003c06f88150e9a032406180c10012132c0088dc10212370c198833b002636ec03dd6f50fce3722009c22f251d0046007803503a2336a001c31d00e236d46e281e1001e037c064803519b64a8c0ad8db9065a040c6e082810022371c9108dc9086202d4001800b23ce082a008c03d00ea10dc3b2874d001642ac130400f8026003c6e6807b1b9201b400880711b6a07840ed81e31b8a36dc6e88093204e47aa009c00f1b9a02c403d8dc90022004c6de82c5006a336c14097110176371c01e84370eca428404788a8817702c403d8dc90022004c6de82c5006a336c140971100be0f2c05d8809011e372c05e85fd2142109c81640bd80f637240478dcb097e478a05dc07b1b9202ec20e800f1b9a01ec6e48011098e47aa05dc03519b600440098dbd0502003c6e6875100ea371c03d8dc9084e11140934075807a10dcb73400f801e02f403d8dc902a602ec6e58dd500f6372425c81c100da02f408f8113253236fc32680131b7a08a40588011058a00d466d828100120c7c3d090c7102e0a541b284790a7e05dc03a411f8176372c047807b1b9212e4058806d0022004c6de82c5006a336c1409711038205e4730811f161905e603d8dc9017a054e2fe9396823f02c400880131b7a0b1401a8cdb05025c4400481c106ce40da089cdc503ca075c6e890171b7102f603d970d1b9102ee03d8dc92e1a40b2058c03519b601c495180711b6a128403d8dc9006a336c0588dd1094e3734225815b224102c6b998dd500f637249a18dc70162373422596a3256502c601a8cdb007a02ec03d8dc90022004c6de8281094610dcb738dcb0e9a047c73f407b8012070403d80bb016101ee00481c102a60c748108113006a336c00880131b7a0a04162807b1b9a02f4b8887350382078c0ea8dd11b725c0c10f4141863a00240e081412041054e089807b1b9a00d466d80112e22004c6de82c5050202f40078dd50e6a10b46e3811517aa1cea08ac0090382050c9c1411380120704058c14d016102f630180bc816301ec6e680b1017b003c6ea40b1806a336c00880131b7a36d403d8dcd058a0a04b88937f096605e421384330a26373c6e885a7202901ee2018011002636f4162803519b60a04b8881c12db202f421884a51baa01ec6df809505c603740348db5016222b405ac05f10121d948c790d5000a051413040b183c202d46e2407b802636f401a8cdb00220a04b6c8dd5080602f403d8dc505d202c405a8db523be024c6db81df2e4102d60f197208163004c6de8229011a129401a8cdb0862004416282812e22017c00481c11012463c86a8261028a4e0a03dc0131b7a08a404684a5006a336c00882c505025c4402f800903821cfc40490d506ce0982009c011016a0b9c6ea96eb016a0b946e282df1b7e0b9c6ea82c100225c4401a8cdb0162109c0a98dbb0026374c6e1844d08c2115c6e48dcf1b8e43f408a4013884e0b7c6df808d05ca37141738dd505825c4401a8cdb1ba6113422b8dc91b8e12cc01e807b0eca1d340f281dd03ae004c6e88db71b72372c2d5811282a7023402f803b0506089c03d874d0ea643643e1928722020be41ca8675102902c66e980b1226e3722058c1530e7602d416f8dbf05ce3754326815305ca371406d80112e220bac01a8cdb043a074c6dd87b501620ed41d08db8843b00d466d82831b76074e117929282a7074c05a82df00220bac0a98fe70571054e01a8cdb1b8e10b401e81d3016a0b9c6ea84b305be36fc04682e51b8a0b0400881531b7208741418dbb1b86045437a85af0a790876b88803519b6530c3b241d3816a0b9c6ea84b305be36fc04682e51b8a0b040089711006a336c2fe860f04da08746e5848f1b8e00f41df842d03a6486210ecdd51b7e0234175803519b611c432683c30cd2074c57d842d1b8e4a4c15c41d38bfa12ccb88803519b6017c00481c1050636ec9498dc7085a104c862814d101207846da40b580d60044b88803519b6017c0e080b51b9a42e46e5808f043a37240e984ab07860a0c6e9800f1b76370c6ea92c5215e42fc19c833106760b242fe860f1b8a36d435f81e1101243142098433085a) (q (ReplayFast.packedGroup 6 0x22e65bf93d72d85144645c8ac3084e22ac5c381450a6e24bc83385112c9a14124bbc8ab0daa2e1a497cb5b170621bc5b388b9235e5692495c30720d9240e4559669170d240629b8f1291cb14dc28048b991562e1c43781f7116f14dc0a6811702461402456c56302ea55ba455c86f0afe2dc45b384e90d961cbc2b486e5111a20bc45585472496401c59e8175148522ae2b19007148522a695486e4914704acacf48a1a05a125a44dc5cb21d121be397886e900b10a44024899aaee2b0a443d271091e495a437c86f110e14dc5c3488790de221c26585bb03f6147c5a690072496290c59e840d267a2cbc1c7949e910f221c59786dd169a1c9c391838f05d20ec45b3892b125e1b9c44b87f9077207ecae685ba910f21bc44386710a3e3fec44987450d2e20fc5a6488790de147c394846f1706422c44587d1104e2d9c1c786cd063a1b840a2913d064a41b4357851b0c060d74755486f969a16e40fd886f28da1c9c5c386dd165e45dc1c4924307222cf2437c5b50b724e3c495892f10fa21bca588b8690df24bc495938f0b7216d443e87230d8e509c437487d897a003a437d4bf0b71210629595d6907f0bd4561481b875e4d52402c5c10c0d054e0a98fe28fdb04f41ef94af111a26c444547e789060fb424e47d3897a13923e1c4870cce199435c87150aad1efe2c4855b0aae07c435a872a8f7b19fc90947bb8dba47e23dac5d30bae0a923d5c2bf05720e249d247a98206087a250c14509411e9ea5c927a8f3f52e4958479d848e52e4844479986a20d4c172827a8f133b9c742815b1ab51e1e3d687f1050a0edc12a93ba8b3749ac426859b2a011e16123877084db0e3c13647738ce21a3c98b872a87c7010c1f1880301391dc636295928edf01ec35c8cc08ec3018402f816c8ea7148cad8474d806a18b239fc523078d1cee0e781c7071658fa39ac52b134d1cce18095e88d6313b42438d3b0a0519f608182168cd3173403d80b9055a4c9a32ec6151395193e36d85830d0e1c8a2dbc6c9219916463db841c8af70b948e04515818e471a288d0912669143636d87268a1345f4393450797d608345ed44ad895a4a7a26dc05500a2073225fc8370d4a178a25bc5f3239a173ca4144b592ee3492259c1190325128609981692b1a4bda23dc7b7084111e6333849305790d561238355063511de2ed807a88cb119423b8d3704fe3b9223bc28304fa34d2232cedd1a660a0476d444d8096020a221c29f07120af220dc8530f8e4cc42f244178d8a4022209cf891eb209fc6d9440d8722080492142878dca43fc143440987fa140a1e2c6a520050e861008133129d09b6146836a84cf1b2c63b81a384ce1b2c36686a30d8e1b0439787230e4a2ecc4e189c50b0616141c783af07522fd4613826d074231e417a83b70fe21f6c1b5836d051a088463e866b2c3a4cec544819f0346253c5af43a18d9609b41a28b5e873b080499e4367871a07221aad2fb0bcd0d2e37481690ef622521a3cfad1f160da476943458cde566219dc0b706a50a5603c8d8884cf1b2c13382b1052a31da19cd57d0d290cb6099906e85bf127c24d83cd09190a56add86710d121a1c14a832d0e5e1b2c4e189c518fa313c19c87210762037426d82df0a3e4e3a19cc6cb18fa19ac39786c71c9a161419c86e911261d1434a82f515fd0ce628f86cb1386271426d85bd244611f214ac6cb18fa0a54196c6cb184d0c7e3cf837e85f30e241bf42958d121b2c36686c7052a0be45d989c3138a0ec4ae642f99c9a16144e189c52b990a5634386890ce21b2c14a85851386271406e853305bf19ac34f86e9111a219c3288471136d0a5639786c71c9a16d42dd838f0a3e0a52158c6cb0d9231ea14ac1fb267909b63658afe84cf1b2c364867f18f5095e017801f0271088e04b806b05ce52aa10ec09709824ad2105c56b2591074e26e849e83a33a8c72181571b0507060f9958482f3593c0bc8e0502ca344a0bcc15f02b233ca0bbc6b50d7a0d420a9cd95086e36720a0c5d30b9a18fa093d36f06a1047e33785c10d264c742f1401380d6004a08acea52da1044e1ef949c82130bfcb2b40ed8cd6550a05ec6730d2502ee1238b38816b14f428040b1853e199a03dc4870ccd01ce061954b020a242c24d407181560ff424e40358d761acc1a74011894e079440a400f85d24ae2005c4a701ce150c0bd8789215a20743ad8475000e0272004c0f123c100162409212800701c46da803519b63774001800f020637041638dc5058636fc1648dd5058a3fd46de4003801e000cb7e80711b6a00d43c34003800a36f40018dc306660d62002c0051b76089403980090e9a42ac1308003001e037c01a8cdb00be05040058814801300146dd803519b600ec03980711b6a003c06492a302b636e41968075068600446e3400580e601c46da800f018600d466d800902b636e4196807b0e9a01d46e380050f52435484f880f016202340478dbf2cea372a058c03519b6003c0388db502b636e419680751b8e4a8c06f805f10124d2408a8dd126863724218918d06850016039800f00e236d401a8cdb02b636e4196807b0e9a01d46e38059000a370c9518261063a446c6e94005806a336c03a8dc7001e030c06080090446001401983430796372203dc003006a336c0388db500e6003c06f805f2156002c40a814103c6) (ReplayFast.packedGroup 6 0x135487a809ea15714d428247e59ff2140a0eec68f1f3505f60ee921f06d21f943c0817c9d5742ac2c54e8f9d463aac74747538d961d4a866c72f2ce142f635f90b989ea42e2755c68f1d5542e627980328a23144477950b58d9643b2855c72f0e49429e01f81a10139405e8f280db202d377631e8ddca14316f40f685b490fb1cbc72685b910fa16d284fc6c92555427605884c324a541ee0288252a0cf14ac6bb5065826635da148c22905960a42826c5db053a198a797c15f1e5d40f60af8eeaa0770e2414f82ba863f0c7c1c34f41812a3d0281cc08b225140de0f883792d8940ce06280d909c9409e2e082470bcd03b6845923901d940868878356a03b19147e54337ac2a0cda80dc7252a3e1c9a80cc3e71f2d405e08384e4a02754b42928c6aa0230a7c1104ff5aa5a31642978c869fab02bca414fd3848e53b49834fa98486437a2d1c5a320853e8e12387329f131b74679c57f1c9929e61c68a7919e62aaa7b3c3df28b53d661d796709dbb164431a4e538d7213b4277965309193726278813899e70e34522838914d20c045178247260e1f2c3e2885721a24eac8448e53155929e676e838d071229a453c8a450e1a0fec5178cf30486464c86f81d30f962a1c3d88dc92b5533ce1c68a2f07f63b74549889b21d22ab435c85cf24be4bf4b23836319e641945434f3ba4be1ae48744edd9e763b741c68a79148a0e245348301145e37249e2894f0fe23d3e09587c7294e565279dcedd071a29e4522838914d22aac51793070f8e1fc46e483ba9e2f05c41074e53871a29141c48a69060229e42df85c3155e09b433f86631ca62962772c29d0bb6090276ec38d1db729e41068aa49da70fecb114ec79ef60fcc3234eb18f8e0e7a71cc1331c713a9632391cc9d0f19bc9874e7d8e021c0c59b4e758d8619bc96e4e738722474c9cd4e618d8640ca71cd65f2d7538be1c8927e9c4f080c09990432b1a14bca704e05ac5e4792701c2f5233937a653f8de18ac6316a676c6c119d937761f991cc9bab3b1c6f4819b1bc1374e0998a6a9b7718e49c9439f908a1fc4106839f20f109b6386867f26aa09b4b33439f873e167a5b3c0e71b75083e10783b881330ae404c8b669ba313449ea4dcf87e602e26e6c1fb2255372e6fe816319d305746744dc985ea28ba6e3c275259e0b6415c4dc58cd604fa6e1c0270271370633787849b7f16e40f48db69b7b05d4ad690429b77128c8224db98ac606b43c7878b20b641849fa4db7a71e085c2dc4db583f6590a6d9c16f00f22c424e8c3b90fe21fcc3e3888f13a1369e38183912255366e607856514d136561c8915693f3389c4fc8e749b271aec3cc4d91860235c61238f829a7f081c4a94d0fac2e0d5a680cf17093d33ce023964d19b73cac24f4ccf8d7618d265fcb75147e081c5a44cbd841a08045304cb585a20b347ad4c7da7fa0ae2620c38d2822499a551c899188208045514bd594d6083453f49e382e2278a5e2c6b70d7a5cfa5c3c56520dd08e6090823890fb041443e4b8389065a6a5bfc38927312de60f691dc96e314d4af24b678aca48c2255c4ab1b4d1f4e08387d28c4f1294ba341a38b1a068a125c62704952d6e2e98f3a969b00dc9f1464f8e5e193a0cbc1ef032d202e214880a8ddf01543774b3d87164e8a597c6c1248d2c3e298952e961b0564b144ac38b125302521c30b29d127161e597369387198433384c71ae1154e36086c516e507062a981c0936f015483d48398272015c93845778aee20e43ca415382a63654219842f0856364a0a9c153136e10e421a8d9a936f3f4c21d8d9082a7054c7ea49b19f463eea23dc6b30d7611ea4bbc137026a3462497c4dd125b0fcc24b42e585ca09e244cc203041a29da408c2071cf904fe5b38811170e1b2c09f8b790a461b8c446878d112a212c4978a43125a04fc5bc8811170e148c36586e3111a1e3444a884b125e290c4bb870911322d324bbc811170e1b8c44a884b027e2de45a6886d027e24b45bc492f827e2de44088b870a462d342b282072ca216944bd856909a22dc49268b5b09da05c41f894f0925b132c2688b5b12530fc492748b9a49e0bac265869890231cb48038810907f0e444954811907e24a4521813f16f22d3445c82070aca2d6c26885a5108e20445b3813f16f22d6c26888b907f633c45c18ac3081601e421f4929932620fe09f821b14862dfc9eb883f12522d6c29c901892532dfc36193d7169a04fc5bc8a43117213449ea924b27b920fe3618b4d027e2de41038565107e1bd466788fe907f1b0c5a6813f16f2081c2b288b9199a21343f8883f0775241ea7e868a92070bd4a8148b996ce04fc2928b78915705c4926486f909a134442292e72ac21672404c14506951ebe36b942f27024e4c17390be8ef3159441b45118d1e3c3a269c5392109133679486f51e0d0a261378240827f22ac5c3813f16b625dc483863d1586240c521886f0afe55045b88563169a0bd410088b92a0104fe4818a4311562e1c4378569158601e45a682f504020eec3f987af10520a2c121813f27ae1fbc5c1857f16ce2dc429484e920fd04fe2888b4d12062b0c17a8a43040201e41dd87f30f5e0a2c14482250fea1d14414877910de15a4494892d22761a5426684d305a62d9c294816d02de050c09f813110121ce486a84eb20fe09a2288c51116cd))) (q (ReplayFast.packedGroup 6 0x1bfc5f8895d12c21c1c353869d0b3e398c423884f10521fe428b851920b241e40a1838f058e41a41d1867f0fd22fbc104840f0ecd0f3e380870317d21aa434e86e105e62fac2989303025614f483e42ed8e021c0c1768be885e71c0c3808be90afe0bb637f925917e10a3e381870107122fa213fc7470b4907fe14d80af03fe0f3c1ec849c83ff005c1c58b3d00660decb1d4147ac72073a086c5632add03560eb88a9254e0b5425480f1222d034e00b809100663fe4aef40d186f60652020c041044e02743ae828e8187040ca02406d84de5752035d61b029901a62e3941a80cf14ac404405d82564f92012c66b27cd008e38090ec80430bd4b4140178e6a1d4c87b801700421bcc03380231aa624dc9c68d748047008c3798281271a24ea011c0210de6034c03593af1e6e403c49b8f6280431bcc06988b5002e403c010893b05020a0c6a5402181a622d43798017201e01ac034806700423444686827d1a15008606988b50de6034400b8023201e030c10b81bf036606640ff80d500da01ac033805d004235646ae8d2719c2352c17982ed0116076c04d8755102a129445e85ab1abd008606988b50de6034400b8023201e030c10b81b3033200843a9873500da019c13f827d1ade34a42858025063a096c1b0863b139d009608881db00ce01b46b786f3021a051c88a86250eda1dd41b28d51218e1e04407817b258214fc6bd80252762192c1488d6684ff034c45a86f3002e403c06a806705ea3532011c6f301a601a40338fa104fe403c011827d276909fe0b2815f04fe37fa011c06900ce4eca00bc0230042005c129875311da1cd245ac0210ea61cd40348067004626344c38dcb116926369c686f300d601a4033846588ca4df40b3815d065209f46864987a43623b631e8362804307fc9c686f3021a0354036806900ce008447682f51a224ea46b748ed8de6019c01093d101a900863798735004223b44c381572bea24ec71e91192cd20d8a4c3c06b00d23a2474b48ed8de6035417a815f02ce1cd40348e6911da0d8a4afcd371cd2057c77d493b8de601ac49d815f1e8609fc7b1493b80d601a473d827f1d05241682b853719f523ce7718d4704fe3bba3a9c06b00ce1bcc06980c305f61cd406a806905ea0d8c476935b0ea64df2476c0d10186087cb34821691a30e2c67a48bd80da01ac0338d6309623572379c10d11da07fc49d86f30a762412379c6f3271624ec48246f392761bcc48248b580d2019c6fe8d0902b233aa379d6190e6a035406880c30de6401c10b88bd2ba2080446888b511e614946a249598a560804404493bad621cd249bc06b00ce0a0c13e8d60921f1b24487491390a61f1cb3d9088921f19ac33988a891d30e3405782be90b71cbcab947358e6a01b403381ff0a6a216c26e846890b70fc439a40eb81d203ac883473592261cd442d89bd274204ac086806900ce045428f89a70d9627ac981895f05fe33bc49d473590b626f408680d503f6243c49d89130e6a3fec44b87f927220eec12182eb11d1243e034806b069a0e3c08690f1134d23a603580672c41216e89287538a6e07fa06ad46b01aa034c061806b00ce005c01187531346414431e88e905f6094c79e4753921e1d4c4cd80d501a6030c035806711d20beca578f3d111a090c3e390df12b2216c677893690b752b448747538ea6035406980c300d6019c47482fb1f211d4e06980c3002e008c31c88e905f6094c06a806b00ce3cf21a5c5c12ac5035606a88e8817b19ac05e43258ac64b7206ac363130e51ac06a88b50a7656044cb90911336034c06182fb0d9e0c942bf898d0e0213a448785c10d864224428873d29760c041a54325a8d622d429d958100d6019c00b802304a64f0c7a28d5505023ce206ad46b01aa268c47483251326265a192c325133617042ef856901aa268ca588671121e4f0c844885110b2216c3e7958921be0d2e49b8cef12b10c96a3580d5134642440ff40d58ad251ac06a899b064a18e44cb88e90cde28144cf834b0ce211bc39788d1130e4f0c3a94a0580da01ac4fac5d30cfe511a1a5c0d5133651ac1928639132e23a42e189870cde01ac03480670d96400c454828304fa27d42898d0c864b03544cd86db00da01ac034806716b618bc9c086310ce2265c50285bf130e1b2c690900311520a0c47440d58ad251ac36486e511161f4406a834b11a2261c29585350ce21cbc39186dd126e1ca41c7898700da01a40a283250c063ada75fd3a70d7249721a5c58d03fd03564c3852b0bfa448c36486e5112621842b4946b01aa2344397834b0a26181c2e0899722ee14d48c48a1286971cbca3580690a6a3afc2dc85b503f6115c72d834a81ab034c06a868b0ad215ac92c898ca2471b842b491230e5e1c8c36e8360a24715a44688531130e15ac4c684ed24ae49742388f85133d44861418d60a2370a8c1c250ff8d8650e2719c565246d27f67198da913fa3f92315c6bb0d6e1af431893510c5543f61708bc49c6738ccb608da0a1eb4b3c85250f38cfe17da877d0b7227a51b2220c3fb08814376ac590db90ee1a5286cd60509f626da6f7c5d1045e17d2193c391064e4b64a5748a5a65e49b49fc41f983f211ba079c093281503960728df301e637ba072c0e501ce3e3a224c3cb089222927f1c4e911590c7e18f87d683bb07747f150d38946) (q (ReplayFast.packedGroup 6 0x39ec92794291aee132c2388be717d2545c5f54d4d826e04d436e84ff07d626dc66a823f0ef9317e83e85010a0a13c41ef8d4d0cde035462f8c2518b231ac631820d2909317e62f867f1b9939a67248c6f18ca14c47248e689d1349f4a5988e89d07392429e4e7b96aa15845a94c5f81aa4f9c09e8c670ac2317a734cbed18de307c6328b570dd20834180889728761fe412183bb05d623a26ffc98125de04fa6e6c0d50dd24f9c4468853265e31a42b08c608efb0e343be4dcb9c920d742cf8d7b8a7a19247e54d4d8e561c8cb16870d1a9a54926b3d00b0b3e14f47e54d63a2ba0ada6b0d2831dd1357e631856118d535765f68bf325de2fc2189c3130b2135665ae94bd16b1355635c86bd1db93546af3851317ce0e445d24d4d83e254d26a5c0d520dd005e00b90d88fcb005c3f24d45802e3d02079c01701e534de00b90b890fb005c43e49b7802e26da694c01720350cde00b83369387005c4e14977802e25da10ec0170439349e00b93389a33005c68c490b802e242a006c0170019003e00b800e9a43005cb484d1f802e587a688c0172d1d343600b92629a17005cb4c4d09802e519a4a3c017128d33ee00b954c99eb005cb364cef802e547a59ec0171679338600b953699af005cb154cd5802e5842669c0172b99334600b9614999b005c99d4cc3802e565a638c01728ad2ebe00b952a974f005ca994b33802e347a46bc01711ad2cbe00b94869423005c9954a05802e4ada4e7c017253126f600b92ac9373005c95d49ad802e488a109c017042526ae00b921681bb005c06e4033802e00ca4d3c0171ff1268e433885c8e6b4cbc9f883df04861cd24cfc2072789266e17a899784020eea4c6cdcd0b75261e3a3925292c315fc92e495d802e1cbcaed493ba05a18d2471c2010266238a49bc2f5156d1e0606a8a370f022c8a476d2050ab522ce00b80af24fa493ca1488b30399236e2bf8487028649742ad807b0d6a4a0472648bd876e0a341759322916b2d54acc8af48acf03549f3417b85ea2bd2088c3071b2a0e4496d8ec5077204440cf817b0efe159a454c6712d01226612385c105fe52eca16480f854a4e94170872490130e340579429039a11c4a864781872252a23bec0af05791d963a2866f2c1a1a523a4c2f515ed1cd6927942911d2041ca48471f85ea2bf21b5c3010dca223444b87db0ff20db41b583b702ea0a34175932315011c1e7f08fd90a863b52353c29f29a602c234dc401267e140a28cc04f0a050e661c588db2bc50e5e24387210cc90bb600b968b0b9a1c3c176866886eb121c03d92010ab50bb603d83ff05460dd485e41438afe1ae435985570cb20502098c6d509da52c4a36924d24ae196481b86be81d70e2c91f40d58286035407594cf09da1c7c281840105da014c22140eb802e0354276871f0a064bb40a186ff0f020bb4b1a952b01d631d436a84410bd61afa075c2ed0dfe308c4dc80d50e3e41f428f81430e0e1aa4353869d0e0a2cbc371877d0e92222c39a88270dba1b6c5088baf18ae31c4542814520da0e6410081690a320cac28d816d072e04c4258825b01d61d92176c6ff01aa1c7c83e851f028604fc404869b0e5a1b541768133150a0e2c0c495ff24a11a6e37f80d50e3e41f428f869a90131bfc06a871f20fa147c29b869b98ae31d434d83c68f03050c06a875d853e1f0c9254735a5da13b439a84408d371bfc63680d509da1c7c28183df0e0e1c1434d888d111e214c25f4735802e2234429888f0a060f7c0a187070dfe1c1434d84bf18da58d420085eb2a561afa38fc0d50eba1db436a872d0256050c38f851f0e6a0154027844305d91cd606a875d0eda1cd438f851f02861cb436a812b0eea04e40c789f705db1c1c37f86a9184631a4176813e8eeb0c4409c47358eba1cb49a781428e3f005c06a84ed028613fc02b87350716062492891f7290e0f34187871e8e6b035427681430eba1db439a84870aba063c41c473584361bfc62b8c690e6a1494666476d8daa14dc379475d8256035427681430e0e1c143ae902d0eda15fc39795d313ae2b0ca50936f1b6e147c1ae8cd519ae330c2898c59281a2d423b6c0170eba035497684ed028614f427f8057079a54ac3b6838b0312494438f94868edb035429e875d0b3e1bfc10d8ccd090e1cd23aec0d509da050c92b95e30aba15fc0c7853d10711d1e00b916e8e6b2264634471f802e54cc1c2871f047d1bce00b857f25e221f40a0428f8cfe3a020a0c57f2519035606a872d2496050a06ac28f0e021bfc630814318c603540a0925281ab1a7437288970ff21c0460d89ad13561c0c38286f318be2bcc17a83b70776334c06a831d04b63fbc66846f3851e1c0437f8c611d02050a147c70118361bfc63081430ce219fc62f875d18c60a3c1d48734851f1bcc38086ff18c2050c3a381f3053e050c14783828e8f1d1cad446f38e0219c4a3686f318c51d7633886f28ea70eac34287248e8f1cbc147870e8e6b2e9c57987050d4a0bd486d95888de71a743808c1b0e0a22a4312c2f515e5167e8098ff482871c0c0a18bda879f19fc23741438e06050c59942f38afe59ba0a1c2f302850bb675883168287050c3818beb079e2fcc36a872d0e0e0e7c2928be682871c043818be90d521f1c18b812b20fa147c3818beb0a0e2f9c0a1856905d9050e38183cf17e6) (ReplayFast.packedGroup 6 0x19bc3658e3282230e54012851f01aa232436188ff022604446358c590cde081c2b28d5d12a64f54a5496ab11061b742b4856b0d1e0e3c1758c630e4e13b492e870d126231d2088c0250a3e0e5446483930226044419d851f0dd22234012811311fe1b0c06a866f28ba24fc2b289dd18b631442768b830d962d546bb812b0352069c20485031bca3c348838cd1092a18fc30882eb0a223c1a088c8ff01aa19bc8bf86e321da223444b85650ac63d043ed87f90221044e47f86c301aa2a1c4658a7f14f6517433786e90d9615844468a7d10a613b45c181130dba28dc6bb812b0812140c66883df0d7e16fc7de411394fe1b0c5258113025632ec3c0439587260cec28f87490cfa1b7401285070d8603541ca88c718490e5633e86dd004a141c67986c3004a19bc1ca8ee08cfb009428386c30e5e19f45ed8c25172e579ca93866f060e223496d88671aa20e3c2bf88db0e52495c4548c228cfb009428386c319e619bc33e83958ac6080462f839499e70094679820118bf402c7864749804a147c62f850798de1d2460f43938a3e00941c985370dea2bdc7ec80d50a0e30745a08f5f15c9141e7ec85071dbb1b0c3378edd0aca2d5445a8af49dbb035444f884d1dba212c43c838f20d251b433885690d2a59440bd45078d8619bc2834fd994ba29ac5ea8a3714463e869e3930695ef2fb460f8a8116ae2bdc45ac2f507410e4e012851f01aa0e4c4648c5f116a31ac5ae8afd1ebf15946e048b58cde03549f385651169317e5438a37068a288a38fc66f0e3e5aaa47fc6c301aa2fcc495945c919303546378c1f1502319437482070aca225444b941f27cd0e4e47f86dd004a0cec28f80d50726307c5358c250d86231e337945d0dd2158c4498c1b0e8a3ae40a084cb2bb10e4e36e802518be33cc33786c30dba3b841c98563072b0e541c78e4d0afe318c8328b52872b080499e88e316b90e4e397858d0dba2a1c46488c714f61ba436588931116225c3a288270ff208247af838f072a0e4c72687250ad215fc3388a7d0d2613a428b84a520193d7e37488970ff20edc17a8a229dc303549f3884d18b22a1c3f8820107720e3c72685690afe3f8c6314cf38d86035452e8bf328ba0e743ea838f19e5317e63787499502314c36582010e92441a47fc33b0a3e00941b085370dea317c87788ff14d63074af382030add23fe361866f0a0e23fc7a083911dc215946288201028a3c448a3856e9dc329fc5998a7a91ff3b8406a8a4b1752080447f450781aa2fac495850711fd044e374888d0fb60e446ca933d02e2067c53f856114fa13b4660850302262a127a2c56518393d065258565175124ae52e856517d521fe33f887e8fab29742b18be88cfb035441b93e70faa2fcc62c8bb10cfa24aa770c3911dbb035442687f10772402417a8e3e9abb03546128c6b150e19f4a544d5181aa29ac49f8c1a8677009419d821a90ff0f6c20e96a08cfb2fcc612839117610cee0128e650b521cbc33e833b1c9a143436e900b0846354219dc72f0a2a16a47708e650b5e07ac38e8217076626b4060849b093e0f3427b83fd19a21afc32c887f0d16483c19d467d804a086c39785150b523b842d78e651dba07ec28f835d0dba39341c781eb065e26b433e849b093e0f3427b86bf0cb221fcb9f81710572090c7a0887117da19bc6ae4f4196824cf45ae4ee98c2a182cb034ee18e5207ac66f4edd8a6e086a73dc70d0e4935467e68fad1f8235448b68ea89ccb032406c82169a6741f428084f1028d0ca61948d331dc2057c7324d33865234ca6e6c5c10f39357eb1687d70b0a39320a3c147039935661c583090752573cae295a8804b372c012495d99a6257239ac48723ed02d65ae852b16a1009605a8199004a307c6128e69183a14c4374888d10a602bc39a8c2306c63ba2012c0b50716356473d80251b9a0ea4a8288d1053e167c3628d5f0cde0354441945d10ae1cd463a4dcd816a356473d8025071606641ae934f015e3ba42cf8dcd1986494438c95c49b9b3b746afcd5f0cde26043748dcd0486224c1ef8f3991d21d1445c4ee98c96110c81d828f053e457c966863f1f1636247bb8df7006e03848964edd8cde1b1406a870b28ba1fe43e78bb11dab52b497b82431d8b04ac7444c6d87be259ea2d8966804b0e2c06a8c6f18ca14c47628bab06120ea4a8295c5053e3174636856100493b1617f8ffb27221b349818eb1912e3a0e121812b0ff23a2273dce690169356605a8b570cde39a45ae8b550a621ba44468853015e1cd409f8443051e090c6ac4e69871645da483d4b112a2241c92b4e2f8a6e4ee205ac0b51b971cb48034d67875e43326a6c6d510fa52c262fcbed183e31945d58c5316670e441069375125502d672480b5071a4baa2b3c4870f7902d6734922d18be15a472480d5016a13b42cf8567184a31ac631866f1b95159e337859f1b5613b41c695ff025613ec75840b59c92167c2b38e491cd202d429e8d4c8acf392405a812b0ace2fcc6128b5d18d62ec41808e2e8acf39242cf8e4906ba359c73480b5026e04d4095866f0dd2159c44688530f8e14f427f901d07be3d7c599932f00660bf411f83171cf611dc09f4dcb841a15849854c5f9c92167c6e586dd1cd23a0c9168e4918be3536337812b01aa353427684fb1d622fcc5ae8c6b18c60c04acd4eb18ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57049974a7782662a4453b883f14cd3e8e0998a529aab1ad46aa4f5f803e02b402b94829a331af468c89d69e8b4e943174f4189f61afa770c4e509313b762b08565152d26f62b192f28b930eb41d589bc89d71b0441b90ed10aa1a7c36586cd0bc62eda131c5351c4a2102096c12d04c5106629895ca84c71f440a2906d0656089416882630f421cdc2e484eb0e790f9e2ea841907ce13cca1a4e998e1a0ada693c57f0c9e1cbca2686891a4d38960a790e309e214026f2c6db0de532ce6598a3f0aca2dd2659ce4507e2379493a9085025632cc712936a9bcb391428f8de5196604cc54f4e45979215945294e338a562eda712c5650ac632426f2c5610aca2a5c51f8a5324ca04ac6594de18d961b345db4dd387e2420c93a908509de13c48b294829b7b0fc424f4d8587f2015428243e9827200cc1f487e49abb07dc0fa8726965b1b345964a118d9228426a8c52b17ed284636586cd177107261c68185167a073482081c9014616c49ab8a109a3315fc81b8e4c99e758f457b85f294ff17bc53f4c6fa0561c8a634ce9923621c8a5abd2cf16ad31961f99177056a074a62fc05100aa073a62ec5cb27020f2ca884c1f83ee0d5a5f6c6dd02261c94173835695ef0fbc57b4bb18cd62bea5d5cd370aad2e1e2f98441006b1acc35d86b90f32045c0a680d703ea00d25abc27505b20ada57bc5cb080224da2ddce650b752b0e06c84c9042e16ea01ac5d104ea00d2540c201154129fe27b86be94bb361472281611e11292e226964d0bf527761fd9272937f0b6472f49bb8dba0ec42c28726936b0fa466a417782ee09ea4d9c4ed1a7509c636f834f06a209c40a49144927713b435f4937934e347a170c2e10f690e9e1d780dc874b0e941d380dc87eb0fd4056948292630ff466b49079d46056c6c141278612049c9b84903a892140247fc4b90b21236e2b18dbc8e9b1b7c16d82dd0e991da6397876891a30c241c595090752232e9b7835691930ea446848c784de5902343c6890d0e0372454d479026a00ca442c70327b227ac2b0812b1c4a30d2008c2c700210d4e08b835290fb334435f48518aca2d52330c48b0cc120b61c68809815e072a0cfc19f24851fb60578d328fd704ac40447d59276484a3c3c36b15e11d26a2183568e3f1b0c972467d8ad6254a312c88b0dc5166e2b290ec8a0f170436486c10fd91286416854a872b14f47844393841a504a1b5c2030a4a1282104c3df02565452089d3b70e4904464288865279500960888025022608241b58c1f01aa2d046e08ae486d729ac2b28563183a0e4c60d4209822604c4012811102260dac1ca867d041215942b18c6b16aa316c099927107be1d747388c688413167c104439584362f54283839487271cbc561857f1b6d0dae418811282f71b741b541138226307c3378bdb004a29ac08880d51682374c180817b20861f148308393170e30721c9cbdb130a0e4c6a68c19183615a419dc4e9136505ee5a08dd30cde1b0c53580d5184a05ec7a28cec82f70e4c60c8d51111a1b9a089c7490222044c9c586d50e5a009406a859b26662bdc3618fd90cde0cec31284ed20fa49c441c83df0236581430885bf20d23ef41c79571295205ea312c71f0c49166e08893b902250cee06a8bed15b22fac49586c30cde0bd42cd833a8f03158453e47498222009408983930f022bdc361866f0e9218942b18b53116a2bca312c66f0d8639d43f882010f0e18941dd478781aa080425a83bb026624da3c0c6d514ba2a044658a370cde35342c288b72772288c17a8247260e3e8c3e383df2bd61e1a3a4c0d50faa2b6410089028e3f15946f0436b871e3932089c02502220dac3a486c302262fcc635871f150d044e3a48111004a0dac0898781125615942b18c5118b61b2c83e812b25a62d523c0c66f0d860354a2e90ed106e213434f86a10d8e1b2c42a88451f7a2f9c62883df2d56081ca549271071e313c3b988ad0b1e4b9a089ca7f14f6148c0894749822200941b5867d98de319429888c886d70e4c012836b0cfa1d242b18c6316a65a5457947498cde1b0c397858d01aa20dc44e888f21a21d245f989c118b2318c0ba84e9115a36542b48bb10dba1da643e87228e9319bc36180d5113a4344a5790ed0d421a8c365826717ce31540ba88ad06da15a41c7850c8cfb1b0c1c980d514ba2a1c4658a7b14fa1b2c27486e5111a1f1c51b83012086221409585c30b8214042828a8515060ff433f904d134d0dae1c9802517da2a046378c5d0ac605d45ab830118a613a436589b50e5e1b949f2836b111a04ac1c78391105e14045d585470d6a4d542b4887c8a0f2a1c2988a7e872b192479643938e5e13b483e89d70afe51ca088c3930e5a492c08842098cde1b0c1b280d528ba20dc44f884d137e26ec635905b10961fc410093d5211e52a410483bb099e0794163876916ba1fac97c83a287270444418853c83531b6c68c86be82631cb492541118a3e009406a8393022214dc82881a9183e29ac60c8c1d0d8619bc10189530ad215aca58946d183613b4098924d120e40dc30841a9822200940d483950a6e147c06a833b1dba2faa19dc2070aca0cea1cac5371fb10cee33786c320ee55ac89541a9804a2a04088853718ca15945f686d50e5a147c5ab839f02664c12088c0250a3e03541ca8111183e29ac6128c19183a) (ReplayFast.packedGroup 6 0x5b62e18605265e090c1ef88b882d70e348bb806702d62e7c374888d0d822e7459087c70cd61bfc42685611736522c1fd85a3171105ae5648b21025b170c33682470c09019e033812d02d605b437083610bc219ac36686e3112e1fe444587d111261d14430888d0f8e0e5417a958b132e1a54338829507261cbc9258c6c872733141c942958c8e2a0c5258294872b1f1c1ca92f9081a2aca1cad0db143505b637083610d9a1b8c44b87f91126218444687c702da0e549e290d91fb10e5610d86e1072905b62ef931507ee05b417a958b132e2a849e2416d884e086c71f8f091e1a3c04233844f08c234e47818f07007a0efc3ff834282d704b403386cd0dc622543bd888b0fa2224c430888d0f8e1b841b090cd2b1622142e593152822020c3dc92f9168201e483c814502d605b4689819b250634aa3dcca3514d60bfc03c8a6d028a41b468992830f72053c0a88d2b1ad20484b67836914b5221653a92f91695178629a8dd2887f3f2c2d88f0c87271b34a56874304fa5542143c8e901861df2096ce49025a1b841b080670d9a1b8c44b87f9111a1f1c14382f5077608341db83910726522c59c4393a95a4bdc121812b04c50a1e033812d050e522c1c942878d9a1b8c033888d0f8e52b497b824302561b841b0838d064635841fb964d0a7a05e2131c38d064635841fb964d273e07ec13183ba825b3924096426385d63cf477682b684bb0fec927412d8cd6019c36686e311261d144308813111a1f1c096958b21b22d1c5a5931511362d04121945909a201e41438671087e0954201944a825b1b34371888d0f8e436455a406780ce097409688fb0cd61b3437188970ff2224c3a28861111a1f1c13182f52b16265c34a89670ce21b6c3a1872f2621098e51492f9157d019e096825d0d9a1b8c4468853265e1bfc33687c7110a17841ef93f1112e1fe4449874510c21b841b0806705ea562c4cb8695148228e4338944d04c6051485b8ba080cf1b34371888f0d82286c55c88370ac6019a442c6cd0dc622343e388849743192475448858dc20d8483c8885219909760968cb317421b3437188970ff222343e386e106c22dc4324825d1d52051476a8b62956720c45594cb3825a2e8447dcaed0dc20d84615888584c6051401286491d5201e47508d88907f0af4a3182be825b1b841b0812d04361b3437f883f110a3f8c786864919664bfa442c6e106c2221436686e3111a214c33693f1265e56641ef8ffa910b086c71f8f0d1e121924320846708c2116c22785fd1a723c1c7808f0300ea44fc0a5483f8d9a1b8c44687c710a61bfc41f90cd0cd6170cb4b908b21f904b63708361025a35ea0fec599278904b609688850cd655dc2658928825b22142138ba10d9a1b8c36088fb16062afc0fe812c910b1b841b090f1110a009432480791b12021499a80fd1fb5221687886cd0dc6223442990fd0f8e222c4138ba1169230ac33592f7110a559c0958be324c230d287ecc3d28622d1a878c6cd0dc62234433836715d9436e3e390d9a5ee04aca5682432b290e5671f8394a19b2ad497c8a20a17b04dc09a8d0c87272acc1c98abca1731ad472650a7a49e427e66b960e80cf1b3437188970ff208041dd86cd0dc622543bd814500ce05b4095828324ca2aea7fdc6cd0dc6225c3fc86e106c2086c7ec8f0d28263c2429e84671ff634e2845c56527cd3fee7ec8ffb14722ae414189969ff705140338e6b0256053c941913d216e499409093711e162cdc2b58b3897431b34371888d10ce0d9a45cc8b911d103b65d0908b0cd619cc0768893051a1d1499082b69d5b134405e4a5d885a362241fcb4925f229ca1b3c66d06cd1ee60a78151250644f4090802d01ae18a233cc51513590d9eade85c3293a0bde121825f87be171212ec1512506438c0f4836683fb05147fd888b0fa220fc44a877b11261d1443086cd0b8e097c33c90770ce6243c05e860905ee018c12e8ead220207f43dc806702da1d4401c96e690832974750884094bb21040a890e303d22972847c4dd25fa1c3424b96e122c11de6518877916513f661008fd8a0f32d0c97c8a6c8cf72d8c97c8a8c8cf3171c33c840f0c0d097e2e3867b04bd04b644687c7111652b409692f69fc33f845244c6d947228d441f8a3292cf29046368aa68bc34e441ef85e112cd3f8e7f1820128fe30f2693c42107aa13fa402c673100a02f23a6d2f11a4d0b6616c874c938f1b144e3454f81ce429a193c6c9064d0f1634e83c4898313042a750778cd6427a707c0f11c1d402e078900a91af591446b4d198d6e3462036c5d700d903460f880d0a0cb19bc9f646a787121a9a82cc6ff027d2de60828b7893771cbc4dd437786ee43f211cc341047140c627795c2915b1c0c45644bf8dfe496a25ac6c3097d029638184b480e702940394d0b8182342a46fc56511bd406e0fa971e922f19ac48b480b81ce202a3d7c6370f5d0f1638283c482131b3408440ef81de5c02004c1d900111f0607787c08017077c0054d11ad6e3442809c6c52975402e0ec94f6a0131c0c8184d21a1f6348267dd53119f501a636780689ff319bc3358bd0998b0e3c42d412d808a1f4417f8cc50dfe04b22e2c77d2bba50a21f0c3e10b8a178a7fad45111d13f8e539820d153d3f861068a509fb3083451e4c6d8dd222343e388530dfe170c636932e9523)) (q (ReplayFast.packedGroup 6 0x7c40f98726830716240c1434380760d0a775cf251e3a3bac77d96d91a8519865da80950e8e19840194f858d961b246444f458d3e3a8205ec0bd212e3e12304c5c10c1123b67c489bb0afe29341d7922711d93cde3bf817e881b103424b4edb9b2a3b6c7fb49618afe050c4b0837521713c461ef86b084ff083413f4edb851a05c43b74e559e6e3b6a681ce551a05391e02b804f03a538a6a008f4493f327e47144d8f9b1e3c440b08e469f9f2a342058aa689c7138c2de4fa9a142085c2de4f9fa50642dc9264f95a92212727c3d30d1a6e15627b1c5c10c0e49e42f24f439526051452c4f37840608046214ee18e621bea6c6cfd11b1a10c47e74ea78dae14f2750c6c3292d122e017848a9d1f1c043818c068917122c8a44e33a7f253ac3284e25890a199a708cd891e1a056c7544dd3890a46b26d1c091012e03040678ee09b2f18fc5774d7b8a86368a6b7cf2908623c824fcc9f902c2056c7084d6d886e10c47ca4ad59aea3e7c2188f9a806b172c01a4ac7958e2b52662cb211f9532ce776865d04412f3e5e78d5a98ef26c40124b219642167a636c4ff2d66269a5c4c53317112c86a968b2097a33dcc0af8e84974336b45d08f86979f3db42188f70977740b4309899c976b198c33280970e8d2ece5d993bd1aa60a047a14bb39ec6448479b4ba39f563a9c1908f7487bb4acc1ee4ba185023e925cec6170b212e4e6b684291add2e262948b0696474f846c44ab19f92362421b8fb6936326c455893bf1b052c862978529190d2bbe6c48fc908623f02569d1af256652c2563c145160d2ace0a28bcc95634f3c2148d7c95470b743454a91828a3a3a46fc4d111bd29de6a394331a85295e2668f2480a35654b5983fb2c6a520c02896870fc929468509196949b1b740a04a4987e2423a50eca270ac62c224f1c8e90efa0b5cb9f44afa4524f2c1e084af26c9242e36486cb18590f364749323249e583c118809500b20f344858b3d2be651824dece7f092d23ee5288563177d0c8e47d83228ee70e3c3b949978dca12d6446888f10a612d24b3c09501224b8a4a1c12b1b2d24f6aca83fb2d0e23ee12887e4910b090c97a42f78b864abc17b93f0859f48ec9fc9229059e556a428c6b7274a0ddc39247ff872243823dccc910ac62a7a314c0c70c511de637086468d8f59444f194028cf74754393454589d2404a275d4dd106d11ce1c88d950336490a21fc851146d103673f8468872b15fca264173871205ca1b3cddf29ad0a56335884c82e70c3c14d80b5870a5b3c259406780ce02d40b9852b1775098e39783f1211e1c3a0b9c0670a6614ac05a86cd0a3e1b8462b8e250dca22343e3851f06ba04fc97b812b02b214140bc845f1d5102d61318067016a05cc29885330a561bfc28f8a4d174a2ed450983f7025649c45d985630cd633b4592417384c6019c29580b5173214c4299852b0a3e29345d28bb5040205cc2b19085176505ce719866d127a250c37f851f0d8213ac876884d113e44ac1ef86a10d8e1fc43c8883324e242ac3b483bb176604ac2b482c7021a151423981b102e64842131c067016a14ac2998531176a2dc45d2412d9516158c63b40b5825a019c299852b04c61b3428f86e10dca223444987c710c20a541b380b525f229ea1b3ca13262a04ac97b8ab92b162d9214ac6cd0dca22343e386ff0cf619b495783df0a0a49c409592f7147226f45af412d825a019a131c067071a45dc096d5390d9a1b9444687c710a6147c97b812b0a0a54b454883f70831019e033812d15a62e8c37488970ff222543bd888d0f8e0d9c033813f00ce04b45d1829517262b4c37488970ff222343e386e106c2410c86f93070256090c5e881c504c50a56033812d15a62e8c37488970ff222543bd888d0f8e0a541b3ca570402265c076813e852b019c09f948b00ce04b45698bd11ff25662096c29500ce04b436686e311161f4444687c7027e29dc97b412d825a0a5403383890d9a1b8c44b87f9111a1f1c09f92f9145a4f148bb8aa2852b019c09f86cd0dc622343e3812d112e1fe476a416b87da3e5a096c0670d9a1b8c44687c7025a436409f412d95de1b34371888d0f8e311c09f8247295903b609987790635019e076816b00ce04b433586e9112e1fe444288950ef61bfc370836127ce0a541b387b90dd2225c3fc88930e8a0bd44878695076e103452a43678dd222343e386e1143a0e5410081330ac6492ca158acd087e0fec12184ed25fa4fa214ac6e9112e1fe43ff93c5052904b637488970ff222147fc812d06cd2216518899b156104b6374888d0f8e20c409647b98402265c09987b88fff08047f047b9a8561de6141816e825b0e5409685e194a604cca464395943a596c56343678dd2223c37f86c10ef24f9c722812d052b2b3c8458a1c81db05ac0338b2115922924099812d173e50ac6bb824317120e2444d80ec82d70a540b5838d00ce45dc335836715622ca4abb84cb09a224a459143678dd2224c3a2888d0f8e0d9c1fd924f099655da1b3d48b07f62b1c7d488b8852b05ac0338ff9052a0e547fc86e9111a219c2f08b2b2a7e0d9a2f0c6e911261d140968bb705ea1b2c48786950e862f3c206c67119890e56374888d10a60e5459585c30c0a4cbc12183df1fe90e5637488970ff204b45e48393841a4f1214ac6e911261d14446885315a2) (q (ReplayFast.packedGroup 6 0x12d61f881d288af0a743be4385830a0e1222ac4850065109603380230dc2177c0e5824314ca109428f84b524e91096057835d084a121c99384552c1d109621381cb078a02bc1c6835d03320fc4a14924f09021094147867f22ea44b482693ff165d109632084251f9637dc7db8fc11e560efc6c483e381c20f8a0e5c0af071a0a1c3be88e924fa072c14c829d23ca046417d849b268a127a038c487200e01c492b91170f861c540c3829d0cc1115622a84571f9529963248cc494ab137c84646358c6a113c3164a4789da28ce2c39654932f04dcad348a38a7a40723dfc21d211d1d0e1e289b68b37116c230924e896b04ac9969538878b00c4a124307a086228c492419fa33a2cf2011c0670046067c1838a3125e90c1e183819f004604cca8d4307833e008c36680670c961b9497a888d11161f6c3e8866f078a458c8768307096a5a4c1c8894b1fee141cb6b8742896b067c03380230d9a1b94446866f078a458c87683070f8e222c6b684b514ca51ec2e08f66896b546c1c8912f02aa490a183ca5b29ae35b418343c58d9a1b9444687db090e1ef41e28edb14ca3c44a3d43c594b60c1e2838a74833f008c36686e500ce067c2cd84b50cde0c1c51883c4896b224c3a2888d10a6258424387bd0cde1efc1ef9065096a15945bb47bf890e4154993964b099603ec34986711d7e1efc33285872269166e0cf80670cde1d7451d8701232a0c1e41894dc833f008c03383070d9a1b9444687db0cde166c73e90ed0ac62cdc5a28391033e36522cdc6cd0dca22343ed89610b36159459c8edb168d166e3378f11132d0c1e01186cd00ce28d451986e50cde1c0c44692f30fb63b6ca6e8d6d060d008e01180670b3619bc4c08a318486250e1c4829f088602b40538e2501222ebc67d8e8d0b9244c424086648b37008c337859b128628c42b188fb171a35b42838bc29463250c8b58a550045250e011859b0cde019c4b084870f7a250c2b28b8f0a0e2f2a4a1c0230cde250a2cdc66f148e1c0c5188a5511f635b42cd4a558cde0822518c067090e1ef42cdc50714a9008e03386c30cde166c58f828f0eba2cb48cb8023164d166e51887030b36465c59390ed113a05d43518b2d21a20dc414696628b372584a9f859aa103110c84080ad175d46ee2e09012a33b0a8c67d51979462158c593459b9462166c59451638e02458a88ac38f1e890c1e73e86c3146628c451d8a4114720c1c88a5195a5e628c247dc8fb0aca465250eca1d0aca53628cac561149d463e276967ea2b30c241d48e8a8ee74b9c4228772874f1cbc4dd86dd22621c8c9aa8583074d1fce36087f10fe645644264943932e250c67650819d16420465b50678266419a8c6c5d31a3d462e68c893a8413265c676820927cd462644a852d2879265e36089970d3e1a749724f679ece404a8c3c52b021133b6676869d0d524f92636c72f2cb9122e276848a90a30fec636423d847a2142459c38d11653ba6af8948a82930c340a442898bae0a22260c6b9098138962ec8e24970f0fec5c34271861a09c2561c6df1dd10436380810c91a3032456143f5803e0fd23f6c38d0fd912862b184a081a7013c06941ff8dba234204ac09503fd22663628898a30b1c0c87f51838986495a8c0c0b7119545fe12392f496ff0a7c5bf91fc9e8b19fc42d4c858a6232121e2c3c51e8a43b266bc3092a324a225d5ccd717552d5e81f8d4491970c24465838084d709ac5ab50d381ce434a8bec6cb0d92274a87ac6dd07120ea487a950497fb1c0c37f8bfc938f13a44e3517b84de0d5a85ec6b9217a140a6c9c6b91b2545e6280890328ed45d600d8137028d0a261858288a2df5804887834ca2d71c043818b8c83932ebc66a803309fa07228b2cb5f02ea28e28aed15d0a5a551a8b1c70314bd11e61c4829f08f1367e24393a700f60a740198d370aba49740928d9ea2bb2d842938b54a2b31a74860426ba59e09ac6b147498e924dc28abc2f5121d452e9679564a28f028ca2751458c2218748a241498dba05228a2c9fd08d600922aad1e50aaa583a66dd1a119b5138e02484e2819b025404880c1019a5a7a8a1d64b0e8d450636e80d70762044a89fc67f044144e6b459130a26f0ec41d34cdba2d2336a864c5a719a60ebc7264149876205241ab4291a1920a423eac5d30fa92d6e2e9867f16b640d4a23411182224fc289ac2a101b944ce81791f4a2631a1434180dc9ecb1b6c33f83cf0e4a3d948c2423f847e203a897c6cd060e4b7a896c67f22533bb4b33512388e246b26b6cd6d00cd35462988d50977718e45dd51218256014288bc4871982156c35c8715274d3b1e76380b8a22b13a4ace4cc586c23312880d101177a1b3c5eb51018da21b4c64640519bbe01427fcc277196637ba76ecca51556081c62444e3a23e138c80f467d840e19f2642c52b19091ee676e87b89ae70bd48834d6d8e5e19fcb3383cf10b60a647fc4b939ae635b45c950fd99a6126a05ac29f016943c633593f2897f19ac33984bea1b74d1c24e50d99556159465240a58ac60292866d5a1106d331629e8cc491bf14bc46f50ab92a21a2a040c0c10101365e6cb8024a11f130c39150798e021c0c5ef43518dba0d4488787269ff714dc8924ff98b0a0eca7fac7030dfe305a7f0c1eb0e4d3f6e607839117990fe61fc92649fa342dc3934195832a) (ReplayFast.packedGroup 6 0x13bc35e86b511fe1074262966b26ad33a602c838d057d335e9c586b520ae13bc27686bd0d7213dc29c948326ae1644adf4bb1963e004c27b8cf0802713bc35a86b9132618dca8884f10d7a141400987ee963f1ad406080cb15f618dcb574afb803200a412980cc9543193c4dd8d6701b9020600c808095030cbc1ae44c18a6a1cbc1f8908309ba16f413192750e1e074c35e85b52142391c24b80f723260abc4d384c104463b924e5c251049e00ca315cf9d1b420a047bf40b785ce397c05b8615066218aa4abc225288209f4b3b48ef95422a041018c3e91d719742bd48bb92ee140a454c091012e126a441d479231920766c08d870a8634aa346c52329250a8633790cc823f19b43618e612932220c1ef824310d61712029c05300e22962029c4ed03321a3415083df24ba330424389570f7a2f5c40e86710e3622a48d6866717a643fc08f870309962e5424d818f00a61d1a454ccc124ba07cc32d829f2d8a1afa40ecb31090e1a346608171225a19945e9828d0cde491414f8b948543330492e81f302e2121c4ab954f0cd241549938bd301f619bc06e86851662199414682a1248a2e52346c1990aca1a345e68961178d02c64fb86bb01611d963398764903302bc3f384ed127a5a1c454476b87121d742e69011053e50447128cfb175e27dcb678ffd2bd919463358693212e1942346c5610d1a2f32189c31308391a362b18a590b1a0dd45e646198a6a49d21bac19905db29e48bb426f818e03141d942618c264aca0fbcf0d03ee2bf4324826f04c2019a137c1f7156e3c3432386490b960dd4b3187bd0cfe2bd42438f0f15e615841378ad921d2090c15390090d1a3bca137c1f71e1a0a3c323426183ee0bb436f85cb11e2098456c8309163e1afc137919684c307dc55b8afd11e2332c180826115ea186493e812b1aee1c8e28f91c48c332bec3358a230aca4484837426183ee2adc57e85cb04c2147c374888d081f1f1c1cdd55921bd0dd60fb8afd04c2147c78686e9111a1f6c36d96631e8a480c55b828d071e186465991a319ae2b62190c243113507de82881f70a6e09820fbcaf503ee2bc2130c26105da0984784873123ce3c4c57885b9272e3c0c28590b71cd509861308f0915fa14ac57842ed8c8e3c32130c6d71dc107de89281f704c23c3c01285f715f2108c45d8f030442180c9678ee684c31bb437881f70e46036c06484bb1e0e0bec28841f783ee130c2648f0b24ae46fa0fbc3750de21bb42c680250c6e2be49598f03081e07dc551868b01ae0b8c5d841f7a5663c0c3908eff0d0a0984ad481f71cd605dc4e58acb06423b9a130c0250b9a23ac47888ef0a7e162424382ed0e1e01ec06e8f0515b24ca496780df09563b7c7738819103a089416890d50ed60e6c13043758de23c2c8df802528da254431b868b0b9a401c1ba4bb18a3e1bc4012863717623c2c8559135237d2ec6012858d11e2332466585690b161c3c1c493231706288c8ba8bb112a5128e25188a68c33183c30c901a961b07ac0f6946c880f38346fe8ce9161a101a674cdfd19d233aa634cf7d04fa3d425d9cbb31d263a546eb87fd1d212ece0ae8bb28f6f1edc6344bb39df2378c77a87fd1ded11962328bb2a40b059421d815f1c15480e33f87d4a37346e481689f48af741a42bd94b0a24f036c8935201810a096407e8f12a32b073c8ca81cca3ff1ea406b900ea3fb3bb47f782b8a3f70b6c17c4b01959e051458051f7a6ae50fa8fac2db20d147b65bc876899bb056466e42e585ca272c8344ac9959205145734bd597aa080c1008c1ca3d7108c21080c92711479e36c8ee0a3c7271421051e180be01946bf47d38fa634221a9c257027233441a951dfa35e4acc391465f8cbe0ae28eec70d2c6207340f38ebca3b30fec2fd4edb8d6a3b6a873c4c921cd47567b684b11ee9474e31b86f8a39717448cb92fca38f0a6c14451c5ad0e3352855d0ab29613e667cc961720d1470e9678f9906fd46fe578856b15e546f6b1e803304a2235a8cec251080251a22e8c5d1049e17e28cbc6b92822269a8cac1e70f5145d62e694111b3d432636e85eb21912e4e4508b92a2d739fc9cb909b092d19f6380867ca2c71b8c4498745017945262439148a26b173403d443d87be10f2897c3fb28d144b62e693a6a22f17ac85e469b84022a2a245c4ed0b9a24ec245869b19a11cee39d850287ff0fb41ff8cd0a193100427b83ef10f942960b8908f8712542282ed05d0361210e881884312f528be58a8565145d37261f8924f2852132c6e449f38efa23a41ef82d723ca493a4dac6bd06160c344818501136a04e21a6c60f13e505de36c81770699271612b89c4a11b00b400d802f126d0d46016830b06a13d9e0ba8b729e23095c81843f9826e0fe276dc6b90d7a581a242c48528513356af08cd507fa04dc2824ebf86123a2a756c30922b20e24a8e83a9022521de43b8eac9b9311c4a8b487790ee01a258fc6dd163d0f7627783dc816b0e2405a4d6d8aca15842918a88824f1b741d48126976b2ed433384c3001d331602391531797040424f4bc3853652025c6c9bb0dba432259ec0a922e90d3eb139401069d2cb635e890287bb0fac1ed848507b915f6b24857d01b92c7e1d490a4936b26d44a34a65a106372493a47c38e1a5492183c7c70fb60c1a212c0231c921092330c0ab282d)))) (q (q (ReplayFast.packedGroup 6 0xbac02c8701082e0e3c67d476fa49e132ca14865b194e026460a838b0ede32bca4a851f1032158464f818924a22de440448198d0a32ac37f866f0d86196c6538c4b041a3aca3b7c099182a493c26580af0d0a32ac33786c3071601c414f93270576327c175870124d51a1604c8ee91829196e04c8e69182912061b18eda8133312c5c2848101322f5c245c3910b3d12065568c4b01322f5c1c888e3170902661b2809909022ab424585650ac6329c4768c9e891702646578b8506021c0c335906f025601445d24481813232bc5c283010d8a312c381866b124a0d94057838d01321b7450a9177194e158464f88192d1a13b4a3c89e319a244ca04cc48b090202641c78b850d8a1c0c03890090e16090c3f196330ef9167e2cf812b20861f143e390d10fe222f48d1459f815e0e3493e81cd03f63c5a245c48101320ebc1c78b8518962ec4146859f163512065568099071e2e144718c4a81332e143628c4b0e06122c9aa872f194e1204556876f051a0884655866f29520da404c448198962e1418086c50e0601c4492848b26aa1cbc38686dd0e56413450a866f19561734a08899d07b612048968cd100661afc8118ffe89171b7450a86830d0a122c3b7838d00e230643378bb119563d5432d829d282245dcb07942907da0fcc1ff8033287e3ffc35f4c1998962e1418086c50e062496804870b1d0641ba3b7cb85155a1dbc60c8925247a05c40ba9475193d24965c286c50e061f743f1905b0e16410c86f866f0256090c627476f970a312c8d189250fb641cc653448b8d0a312c5c2828d091631445568925194e081c107817102ea1dbc64f49258dba2e147c48e4d191a327c2b484e90ac605d4492854698a32e145d8877d048601c4804448b851a1a141b48c190132122c5d8c38d0dba28543378cab0b9a374c3be9323282233444e586bf201e3ffa245cb851762402204ccc1918961b745c286c50e060d9450a8aad18a2329c6298c9f091632ac3379009113e5aac121879105d60262629cb851c72312a628caad170a31447268c9f191a15a4274813311b530660388aad0aca158c6538c51193d01c61c69177194e01c460c4c5198960e3c1c88f8917ad313eaca8caa8cc331c433090a6924b418c4924c198ac2327a5f3c56502664be4101905c974b32ac6e08b1a96ff0a34891854a908714944214b518c2a0b9c9624af1878212b4ada809c82531ae435d812886971b241a594ae9547080c2b285a494f700748ed49a9826e269a3b1c6c10ec5232e05e813e8dfb1b5c37e47d98d960c823b1c70b298e43b2391c6d723a511e62e684790171194e2e586370dae544485f80db05ce1074a1745f5a24e2a8a190cb51064230622f9c133040659821d0d5f116fd0c861908af0867f019ca83907686430cfc62b866b0642315433986c501aa0bd4487869518b221e4440872d1b961f1c42687f914f64f140d3924b20862f9a19fc33f18a60c8462a83a118b21b24372888d0f8e191c7bd824325ea437c5d2915917cd0e8619f8c5313522bc417a8dcb14f61dac1d08be68b3f1f648d1446f8612452c465433f8bbe0092190c025067e0c84335867f18ad0c8619f867108de17cc31b8c590b3e21e443d8867111e1b9434f867f18ae194c146832117ce0e24a824321867e19c45788b510bea0c8486f459f867e19c434a859f15e117d63e587450b3e1a522f9c46f0b9626a4679446f974a11bc31b8c5928a622343e3889b048652b45a8446f974a172c19f85f50be658f41218b5125ea316436b955f18b90cfe19f846f0db60dda237c33f004a2bc47408be7209a2d4436f87d504aa11bc12190df0f961ec4142859f85ea3062237c33f13522bdc05c4377acce3bb43ea433f95e2306417a8b5118ae19ac36289a901aa009436d85cb0bee3164033876317ce0cfc1bb96e108de160c42d81411376359c1c78c4f199a5ae42b18a7a88df316417a89a918a25aac53d87232aee132cb074377804a17dc62c86db01aa51343958c51071e5ae475a85970b2a44ea19fc6db004a17dc62c833f289a1cac1c7859f1d690cfe01285f718b2019c944837716a2315c33586db0b961d8c5f383010d8a11bc19f885b18a25aac53d859f28762ec6121877c88df2d4418080250bee31642e586db288e18b4873841d07964fa4121943b0a3e13fa1bbcb510db600942e585f718b2019c3b18be7051a5004a23862d205a11bc2c8841d1aaa0ddc5e283cb0e56035c9f48eab048615740b8907088df00942e58c570cd62d4436d85f718b2019c3b19401288e1b1406a80db224e131432782a508de1cac62882310e1a0e3ca5482bf015e29ea3b1c02513520c243b18b1f8d7e2b5614d91968ec754141d48e7a8a9f3f6c62140c397622c7c27686b519ae18ec67580c3043614543988537201e4f3437d85050a9e409466983fd1b7e07ac4d383590d7a1ad48bd454f8a6e1cc42788fa92cd60094887920d0a9e48143b181571d6e10c475d4763a16239422a7ccdd0a9e369468d815919f9153e68b80df18ee022c6738ad51a3a33fc6ce81db094a153c3b1868f058e36bc3908d8c8a9f1d5c2a74ce7885e380467c4cdd800633746734c779a5e10bc69640c399ae18ec6758bb10186141429b86f51a0e47dc63b40c3963e1af427b8ce9224e030c4dc82f90fd933a658f8ce9134e0a1c118932299d7) (q (ReplayFast.packedGroup 6 0x247b682c31bd600f40808f7101fe3d741a1806502023dc4252881901fa3b9c07f8f5d011203bc3aa88d71eed00f61618deb02023dc40048f6d0002249406480c70182356c1e18ee7140a3ddc01e814b082a3daa0a5c243018203240638ee7140a3d740808f71006e24941df88750eb24314400862702960f9434786cf0c1249e4958403d9eba3cc401e91052625105622d85f100490f0e2248d5a85df037c06280e3013a12ac45e42c3800203d407b8110832f0ed44c180ee82233b9c3b78d5a801300040648f77089e2e748d7400182023dc40648f750002163c7b980091eda3ddc22782610846355481a40099eea031406380c902023dc42c98ee7135a37ac07e8d5b006e017c0818f5d0b1e3dcc253892501be21d43ac90c50ea201d45a6803d05de41142b88627082a3dac2fe85f108b6190a000cf7500023db40538deb00123b9c07e8d5b02023dc4253892501be135441080d18eae21d2004c08900ca04047b884a7124a037c06880092299034608881011ee2129c49284491ab603fc7ae82c705863da47ad84a31046208486288170eae03447b783c30a1e12b423a85131d9214fc742837b032d034606f93131e6208c4102837b01a20282224c06f03f61a121e0c4fd1ed504467bc811102021a3c7b843438d1e3de201ecd5b1e7a0d0c79840019eea000401e8f6f139e04467ae810301fe02ce7738d5b0166058471640d1833a3b22059c06f018a02ca01ec1011ee2129c06284a3104620843a88801102e1d5c01e8f5d01f2040c07f8deb1dce038c37540b3a1ae1e2201ec92502023dc416382c905863da47bc8f5b007a37ac0688f6b016601d42248d5a81a334549d6853f0a8606640688ec880eb584c5a6403d81ea356c7bb8f79124a04047b880b31ed600f403a83c1101a0f941418110894724940808f7101be1352000c1011ee23dd40008deb01ea03e407b8d5b1eba207c34789cf1ef23ddc7b780b309463daa40fcd5b00be04047b884a701be207c81c89f30f11273e0808f710d1e3de49c38f76800304047b88f75094e249406f808900023a1403081e3201900060808f711eea129c06f80011dce03f46ad805f139e285681c89f3a6de3b22000c08902023dc47ba84a7124a273c004800113e6434c7b749f380be356c81684531eed273e49281011ee2037c8a6492582023dc40648427124a3dcc21a842f1ed646447b649ab80c23a1245ece2d117a3dba492cf77124a109c130892501923de44d592211ed526ae0808f71086e356c07f868f1eb9249621381011ee22f3c7b684292c9a3daa46bd31320963cc245ec199033a3b2408c8eae90331c847b447e7a1ae3a12080c1011ab604147738685818a1a123b7c78902c2444c71646858f12058434246eb8f121a1686b8e2c8cb713f471646299dce356c3c48161214638b22fccdef2abd17d639686d52962470439245e587be50a221ec4d1087916ee36e902128d9087610e89ab2c1d16ce0e6828d28bd166e47482eb0aa9165eacc8ade8b2b0c043748d771d6250ea2aac5550b3216546ed45558e123d842cb913a897f410c3e290d106020e343be88e9051a0bac1b8894f02e207ec40444858bca178c12189f287db19a41f6917488af1b5c37b4413882617d46b243f388fa16ec16f43d9939e351475542d78b8e12fa143d1390d15061e803818724fa0e344048119012602bc143877d2646272c87c87e71dd21f5a143c287030e49f41c6880902320f6404980af05ae272c1f687e728524d1c1be9445252d0b5e0c3927d071a202408c83d9012623a416b95531a1a17e41f680330536121216bc8e905ae0e340c3880924fa046414383d903121554b9f4287830e49f41c688090232024c35a86b70d66504414388d70bf21bac1f98456890b43e43eb4287850e061c93e838d101204641ec8093015e272c1f687e728521214a2287d6890b061c93e838d1012046404989cb2c8a1bac12782870d66504435b86b5052e060433084578352191a143c6b328221adc0c3927d071a202408c8093015e1df4991824f139643e485387e723ca47ec3eb4187830e0a1c09a83d987b21734a08968b1396115c01943d987da1212143c1872d1624f212ec067189a2f641c88c16830f061c1c685b304b9061e057838d2d524d5c32d870f07b212342cd9409050e58f48de8d37030e57cc0c181cd0e321ea410f811b0c524c8a143d24f0be20a1a2cdd6a916f257cc34243d9a6ae196c0578031005e007cb2283ed07b2429caa58f950b3613fa32dd60f020a196a342c9cb050d196eb07942907e6139204cc079197101c604c8c15071245dc0388099182a28543b78c4b00e22ab45c286c5194e196c64f86850a3e19f4646468580e2026460a8a150d0a1dbe335866f195e1dac6554685994e01c4556865b193e158c3808b850d8a312c04c8c15113a52a4830838f0d0a05c48818c8c8d0b57841c49371165a2e9a32dcc4b013230542768b850d8a0e240388aad0eba45dc6578ca70dfe19ac2b294a9109a1c2c1c788450f26105c28f8d3f0d8e37442b4812b18e652942049464882f13b4af089031a4101c63428cab0cb6329c04c8c15142a1dbc0388caf082e158464f900724a213b41f583fd19c2062438892ca882f0f7c7304071815e1dbc5c28685195619bc04c8c150716312c038829f0e6a389415d8443193e) (ReplayFast.packedGroup 6 0x10840a88edb2069002600481991bd600040088f6b009a356c01b8f5d00863cc479e809b220a5b9a021c009033237ac00080111ed601346ad80371eba039c02191d700e9010e02c85f127ee4c8a020c00100223dac026807e801300040088f6b009a356c7bb804100860024742404388b6001c773800103d2086445b815123d21924323802d004e2bda020c001009a356c7b98bd102ca38b408b9294807f3dcc5e88165221238b2008c0010022109c21b80851ab500466f583df099600fc0208043000e3b9c0088d5b240e1d7c41288a70b1a47fa021c0970931010601f8d5b1bd6010c400803f1ab637ac02080438eb221d2020cf5d1ab6010c0038ee70ea22d3403a8f3d008238b473c8f6d22122f44227868f04c23de2020c0071dce05940ab8f731d0a01047b6844f038247a40178123206a1082020c3bf07ca177c7f591e8807f37ac7bb8001010a119c2298f730ffa3db2008c4a9094e3de46778f74800f00040038d5b00223a140aa911d1c5900f6000901e80234dbc0038d5b0002004471681631ee6473c8d08f6b1d9238b40cd910f1eea00f4213846308a23dc48ea80f10b2603fc8b48dea807b00040424011800e356c000807c800f001c03781fb02c238b43c481170f76053a003c06f03f6059c7b981111eea0584716878901d21af435b86bb000e37ac01b803f063a0d04184830b1ed213f47b580a100823db48ea89f3006e3dd40ec80e9033a2bc47b78f69006e3dd402f803d01663d6c65a8010816702241028f79013a0b543a04041822e05349b780cb1d9206745788f6f07a639fc81689b70c6a3cc410280411eb5028627e8f6b006e01bc213931f086e40b47b8919f26de3dbc12b8ec903322bc201fc06f03f6058471690e30f1100f61e08037236a2824403400780de07ec0b38f7302220584716878901d2017c07c90e303de3b2404581f51ed2013c0488f7503b2045c18e83090616334409c83bd03323e1c27e80071eb632d41b4801117ea150c7b783d31eda475498f92d080230da4045857302f9001e7b482a9055a3d7479e83b50f822ba42b58ae68003030406280010d6e034477380071bd603d46ad8011033205843148e2d009e0d4a008c007016637aa003c0071eea034477381011ee2164c253892501be13544108757014200fc71680d11dce00440628199033a00f201fc1011ee2001c7ba80d11dce164c253892501be00fc0d295b7013903460688e2d01fa356c000815703823a12068c0c5018e03244d68deb01fa356c01b810300021adc35e892502023dc4060811b01de049411989b7077a03447c882530bbe17c47b5920710060f92068c0c5018e03244d68deb01fa356c4928b4d01a21d3a092c0c5018e03244d68deb01fa356c01b8103124a037c79e8b4d1c0e1d3a077c103018a031c06489ad1bd603f46ad892502023dc402a80571e7a3dac5a69105240d0046003853f249a00440cc8001018a04940c8830901de37ac07a80f70c5103be000801103320494062819106fa40dc7b48cb5000e3dd40f280ef1ab603f477381a5032e38b2077c1011ee2001c7ba84a701be017c98d401182023dc40038f750002037c0598deb011203bc77380fd0206356c7ae805f006e052c0e08e8503be48d476481d5013a3da4008875483bf00dc856875b0139075607e8d5b000240dc0d981571c59070609091e88297001c7ba800103be078c0f28ec91d0a3da41a0928281df02cc6f581011ee2001c7ba84a70002249406f81fb0b2603bc7b482391d0a03fc7b581551c5a1e240ae82ef1ee503feadb93ac81df001c7ba81011ee207ec00080c501de402c1da8f5d01fe03e63c48121029903be0038f7503b204047b88593094e15da059c1011ee2001c7ba84a70002037c07a80f901ee356c7ae8ee700be02cc11c8f69076a0b1c8058a150f2902ce07b80f50f11001e059814b000e3b9c00080c501ea37ac077819d034a3b2471696c5032f01243ba414b81660664077c0ef1ed600040038ee703aa1aec35b81011ee2037c06280ff01ea3d746f58043275a1d6c3cb868f1ef21c847b483b5058e0844267806b13564112077c001000e3b9c0ea892502023dc406f814b1ab603fc07a8f5d1bd602240e08f73268611747b68065094a0b0c1778e2d007e02743aa8197102a3da416480ee85df117499a42c3834a196a0eac1d703aa3da411c8e848383001c77380010d761adc062815d00d63a120a5c06f016503be3908f78816702cc003c0010d761adc06280fd1ab6001c7b5806b1d0a038e0048bd0800f001c76480c5018e03244d68deb02023dc407e8d5b018228147ae80010d761adc0358e8503b61a3c7bc87211ed20b1c0808f71124a017c3478f7900021adc06286bb00d63a1401b887510162d9c3ac8f6d1ede1d4473f861300e9001e06280c7019226b46f581011ee203f46ad800110ea1d5400387fb0b5240fc0e0853f01c5001e7b9800717a1038e68a8f6e80ff356c004c1570cb5001e0b292831c5a0c2490440018002356c0048f7317a2059471680c521ad00060808f7100023db407f8f5d0d1e3de403f8f76800304047b884a501fa3b9c07a8deb00123dcc0008925018a383c4118821218a205c3ab80e31c5a03bc00384110a161f9a077c0f51bd603f477380e31c5a037c062809d05de06640ce853f007b12cc76440098002))) (q (ReplayFast.packedGroup 6 0x24ea007cddf25e215fc397800f28da393439486b50ce2155c4eb84712506079c07b91310446018c05f84cb00ce01c407286412cc903960e292a5122d02fea36835a80c715fca36872f0e52393435a89d703ce4bc489880670aae088c9418e7f08e219c41a98063004a18fc05f835d2cc902fe03890f1038a2ef403489a31c65018e397857f0e52393435a855709860b2416089d703ce4bc4898806704464a0c238867128da163429f8427042e0c7c1ae8199031203940318df51f8e3efc7d58ba3094a09745e980ff1149018e000806301ca16340f18ea31bb23a74253808903ca02fa0f1c00100c603942c681e31f763ccc6f884a701fe07144528bd283c7078c258851313b215d207bc00f0afe393435a872f0aae39fca368ddf020a03f41ae91611b2d003e1a9800f018e032407b826f0e5e0ba40a086b513ae0dcc38742e9a0761a2a007c1eb25e215fc1b4800f05d2130c1d99367042d0da60f5835302821ad44eb92812646085a1a9d2f106a6449c4dc4353820615fc3978e4d0e521ad416e855709860b2218fc1b50cf10b26978857f01e6003c85c89d683ff2584345414b9e423c642168d46814b161c8c140418a7214d40208c97014a083461d40a58a7201045b98c7f0a6a0fc405281ff0592052ca718a9d1e221c2c09994830f2652d20a5c38918fe27bc2138199249e02bc7ea846307ea00bc1de814b1012423c8b68bc706ba05146ec8e9f07c6344a164c53916e60fc429a8c0706020c7c0c3924f285229547ea84d7078a02bc1c6877d288a508a0ffcb731876325c0ff8c070592090c05c8343993a091c588431fa9c60cb454e42c9a1be08ce3e387f1278a2c420ffcb7322b20a3c4a18bc700e2090c17f836b27562a74af88c9c814b31fca918e8f22b22f1c1ae81012b9101060ff87010a7214d428f80410ac23acc98584cb0ad62da449480a4808314e40ff87010a6a310c020884d0591010629a853918862deca71804107e2493c86780d703ce22cc09582330f8e0b263f893c5162908ce5bd92f720862f348478c0e83ff14e429a81ff16f6080c522853916d214d41648b7a83ff14d429c851f03fe083472a8dc9186107fe29c853503f601041198e550e0249f409584f9026a04dc0ff908f2aba2f320ffc12b190e13a4500870102e203d444e883720de5574830905b05fa2f342a3831b03521b740ff83a91d16049c2b482430e5642544df87aa846714e429a8c8709d21c046078301113a418438085350a720fc472a87eb20dd010629c85351402538c1f8838d249e061c93e8809132e310c09584f9026a052c607859f097e153c36e80408297061c0c0814b18e21df41d5825304660c7a1a0c7170cc50296380883720b6227c3c8884d108a0d0c09980a5035a4be41a08171071254245e6897b17790d0e552897b15250d065ff897b181d0bbe5598c8685ab53fcab340b188e205c405842c98a3e3722161c1c100cd077e1fb81de85033a9409f42618cd604fc11cc5cd04331c3c620893c842714142f68c408247532c1d483091cae048c2dd421189da156493294cf28ed081637e85cb09fe10041f78d1f06b107d68f1821b1fb23c8437a8f0283df465c92f41df8c7247320ecc63708ad075699384ed24ca03d466041c186c6049a0d2c3f7142614d40d0c055002106760fd93c483371b5482b41578daa1cbca5083a906125a9c5f6858326aa4edc9b780c705c6055a0cbc067027e09744388c1683230c243a4417d84f24b3ca644157874a53220a5c29b024b0a5c3304111a27a3f42080d0e32aea140a029c053178d03e6ab483fb2d6642f207ac04f023206e409c40ef84b60002074c6b90bde140a073c38d015e16cc3be40e39b160a047c940d192de362a059c7ef0c6e591432940a18cde0bd46e095710d4a422204dc243275501fe33782470f0a1aa49d5407d8ce60bd486e4075a07a34d2026c64108d9010e01e8212807f14241d78726807b15fc0a082e91c99002e29f848c801344c44c34007888a40b2000c0071dce002c6ad803f000e3b9c0008f710b5e47dc00080091ee1002e0008f711e56001c773800b223e38b2008c139023a13fa005c0011ee2116472d400988c23dda000c0010022001c773803d042e00248b4800b1eda001c77381e91d0a07b47ba85130996356c5e78bd10a6a0c8201ec0071dce086c008c009000e3b9c00081bf1c5a00446ad81571d0a07a410f8009000e3b9c0df8e2d0022356c0b28e1b1ee500468b48008801700248b484cb1ab6002c4508009000e3b9c0088e2d1a0a356c01e8bd08023356c0058f6b000e3b9c0ab81651d0a3dcc0f481c123d200bc008803d889e3dda008c1511db610dc21092890049002e00480071dce00040058e2d02ae05947428f7303d2070422281511db6426c81a8f76801706fc10b81e909fa2f42004c00b00123a140088f6b01c6356a005c0111ed600040264009801237ac0038ee7000207a48848151029a4dbc716802702163b240d0803d1ab6059403a8f7300fa14f42d485b11eea002c7b7804323e501f60f488b7279100f60038ee703d2053400d803c80eb001c77391091c5a00447b581651ee6116c7bb404385ba130c8aa400980223dac0038ee7000201346ad8009007d01069708742801300040088f6b009a132c0038ee700823a140f48009084e2f3c7bb83cb0382) (q (ReplayFast.packedGroup 6 0x175429c841c83bb41a42fa82db01b609bc396809916ee07e4a5883df16522d1c01e83910db618ec55e821516aa405417a8339086a10a421b83130b1649940ee9335028107d604c8b77014a04fc5a38b2902d62dd49978859157a1fe43ff40a58cfe598c14780a482d702645bb931503ea05ac03380b316f505ae0fa813f0cd641645a3809916ee2af417a816b2a162dea0b5c16b04b907d604c8b770b96504436d89210cfe0b0482680332c0a24f209ed60b067102662fe8921027a02645ba81f516f61b24b4383fb232e13fc28f9163050107d604c8b75027a2d1c49086d50e5a09843968abd05ea061c5aa892103ea132c49e83fb0e1e4cd424f82b3172507d67ec913a81332d1c04c885910ae1fe444981f5295e2dea0facdcb0489026618c803d027a2d545a385fd20ca0f7c1a98dcb16c2102c04c81f524e102666e5866f0e0602621a9d06507be4ac4121866f007a1c0c5bd86c921da52bc44988610e8a201445c813f0372537218cc38906322dd41ae813f0e1e1cb41a9435d8cde1b0c4a1875d04862dac958870110ae215444994af16f6372c2754319871217f449082c9027e0c641798353867e2dea18cc92105920e240338e1716f50b260c3876a827b2d1c49082c916f604f418c8b75030e2af417a890f0ed604fa18cc13d05922dec33794af297a224c121838912861d9409f413d85922dec364803d0e060c64337813d295e52f487683df1126090c3a288b929ba42140dc851f11950c661648b7516f62d1c55e82f5295e225c3fc83bb030e3f62164c2c90cde2d1c29c9125157a0d6417a957120ca0f7c93882e90e5a401c04cd4dd01310bce39686d51d590ba6381905922b200f2164c99316e90b0633f83da84bb0974372416b9242172c360888d112621343a28699282243a4265824f126e05ac0c394dc8517533c12941b989da499499386b10372330212ec6cb16c1026612287f1109a086c7ec86c316ea264c55e806d01322d52122cfd9278a2af210ac72d168e2af417a8b29042a1a6444087f90ffe088e925803c842b1cb45a382f516522484335866f027e2dd4879900716ee1dac739803c840b2e0c6cf41ffa41a5a220f8c9f9066a363a07bc5af23ed02eeb2291bc80db011c042964d179500f656f806d007a3022036c01300da264c607406d80da02ec59c403d80da03dc01e8c0e83c719bc123831881ef01b45c7917f167101b600980f7181e01b4095969c80db03dc607801300da264c604406d80da2f820e2c79d0d4a3702036cb390cde03dc607801312e614e42698adf1802091c17a870108361dc43cf88792d26302c34a8cd50c7619c40364143a1d200d61b1803481ef2ce407b8a610266050c00983f716722fdc36586e5111a224c3e387450636090c6dd8dcf181630346a880bc82872ce4604866f0b2d03de56f8b3917ee1b9c4468853030e3024844824729f102ee05d8ade80c7390c37a8e58802702fc0098063048614f479d406397d62b7c0098c0f00c603dc60586c90dc6224c3d895ab15be0bd45f040f78026303c03186e9111a1f1c59c80bf0b9643a41218973063604ac49e401397c2004c5f58adf00f22fdc17a80bf07f633c4605840b01ee05040238d01149505066b586f51af103de80b91ff224e5af49278423197a34f2009c973017e2b7c17a8beb00c601e407b8637040a36b47d291d1002503de5f58adf00f22fdc17a8c0b081603dc7cd91eb1ae903de89396bd08463672031c06317d502fe60480bf181e2fac59c853317c21ba44468893112e214c3e387450ff219bc4c083e10486092412280f701ff22e474483df0256503c7de40f78dd2225c3fc88950ef622343e3878d12da25c45308cbd026604bc1ce96b5077605a439c81e10ac61d643c1931302fe06aa072c24705ea0a2c48987ac817f2fac6048b3917c22b7c12380791b96298465e81330c661ddc0b780638a522fda01ec063007902ee37080bb18162e3c2e5888521d102ee6078b8f04b617f41ad806725ea00041238ff91811018e0218c09171e2f8405d867120d20e3c03140bb808630245f080bf181a02ec70440bf8cfe174c33180a5853217d2031ce031671010e31b95a2807b302c59c95fd2781003e397857f25e2003c36d83950c9e379428683cf0d1219c428f838f0eda00f40218d1909da14d4926925724ca24ec6ef86110c3a00940f8847107be123c38785bf01ba3ae41b981fb01fa340c0318a79026604fc4528b8080c71ba499e888d10a63ef45f18b4914e6419c615403d8e5e401c007803d0b961b6c8c5403d8afe50dc0078de5072a13f40218d1902720124276803d2289010e007874d09da00f600783950d1215fc397850d25e2275c0f88cd2801f003c75c803d0afe495c2479264807b010c4b08043001e3ae4179857f0e5e136401e86b513ae33dc031872903e20dcc93b4063801e3ae426c803d0d6a275c021872f03fe035c9259276807b00f43458140808713b44eb81bb22ed003e978857f0e5e003c03182150366275c2ad86b5007a1efc02140638afe1cbc03188870b69018e2bf80a50d6a155c73f86b3001e018c3b6911f0b5e0d7427e8535042243a46cb40a5801e1bcc01e81411cca13f40ea868a80c715fc007872f1376528493b924c801f003c52686dd25e2018c052804280c7003c2bf872f2942346436e88ed0286) (ReplayFast.packedGroup 6 0x399407980df0a2a23944828b0d135a030c130864281e7271420e40df81e603dc3de80df26523b1a06fc0f701e61ef438690070436163428a8e65004a18fc0f2849b055e26b406f844883cb1c34803821b0b5e16ac6db81e5137611641b08b2303cd07961ca80ad093903ce079809701ee0794323889b0e1a401c155824f0be208848cb81f9209218420f2c35301ed03ce3869007043619249e68363004a36247e08aef085a10cc2d7848f1fbd037e32586b30dba198c8b683610e3a1c6c7e08fad1f163f347548065059a023425881e50a2615e441d883d218e1d9c14980df01e60d1a0bcc9b91a5105ce36e8e4c81ef1c34803821b02e603dc2d782b5001e0fca0b9c0f7056a1c348038e6502e605e428086b509de123424d821b0e1a16ac6db80cb23d905e607b870d200e0684448417381ee1c34803907d24e20fec44840f78e1a401c28a8e6504360e240b980f725da49342c08a050b5226b415c907d054a00b441c40f78e1a401c10d80f707e605e407b870d200e145410d83890b5e16ac1ca8db7003a0a94117417981ee1c348038515043608242d785ab1b6e07a40f5845907121c348038179280208be87c82b882f3479415c82a5003a00b409c850102f21ad472b92a0841303dc386900707e6086a0bcc36302f103de38690070a2a399410d89ad03d607b4104836314923c4405693cd083a123407b83fb092a0094577850d0c8903de3869007092e03dc1ca42098e1a401c10d85372cd6125428281f39ebe0e520b9c0f31162040c63e40d383e61bfc0b980d30a3e082420c8f3b048619ac3b195388413098c236417382e607ce299822f04c632120b9c5df03e614cc0b941f3aa7219b437f80d3041104b636e83892a120ea4a8294a103e62d5c39240d381a6003c096446d8a6608be2958320825b147c069812d16e208bc22ec533004908be37096b31e76554c1fd925f128e08bc240806688a33cec27784f1139504b609685df01a61144293817288a3034c2998263064104b6096851f08a211740d08a8c88bb158c0d08c7888a3034c28f8527034205ce1318024825b003c069411d8e122602069c51f08a2034c29685231ada421419040d388a2147c22e812d2bc21b2c293813d1bd2420c1f89275023a04ac9f28301007a520c0b980d288bb147c37090851641114628f845108ba41f4938812b027a0f7ca968c8507ee39c420c445d8dc22c8428f95e107e23f5222bd0430079114628f86e10ac214b42918321210a2c3a224c72f0b0a3f84636444585ea29ca21ac613234e52c20decd39037a3b7a20dc2dd23e910562e482f888232c3486744019d4647dc2b743f597663bec74b81551c7901d603a8e6687cb35247978e7684fb3b8c777827d1df90f6e095826087a74fc409f43cfac8a0f121e1c1851c4a0d069a78747068233ea0f3c3611f9506d60f381b51cc90f06361914e83430fec02881a11e750ef639690910a760ed61f8850509ba138c20643b38a4221ba1cec6cd218101f6335807c872b0044282417d8e1a1b641c594a107521d4ca658123241a05f21bec0d527ce1d8c28f82431e750dce1ef905b28b50da629d9580842745dc36a853707f63cec10989dc86bb18dc82b43538b9a55a218fc00510fd079e0f3831e864b19742fc43238d961a3218ccfe723f90c4e1fb91ca85ef1acc6c942e9871a451a160c00f1abd0a062eb88c684df076c91a4261ad6624f212eca11220100163408004848b55e45c34215a61a2eaa0fcc5d1064507de25e88d083eb04cc2b294f2816702cc6e58192833718dc0cd40b3804a02cc0c981f503ee1bd48ec41f7804a02cc79d41f583ea2bd45118ae5040e086c0fb41f583263fec55b8ae51446064c3b68af30e5a0d6409982012cc22b64a508569214a36e2059ca230326090c55b802503ea2b2c05994ad15f21f140fc8af503261db457988270fa21b4417f80d5064213a40a2906d20260cac1c785ff28da15a428e41f983ea1e1c56541f58d8a064c06a8ae50266080418d87cd0f9e1f1c3c8884b0fe20eec1dc838f28da15a40fa8af50aca1684348870a83eb064c3b68af31a4a36e48528ad88327064c57a8afd11e200948bb8ab707122b640eec32106021b2c02e893c8327163457a8ae5041a063410d836303ed06360c3802482db19b417b416b9fd6064a09ec09916ee2d1c09e8b7b0e5a372c55e909316aa3f6410d806d16c201e46a38d390a521bd46a1413d827a077428f86e9112e1fe44498745111a219c429888f05d205ac5ba866f0d8602645bb86db168e24840b68a3d106e53742b3813f1bfe170c997824307be49943288671031a26cc2388fd924520e741dd828d071e0bac74c8724831b13b45238389211e5414a4d818f031a0a5c68580dc82db1ba44498745111a214c33781f502da04fa0fac567071a19fc160828f1106413459e89a683bb05ac5ba866f0d8602645bb892103ba1a7c2e186e5027e223433f8567051e41345b5803d064a335451e41dd827a0ba40b58b750cde07748ae86e927ce181444688930486214c3a28fbd07be49c445c94dc83bb04f4174816b16ea19bc1f8908516c21b2c87686e52006537444982431e7104f60b58b75027a10945bd413d8e5a492c0b58b75168e2ca4337803d072207d40ee867102790776337809916ee1b6c2bd85f501b607749c5862d0c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x225c3fc87c70112021c14f8e25210202241c4875d044606bc14f824306360c5409582fd13ee3a2c746838f077207ec93e816a835f11e412183db06350226044818f035e06d491d41af831e019c045808f069227ec007872f073e279c44687db105e0e744ea81af29410d260c78223011204fc337834911b248cc2b280d324910d260c780890cde088c4c0824311d20bac2aa87f31d8a33b20dac869111e08fa044c0890fbe0e7c44687db031e02340da9077073906d60da80890fbe0e7c446878d031e088c0469077071245dc4fd9233030e23620dac0890fbe063c0469077140d02261cf888d10ce20bc3ed818f00ce1b74045808f011a022450384a106120ea432a866b0ce2195c267872b0d5612cc4ef4089831e019c043834901120c249448ad506125414af783870e1a48342864089831e019c37081b525120d8c0c7806727f6500404441b5831e019c370830d036a50045e280d72a9106d60c786e106c602260458089011a3b2c6f681b501ea3bc471b916902c235a21a4c5cb031e019c36e86e10116022404683a9075e138c944973f06922a046f68ecb036a03d48b4939e89c7063c03383af07620ea42e5818f0dc2022c04690e92c7e42a41b18eca899f0e7c4468867031e019c36e808f011a13b449d92890b7e281c3358656852b1bfc14a44b38ad21532258c18f0d9a1b2c4a044ab848e41c2250c92326a625d21cec13f26a625e2111c223073a1282111c4ab118a063c4d086ff0cd6262406990b52116088a1ced15907391286250888d0fb6133a255c4a1111a219c3ed838d073a063c04384cf06124564af789a1067e0a6c91d87df1332465c94444a1831e1b943658988873b24e40c78067010e12844cc8187073a1f743b584ce894310940c7439f831e08fe06986e88447158c25541af8ad248aa0c7c4b309c6023c0c7872d035e088c46788d3118223347f988350fc64d4c92588c2844712cc0d7872d031e022411f822313b6263c919878b21a24d4c4b5812d17ce2512111c1af09661cb40478223132a26247f988350fc6492c26742238ac6063c0d784b3047e1cb4045808f073e2724274854b106a1f8c9a98222873f158c045808f2466081c3c5879120c21fdc47c8548847f022c0478089123a244409e8919040e13a425041f58e5a04b20d7c18f09c606bc0fa891d0ac623020fac08709661b540d785370ed215a4396818f09c607d492588c30ac625aa0fac4b309c6022c047935309621f84095883311ca139c2a68133119d06be259872d0daa063c27180870116023c29b924b0ed215a40d788350a92233c48e896b026612c20d7c4b30e5a492c271808b01121e4c3f184cf03ea4d4c0d788c083eb022c04481af1185063e0c781f509661cb4925890c831f07d4259872d031e492c4ad418f8a1208fc259818f2466081c3c787930f22416c42787f725ee0ee4095838f28da15a46fd9650847f12cc396800f03ea088a0c7c1f50966138c00786d50e5a0e7c01e894907125424a8283a906124564a50818f0aa207fc14b823f0b76187c089439f89661cb436a850903ea1594925896912b648cc3c68525073d14260fa84b309c604c446141f589c607d446084b102564d4c3ee905b04c2235498388be83eb07d4007813d0962003c099813c83eb07d4045808d24661e2c868935306de0e3c25992330f26213ca36856912321494b2841f58a7e138c04584ab118a24449a987e10f2207d2275c9b304c1131636194068967138c46e84b3098a159428444c589d6285c259850b0f164344262875d12f9142e4d284e311ba022c04481ae89d712cc4d284e311ba1bfc33584eb113e1e449198509801e27fa275c6c5126512ce27188dd134a022c04489ed0ac612cc0d7c201035d12ce27188dd0ac6022c047878b20c212ca271ce491b9627fc49984eb13da142441a87e309c64d4c4be44e39b96138c4aa893313fe13ac4f685610e021b142848833113e45641a345098116440c4ec44eb9b96138c4aa84eb119225f2275cdcb134a24cc045808d26a612c483887db0256090c3f88e8889c7372c4998dcb13fe021c271897d09d615844f680af24c25a340c48137026a1162275cdcb011e02342758a17141e061c50544eb9b96138c4be82ff2be21cd450589ed0e020a3c3ef86d10cde3a1c87f906f09ce4c02271cdcb0916269226cc6d908dd13564fb829f06220e0c1d68008899f256c9a98910896712cc2a544c5a6a624ca259c4e913b112c65019352895b1854b0b44ab931e003c4ca44a9853e1a9c38b8664816348bc0588ff2894f3fdc4a587ff10e5129624b849f0156114a00cc0191b85128e91988c088af115c09e4499815e3e54927448186c2086c7868e5500463f8a23acf67167d11b688582be88b300cc5d7960288ab5334129423f847e0ea43924453812e1152224c31502790fce09e8fd9040628d21a3c18721e10b36229822c856f14140248394855f0f7c399422f845e469a152d20d22f10a4e7768fef056d098e36a87b6845f13148d8863b20510886063911084131c042a241e78a5e134455140df83ce1c34803821b1cca03cc06f8515161a085c4d680c121f9079e38690071cca03cc06f8b0d03ca1c34803821b1cca03cc06f80f70a2a085c4d68105020614dc386900727161b5424f8057027200b4b0293eb0cbd079638690070436) (q (ReplayFast.packedGroup 6 0x238c1c78cd3014e3d1423e410f802a2c240968add11be401c51240e5802a177c36a8427048e01e407281c50a6e415c7fd92010c860d644c88c271ace14a40878d52838b005403c80e5048e1cb436a81c5022230ccad18359184e2e6c26881e5224a05148258d1283cb3d2412c8d4e838b005403c872d025a07120eec61522dd0716072866f0d8630cc39686d5002a41e461383b3200e535a087c6d50ed21614396895d19a61c3c44881e51e25005600a81c5021e0e240c381dd262a259c16480670dba0ea4a8281f9a59e06420eec19d030e043c11589af18b629f4164856518c219ac1be410f8132067408789af03ba2fa2087c10f03f24c54158410f80ce034c374888d0f8e093435182b1021e0c52126c24d0486050caca424d8dca22343e39121063507e6372888d0f8e373cb45824306360fdc09581f8845706740d18831045631943978dcf28321aec35985cf125e560c637422b97d20c0437293e51e9e22320e2c015004a071426e88a90981089e06380c9199907160128099033a154c0e28c35044e08acac89159128622145e0422b98f2089c1c48c9113c21cfc291888d112a225c3e3884b0ff2093476a8bc107525414184908f17860a5c115424d99222a5c3dc8207283a5a12113cc9118060c0463c873f0a4627ac446812b0f8e0c5412180e702662a5a0e2c099033a19bc21281c5044e09348ac87f319da04ac5ef967904863a240998a5e849b0934134cc0501a656ca126c1c10849089e0128425038a089c337819d2cf2090c134915901a60934374888d1126214c3a2932f07e222e4a7a426997be166cb49424d87be0674b3c824904861094113866f01a61ba4446889310ce1d1412688b92d2509361c483a92a625414184908f051a0a6c14b84af045653d2113c19d04ce00f4372838922b254144469679192a0a344338249095e4aba0e2c66f033a5664584819d0cde566457481c50a462bfa0e2c66f2b321c0cad985951439043e1218dba802b026463189ef033a30ec00a8b11021e071464e82c9030e301c45a8a9c83c71f1c0d7410f821e2c4461d89ef0aa61c241348c9d01ca01bc1e280411b0a094c82683f10cfe0132087c553021e04ac6e78c9d0cde010493a41c580fe3704038828f1d1d043e58889ef0aa6373c64e866f048e1e740e280410f3e1ab403881e30cfe0f7c826810f09fe26a4282410f8982538a073c0e70e963a2200ac09918c606746508015193a043c113422bab9e0614330422798762c4417a8e09282a50c433988590ff21ecc3e793c521c2075c115410f8132067463180150685011602083f12bc2520a00ac021194219aca918c3b13d227bc2a985df262a01c4134870b113a0b5c3e7828d050a21946039325071254145e382ff295a01f4aae90c3008a089c126810f07920052142cca113de09a43359523060241bc0c38133153909a60c3831329c5067604c8b5316e60674134873f16bd09a65a28abb041a225c3fc93c5168906765b98abb168a099c37288970ff2067409e872f0a6a4c220bec5cd02f9028639686d50e4e0d447cc916e8133026460d80990e5a372c53e8b530166492c45a8be8813302846e5872d21262dbc29c8abb168a0bd44c98b6d0cde09a459b86c314765aac1da809884d31cb4849853905a24492050c0a113261cb433789e1161630d417a90072d3a1c3c54b812b0712300c26094c5129d028629c91250e5a424c4c980a104d20d6447b872d21260bcc142426985ea30dc61a93c106020bfc13440a18a724494396909301420b4617983588143028447b828595ba0c04381872d2d3a401c260812b143a41ba050c72d2126264c14289e5193230dc0509007153215942608c92850b1cb48498993050a30d41688bc11ce6492c60142d1932630d4396909305e6300c45a8dcb152d0a169e094a306020bfcab8826997be0bcc5cd422b850a437c11582d107461e8c1344141828235d21a4c4d1041a555c89d87f70e12563a19dc13f048e32b217ecca1155e305c19d8c8e844704f4afe844884231b7436a835e836b437c5c580ef15b5063e0078ca482d7080c66489528163171c3398916811f499c130408d8256039a045c3e502ba059c691408989ba16b429b84f907f6169c67b82b5011203e410884b681130fec3238087200e4124108861129060aacb334087a00e3c42010c08f031e008444680870dca1b2c044808b011a45644b488f5139a12ac48c408f831e008444686e50d921f7c98a818f0042223437287d90112063c010888d04461b9436487df0cfe1b2c3f8808f10b60e3c87088f4811f063c010888d0dd214b437286cb1391021e010888d011d0086044808722b20084047c18f09621b92043c0210fb6063c37286cb12324d4c4b440218042023c417878d0112088c0c78831027a128c39a891901622472010c08f0fb602241118087011602344868d9506e2242417e86dd004212842e690e928221afc12789a68043063c047808b011a1f6c111836f071e365448486dd06e21a8c38188970ff2224c3a2866f0782238417a8021278a4a9c33885990e4a1cbc09e408f82d61f6c044808f048606d425083fb017106d60b5808f0fb64d4c0da408f8fb64d4c0c7882f0f8e214c044808b011e0c6c18a812b0d5a1abc35182610942179c80183df0e1206e42a5896a836b091c473416b8446) (ReplayFast.packedGroup 6 0x2eb4633836b1505044636a83a902ae02840be846e813306745a0811101aa1cb42fe82f317b6026460e800f2cd200541908a6b09d204cc46d96610a6e36d204cc111033a035401285fd05e62f6c5a08301130a06346e58a6b026617cc6a580990cd60fb4611419d81aa02cc17a819d0fe221e46e590e1071e41a43388697099603549e281fb12022f520cec11101aa06342fe82f3033a07bc01280d5122a1cb436a821883df063408880d5004a17f4179819d0e5a02cc17a86bb0b9a450409f86730cd60ce4028838f21ae2fb20cec0d51b96009405986c5052a06742e68a85116a2fc20cec0d5004a1cb436a819d12c608620cec40f0049044606a872d031a401c0ce93b90bfa035417280b315a60c8439686d50a3e1bd429b80010436044412d8bd5172e2ea47818e6b05ea144c731419dab4603520c6c5fd01aa0094396900724960674059818d001e2e0cb54892b22ea0984275812b08e2410c5ea87cb0f8e21ac3f89325278a308a0c6c0d50e5a401c0c6853703de4ee20ceca37087e158c007819c83df035429b93332d0e5acc0f7418d9bd215943c040a9814602a475f8309074a27dc84e81850e8d035606a818d083208fc0128067021a225c3fc8c23030e2a144cd80b28833009406a818d0832019c224c08f0325106606a818d08321c243608067001e043400a80d3011e223444983fb073e2a0c3a280bd1509106601296b307375a1c8cb83458a7a497a11fc6c1052a223411f418d831a0092102d02d1386174c23d418d831a1734b4581e5a8221b74874808f049e191c4d3964510f906362e683452ad103565ae80d5031a2a1a0c9c64701f103560c9802501aa31d42e6820518d6003c631832109d207943e2839a840b009406a8c750b9a064c1b2819913821064a0882048833309410380250326318c1ed966081ab064c18080d50cd61124196419397e60e240c9917718d5064e20c8c250d8a0354b4287f1133e064a224c5630aca318c0078c6a883327043358025059231d2200cf472d7a355a1fbc6d121c241d48354341827e290450d915714690af6187911a81230e2c033864b03321b84af8829f051e002481d82bd259a19041ad8967078a3fac7c58df700020b2c11491a51b12012c1a040098716024405180a909aa06140c0800887a31b840e043c9815e051a1dad1591376003c11383a68767193c3978f591376003c5508cd3014e487487e432b964a2d0c59a91651b29082641387d105fe08240a2832b0bfe146a029c05317b10ebe1849180873f1c0449f439d8d8243ac08643878a7a34ca1b8c72709921c921b7c3d121b50d465c892f914c50d1665986470db6480a10ad4a504290d0e36e83b1183e1c9a0a1c20302ea210a05dcb65160a30b40a187cf112e1f1c3f880bb17f60d0c6448187116a2a3a05dc3431912274cb43919724be0fec1308c2d030e2a3c1c4924b068a17ec05d90490232080492a8380868b147c37886e900e1050e1a18c8904c204ac4e99687232e497c97b831b20862ee41218bfb23b2492c378814286870d0c0388b65068a2c1207fc66f01fd0a461488f3486872d943968b050686320c0078c7b0e020d446e0434386862c141b7837117f60e241bec3a909b10dc6616820d1f422d921b7cc2d041a2d945828247068643d40508bfb071e57ea1a1c36f084a01c43968c2d19062d945dc82ff1b962a3c103924b17f60e441a187c886df1cbc0078c7b06a21c045b28dc116090d462b19007151d0d0e1238b04862b476488b90e880bb0bfc36692f504860174aca42ab8e0247220cfc38b033d05261d881490b750a1627791728347172c36f83090d7e5a9c8cb824f238d023e2e586df2822061c047410d8dca1ba408680d30d961a8c0d1872f050a3d141c783a9055630ac5fc8b030e1e43843a5826c8557174c89f9177055643a2142c6e9021a1b947c2917d0a3e114492f41a38dca1ba436486cb034614c464141a3821a1ba420c86e901a6077ca96410d8dd2034c37286c90d9619bc1428b65051e1b9436586e901a61b245b2867f12361a843608b352a720e9c4dd800f289a068c11391650ad2043451c42858dd2034c18a828f0cde566437480d3062a19fc9af85d30a3e1b9436586a30d3a1a7c56d904d0cc60a341a183170256141414285008687147c3e587c50f9e215c86884c51f7a468c1ef838f10b6141493884ff1352287218ac66f0dca1b24365959916090b5e8ac8bdc85a314b4abf40219e2a008439b42c180421d9a158c02110290a96010873885273edc52e8fc0850b0ff44d3411584360452126d37d12bd08ae2c183d883cb158c868906102ea2dfc91e41799b82091caaa41419fce0a4a087c9b324c90036109810f01ca278439686d521f2449c0bc800d1201043e0728213186a2c2c17a801516da31e436a84270a5201e40a093cd008e4cd40418e1900362a5c0e781c707160b02006c00d1a110396072810f0cde14dc5a2872d002a109c3879007147608040f284cb01be3c4a0f2cb452276071617a8aba821f19bc00a86c30e5a1b5409e8b5f200e492ca6e8e7d0765039600a872d01ca07148928ffb0a3e043c8778427159a2c2457f8ae9028a13441068400821f19bc361810e838b0d64072866f002a1b0c2ef872d084e2ba40878537266623dc5508d670a6e1b543b489bb2cd20a94512908f15ba))) (q (ReplayFast.packedGroup 6 0x300c19384a681cb00140488022813f001404f8023021a225c3fc888d0f8e010c61a8b0b16da0bd41db838f1d7e300c86f824300ed027e04f82430396001204fc023021a224c3a2888d10a6001404f8b4515760bd433786990bd2132c1ef924e813f59e4011409ba0020432011c005002a008c925872f1876325c2688187193a19bc04d8879035e1a6204dc005030e32745b981fd1621008e0118c9716e6301c74780050086327461d8077048607bc588407781ce12fa021c1870009008e7248005800a0052006c2ad05523cf2002c023001a039403b8c9d013604cc0028ca10b861e745884005801a008c03b8c7f013630ec10089ef084e010c06480d91cca001410280710c7e4f6a021c00d004601dc0218c7f0a52027c04d8c3b13de039421380f31286301c47180ed072213841d38bc681db080409984272086238c3e6838f0ef645dc7a280df02de18fc6b7409f81360394099824306361f343bd800d004630ec1008c7f0a5236ca03bc09b001a008c61d820101ca04cc03b824304660c6a03bc00d084e44ba011c09b01ca04cc021858d04ce14cc0118077040252244e891070dc60424b2c9657058e223444a8303060a1e343e3877b01da05a43cd81e1035642cc0bf4077808616341338c352912090c44d90e907f630dc2e691631871008e29980430b1a099c04d80e50266008c0868cbb111a2254429878d0f8e18cc3bd812f29f6092403b820107a22f7a03bc76102de05a403b819b054a0f8438481b1035a027c0ed8f370ea9066e3ac878310ea06ac0ed817e81cb00345b9853301362d1410080430b1a099c5a28d731575026e512804301ca16340068a9d04ce14cc371888d1476026c04781fd152d039600684271532478c544840b0c8e0d8c7e0409b9476066c04d400d801a010a04dc18d00462f0203ecf3b210e5652021c07d0086026ca6b907917be00540e28c3b01ca30d439686d5168a1b1453788df132219ac11c8c38838b2d1429695b31aee0f6c61a409b80fa026c51d8b5f002a134429081c51021026e021807d013601f400a8a2505ea14bc1a4409b8aca081c04d801509a207fc0f181f51022169417a88450f8e2b7458583db208507d6268852115fe081c2b2899f05ea1fd43fb874510961a5cabd85a083c7327460383db040e253c0d7c2f51621026e07286c50cde081c2b2801509a206bc6038da701361b745e341af80464624086409b8cde081c89d85650e0639d43b9912a80fb30cc021803d152a04f445a8b08808704c402181f5047e026c03e8b2717362efc5e3899f00461fc40f18bc080fb08fc04d8043035e063403e805d027901f6a2988970ff201f44cf8b44835f08fc04d804318762dcc64b899f0fe21f1c0fe81af193908fe2a9804303ea019ca918ca11876325c33580151ba2148463f409b808607d404d8b45187601f45cd409b802a026c47d8bbf178e086610381ff89a214b4829409b802a086417f81ff031a327464b866f040e134489d82eb051e32dc04d807084332dcc09e94dd0d9a1b9410384d1231107fe02e8b10808707d451d8a4f00862a7403ec05d0319010e0fa8a4f144a010c51d8a6f01ca1cb454b90f315320fdc1c783890741010e5378a25149e2a6c03e8a9901ca010c54b41f58dba0ea410c830903ea07fc64b41f5843207d411f813129c508fe1d4823f0496154c14a8ebf1941092e36e83a9061207fe834946d211e0be40c882f30c3e07fa11fc845002a13441d49159047e289410385a50b4214842b4946d18fd08fe43c87f109a20bd49e28699040e19ac54d41f583ea30ea10cc6c1021a22348ac82190496535c14a8c3884331b04086888d22b20e2409e823f192a0cfc10c81fd1439092e0698015021a2254425888d0d82134412587092aee2872125c2950b4a081c54d423f852a325210ccc93011e32420fec24712250676826845283370174527418d863a055c0118a731856461c5a4415782ae17f43708641063a008c0ab86e1033628fc5b1818d033a04ac4ac418d80462d8c2fe86e1004a45ac0c6419b8d9a0c7401180670dca22343ed92f52a36090c0cd8a8d08e6250c5fc419b8dc20c74a8d812b0336067630c848083371b8418e81572a3604ac81885fd004a10840c6c40b06b63f020abc31d0046019c36686e5111a1f6c0ab92f52a36090c0c68aa708e6250c608418d863a019c97a82430d9a008c372888d0fb61f1cb31828d1fee250c1a841578d9a0c7401186e5112e1fe4033815716fa0edc1dd838f1e8a32fa0abc31d00460bd455f403589da331c01a811187120c2436e8b1f2a09035632395688167131c8cd4099853258bc15d402582ae035471780d50166055c0c687310132066c610802502222fbc45a90071505066e01280d502ae1b641ae418d81aa055c04c8b59033600920abc0d50132055c0c68b5882af02640ab819d1841055e0ce815701aa009439687ef0c6e172c678898500b25914a898d1e833b00940fe815701aa067404c82f317dd07f6a8580d483df19bc17a89131b821fc443c81fd0d3106760ce82430132035401287ef016622d46e58a82833b02cc86f87c70fe20e4c06a809918ce0636a85802481cf04ac073417d86de3f520abc0d5004a1b540ab8cf10f5e17dc8798637049631720abc32101aa1cb404c8c21175a319c0ab8b33269e2fba0abc09916b2) (q (ReplayFast.packedGroup 6 0x147c020804d262a0974371888d0fb61f1c05a8029001a014c00283f100ce01441b080b91ff2125c121847104460c8c19581b50175039602680b500821094014800d01ca06347d18b2a80830104076810180520fc427f9275072a1ae499f40ed80824c54038804d04ba014c002800d005202d40a1851f01da2a945e68c8725f213a410487c481db147c0208053000a003401480b50286538c02681090ad60404238892d09961184076859d0882090c8b3884482030b54105820314b1010602680b5005202c43378053245a010401480b5009a0fc408082b706c204520a1c13d148a2cfc0a18b6881eb2aac76e8b812cc2304a072c425031a37845c88bc9176e2cac2918cba816b186425a804f0a6a2994014c3f10052140c278800d00a601161c683c8805302d40228029026e04d43a383f1015e493c1c68168816b011401883f100a63f52022c137026a0fc4029804d015e592c6de849d008a3352055c0b50e1d0036029800d01ca03d41f88a552c96140c81886b909e202ac3f280af2c960e2c0e79483033e0a8c5da40ab87e229541c580ab2b4e07340c0821e81eb0034057800d07e2592c02980f519aa04dc09a804d1b7a1274022c46108a612dc916806721e2011207ac13707e2592c1c58031015e520c15183c305790396006838b07e22dc430c84dd03a604d425280f5057900360298005009a0fc4418800d084a019cb25924b059212a40c6847117920c8c5db405180a2019a05ac7130d7d014623091cd0901003605a800d07e2592c02682c90161003605a8053009a0fc40808f1101625acc98a80512906013c07a8baf06c2395410d8e6b071241040a09169001a2b1a05ac6c30bbe014c1f880e50d86014c1f880b50a0a19bc02040b580a6250c82480b481cb43c402081f324e902c65c08bd3194a322c1b58aaa80a7014c0a2816b0162013403390850a6a0d8472a821b199603920b5c4ed07e2499497683f9026a330c0d441458162014c36d83e707e2499427692ed028a04d44db89e2828b02c402680671fea03960588053262a013403390f1210a14d428f8f9f07e249941b08e55043639ac07282ef01ea49342b4816b1e8503961f88dbd01ca1184708405380a602c61f881d480a742140298461016258dc32040b187e2499407a924d00a601341f89265210a14d423084670c82109c92780670b120d7c2ef804f14f609dc00080b124ce17b405382171caa06f478340b18d661c448c990e880a713b41f8926500a645a40a2846b1cfe02c20a2c4ed07e2499424880b181ea1572029c04d06be3e7c1f8853f1d52019c5638071063212740778dbd08e2014c26580b081db0fc479d84610bf501361f880ed09ba135c26f8427009a3cac29c844b08c20d8c0a28199015e36247db8fc11bee0efc1f14145ac960d8c09382451e2205b4140816f02fa02b40a2803282fb0a0436f8363048a12740be82b91122394c281417da6f238a20b7c2d923c905b610d83631b123c347f183f31c7e05846e688ee809b0fc4b2580ed210a49d40b68a651ebe13fc35c8e05009e015415c829918e20afc3868a7b136a01341b190931b8e0d0a026d27514ca0fc427f86b9267e0adc84286b501da137437d8f65009905b627f86b92bc2592c057838d19aa3f540b4ce0508d904265b48a930be62ffa076c16907e236f48b4840d0a7203b4235864104c202b4927964b0ba20fa408b91971e2204241b186dd0f3105a60b48dbd015a0fc424b964b249e3c44084816d0ba624dc33f904c82db0e5429c9169208e123423580d90986039c0b6850329aa1f920b6c4f906c652dc3078d1e82d336f405380ad07e2592c24b84ed09a6406423f8a4300660d8c0a2d13704e10136af083f1009904be18480af0dba23240be41098d7a146466840f996d204cc54940ed87e2112c4de40e7a1ae0534278850281cb36f424e84632929027e7f380ee8023027c2268010804700945588293097203ca008c023013e0244370806707f647341af85cd004a191c8ce82610022499c7538617011226c2011c0910dc2064c048806701f22eec048802313e9027e048889b0ef24762048c425012230ac0488b9f004a027c61e852d0dc20d8429e8840813f02445cf8b4905fe019c012800f000a30ac2998145013e3114ae38f44813f13a436682090c490246012809f165602443978bb70a4e0f1c44687c7200e492c2f04091813e2cac0128bc90a5a03940488595172103965e48a531c8a086204fc6e100ce1b3404f80e528fa1b8c82f888b051a1f444a5825523720d8445140e5813e51f436686e3112e1fe444687c7031a024476a8b3a813f39240c640698db21be2021c58103163e1a011c325225100564d88024800b00546e58004802b010c00a8023013e019c086888d10ce214c002813f1b8a03945b682430b86097c99740158046027c033810d111a219c4298005002a30d461c8c270d9605b200ac023000a027c033810d112e1fe44498745111a1f1c4298015193619bc07340158046027c002801500ce043444988610cd603b44f08c7900d232640848c9105a20bd4585410993762a840e0822681db19ac0118005013e019c08688970ff2224c3a2888d0f8e214c073c981048603fa072c3d316d9027e0218023013e109404f8b0b1782008ca2988970ff2222c3e8888d0fb61b3461a864b01ca) (ReplayFast.packedGroup 6 0x34b11412d884a04344468853027e4cbc1ef83d30486219c33685c30b8a592c44786c1000a04541d9839f0681045636082ab0279042600d86c1021a223433791591e22222c41385df0dc2001473e839f078200342788a39004a463429384e9148218fc8b5907f08161b742a081951dad02b6360810d111e3c444498745006602b408480050556537c09e811189c20e9a084c4872292126c35c84cb2bb24e9a021c01b090e34dc02190fd014e15f2081c00d0c9103ee2ab800481eb1cbc9aa40efa49a0012076c6cb138d03ae27692ed24ca40c420483df19a203bc2f140b187fe29fa051c33b163901ee6458b8101462aac09980ed21b202c4609807b25a902c607a800501da329429280a321b202c45c08aab02663124100810929de03ac35484ed062e4e1436340f5814603b465280b117022aac0998c49040203d4852884281db2e04051810281632e0405181030161028e07d8c1301da43c405180050e0231249168375194a5394106884d108a322c292897a81f706641768b810146001465294e506ca1c04916807b01f6322a075c6c5225653bc1c781ad02e24dca051c1110146304c62480eb07222f4c36e95f317022834276925700ee51e4241902f006504460518c1318922e0480380770e2213b4a3c919881d72e040518c13189203ac0fd88ab041d03ae6248b810146304c07583b90fe20e3418340eb831e083462440a3a4a2028c38c9006814728341c581891f4e0e645e183830d7a0c4414b89270306161c06e80a305d203ac9a2924e82072aac08181111062304a088c005026659841008c4882131d74878407b98260c04652807b155604cc18b87cd1096079c04d407b9826042482187cd109643c43848ca5141a322c292800d004a14f42688cd50b3a176c14e856b00f60012084c0af071a04ac0068386820716340c741018d8a227207dc56b0a4a55b462440ef8b7e24ea076c28f00124564038831917a60d6c0778b1881d3002422140e58752423c1c486dd0e5a0bcc834946d025a15441d740a58cd61bfc1c48131245a1b7484783a92a0a05c414d80a5000a02f43dc8295113e2234419810d1916440c65240bd87121c3cb538309015e04bc1b780bb87fa0722052c00d0a7a105a01ad6a7006901661c48309049e0a6c135952880a73ed47d885431d9901061e584470869005e39880412326005c0208537224a4e2c0299069296242bc10983c500b202944fa84dd0c850296020821300a652c400783c5205614dc02994b1008244949c58213078a01640078017204a41a485795d1093a190c94985d7288d014e020853700a6093c128885080a7014c00b85850a6e4e2c02092e1077a190c270868680a714dc02987310b71014e29b8017097a01043988b0d0b5604144a88d4d25c207641434017802e14dc020938b00a60f1402c80b329610166398822e80a71cc40ec836915a5005e05280410a6e4e2c36a8731016a01642f892e1078a094c81782351e26014c21380172326030c32140b582a611a401240a5808214dc9c5915121763c4a020c5370082029408381031e250296020841b05f5010636a88af014a0ae402080b50a6e1da205ac00f0b0a08aa020c537014a23a42708041093d029629b80a48153009432191df13f902964578d4d0b06161405480c7014a003c36a83d90ef902a64d680dd01f63c4a052c731013e12540568394813f29442de40418082014e1de802480834ee44dd800f0daa01041d4908f07120bcc8348ffd075d01069dc8427001e1b544dd966b0b060ae41ec80c723224e2c892873100821ed403580530cfe1854390823d06ad014e8348333291d01069c584271c29006600c8cd30b7900a60068025008230a4268809f18562d0c3378ae703fa21e434c82eb005215942b08a6d000a4c8c4748231051500a604f8c2b0cde2d0c123802900a61dc2020c09f18562d0c5738041048e00a4398924b17ba364418090df185e1f1438790d104da029204fcb430d8a00a404f8c2f0cd6061c536872d1326009492581a117ba14dc46f8c28813f2d0c04f8a6d0052377401285cd13160b24a088ae717ba02a47138c28815300a429b968710a1027e6e58028811b11240084029805230c2028d0df2086090c046402980520144615409b801a0092014c0bd0136043444687c7168600a44c5808f062a090c86f8bdd1216522409580e91316044204dc051013630aa028c6e100a1026e00880670dc2373c573836117324c5404f80ba80a32d0c61880291316026c212810d071a22343e38051185e02d431990df02562f7414f80a9232a0aea028cc31084a0434446885300a24fc204dc09b186102f62988c290137392401440538e0604c45ee4051816a2d0a020cc2b048e02ec0208c310b6e0bfc04d8b9880831cc405d8c2b048e010429b80510256141428083df09ce1ad481388990df621645cc87cf21be2f740998a6d07160df2028cc2b048e19bc61587a701750106380804c805329b40288a6d00a6010461485310dd200a444640b5848e2b9a029ca6d18560144337800d004a14ccb5a8b4280a315942b18c29009b003c002404194da01043748893111a1d140148563000a00341fd8669002230bc04780bd0175010628f85331e76069401240298d822d0c02e8133052a2e646bb82d7185d00360068539009a4ee2006c0e50202)))) (q (q (ReplayFast.packedGroup 6 0x174557800f000a158c60b8175027e0c047fa86c5020222b486885691b2a0db40bd8bd880cb004409f8c1706023fd402e8aaf0aca43c4196405d80220d1c09f8065182e0c047fa805d2632061c051405d802231340328c17027e01742458bd880cb023c0c38064811f0624416801111924d3c647818924c200445ec800f22e249342c4871516f20d843d48a9080cb004403d8831002204fc0028ca90ac20d1c36282ab20b605e458e405d8e12061c0088c17027e1b7403d8e491952158400284ed001a278ca9e8243055d0166af98004802713b4002401180ca004c1c691770dc2003429e8013001a01741c6896700b2117400886e106c6407202cc6e10b9a0792009c00d00221b84323805d06a60164009809100ca043444b87f9011e2a34014899f1901023e02e80650dc200440068645021a2234047801300b202448ac88970ff202648b5947d112a212c4498813105e026c8338a9e8137003401280a51d36026c0028c45087a06e2052c025088a3f3c2688f9d202e3f9204dce9b2ca2463c002409997c602fc4cf8a628123019402e86e1002226ec3208afb074e031c0068cd3004a45ac1b1806d15dd023e02e80110dc2023c2e6808c811f01940098b49147e043444b87f913360162046c00d01a90046006801100ba1b8403ec649063d0046047801080cf06744ce40118022077c02e4065801a004202ec07d00ca017402c8e4901a6004c033810d112e1fe44498745063a04f46518c3d13e219ac17a93c52aee438434a81d701e219d433b82c10fd216541d1407d80ca0174033810d112e1fe444687c700b2004c360807d194630f454f93c5052a069c052845680fb019437080d315f6019c36e80590e5e26ec161800d0e1e192403e80db03ee160c66f837080fb003c03e83b313761cbc06e881b05ba0b9c33882e3011a0ae416f9153171a2e82046c2b5008e104a03ec0c9014e138416f40658132019a02ec0670132019c086888d0fb61f1c02c801300ba01945a4807d00a22f8a03ecc470b1a0292032c067021a225c3fc839280bb019c086888d00261b0402e8a73155211142aa829480bb019c08688970ff215944cf8067021a223400986c1052a311a02cc05d00ca0e24370800d00220c240d1805923861b741d48187006a064202ec06500ba1634009800d012245640528b1680cb01940098aed011a01f4570805d001a00942968594811b01740328013145215942c68aed031a081c568810d112a212c006802528fa51ba032c07d00ba023404d800d004a0044086888d112a1f1c4258065143e1594a388ad681370174296809a811b1b84006808c80fb01f40068099002101f60098abe80bb017403e8099801a1b841fd9469198a0094047916b0c8e0d8c149407d80fa004c5148abf00ba043444687c70132596c5704099802620c4589407d871a45dc00981871625019686f824300f90176032801300ce192c47e805d0626004202ec065027a0174567406580262c4c568801315da39240ab4045a4ca0012021c8bb0d7d00c601888e8802710941e880128063492c1c4877d05363354011924f19ee041c24c402387d602ea009c023001a00940218425021a222c413888d10ce1f1c4298031008a1c241f089810486092400985c3265e0f7c2e2809924ca043ca2d80d3025611c418b86a3060a0b3c03080650a36259204cc013084a0434446804310a64cbc1ef80310f8e168a009c425021a22343e380430026410c0958853008a1c2401886dd01d5004e0188425021a22343e387db0086008c0228709130202640068a670aca003c009409980a20262022c0450046034c5fe95b2808b0114212810d111a003401285270062010c4298705281a1b7409580ea808b003401285272b6500c6018802304d100c60218425021a22343e3803121be091c3ed8051000a008c429888b0e1215842b1804501da178c1ef964b084a043444680430fb61f1c02880230a0e2a2c1d98a8e808b00142b185c3145900c60218045048e1094086888d004600c4602810915c619b40664109800a158c50f40cd873a1092022c0430046034c602811d2b6500c61c680af006240c40a39483005a0f7c41f824326b100c6057838d10a604ac3198243107e00c4a4183df265e0262011c42522b2177c0218023084a0434446824326b20f7c0848feb0c6604ac02280cc821304bc83d9326819b0014212810d111a010c01182430f8e437c06640238396109400680250086043444688530bbe1b843248afb1e220d8c03680231e960f7c1fe824717123ef48328fcb0d3e1ab427b9657231a28aa066c043084a043444686c10cde07f41cf8a1e815b06040c280af071a4c8c23681248133091c5714043884a043444785df025a0264021866f15f6045400286dd025e121c337810d111a214c8ac80ad09ea34ec0754043825a1094086888d10a6177c33791770086090c97082b50bd20f7c088849e808745dc1c480990e1a19bc0968425021a223436080cd0086413414e830b0bb60904097867105120954002834b073e2902021c66f1e2202b400d830d021213d40218487198249748c68299241e0e5c36e8d0f0cc904be14e8476813304b4212810d111a214c2ef838d015e072c3378243090a17a42df83df0132493c45991e500aa4432096c425021a2234429813f265e0f7c09686e1001e) (q (ReplayFast.packedGroup 6 0x13f403680f7273e1c3436b86fb0a6e18ec00286b92aea3b6c27b806b0c3603948198058800b18dc2818409004a11540024025805a290c0a740058e1a1b5c37d936f071a3c4429b821b0c6e2bec1c4863b0066042c09090350c221e940888001004a054485b80d921f240cc0028f3f1e7a035c71f8510804b14dc10d86370c761b5c2fe831d069e009401d83f31c7e091c0aa403b9a723c3c7818ef103060a44266864d091e3c12012d1e104363f8c76f8d391e1e3c0c01d822500f20b4c01080251605044631d86d70c6e2bec2e9904d06ee484c8468930821f333c8fc409f892a027a082c0d7103a060c074cfbf1d9e150c7dc40e581ca35f40c18fae81cb062c0be8d7e81bb070400b80e4817b1aec35b862d098e3e02057ced91fe2150c7f640ad9d463f140af815d1b06432c7834095812a338c0b78df8812b06240bf8ce4811b05e451340739e4e3c8c2a18ec280b33ecc6c181851f7500c636e887c8047025c0a94009804657bc14d86dd0012192c05e40238012192c01183ab015e401c389803102220dec1bc932306de449c8f2808c80630e2c05781cd105a45dc01183ad075601649758031026a03748278072811b002c24d4059905a0e2c8bb93568047023401182a721f600c2011c08d11d201641c59177052e43ec004864b0046025410e81ed0192188a04ac0e90799008e474838b22ee401c14d90fb105a317c0568095004654f2074c38b22ee401c14d829721f6041407480ad00461262074c38b07021adc3958cf5001a40ca02cc29b052e43ec1c58111070220b426d831100e6087402c408da6460e2c8bb837f0d6e1af41c18111030202340c380e906b6456c6b18e41201e4904b18867b273d03a606d82dd0c461caa004c1870716066401a828f01d2456414f80090282190481d835b00023e2c6fb82cb045246948af8d8880b30164002810f08b1035e06b8fc2823304648db4173809a13a438082ff25ee1b4c3e287d123761cf483680710b86445401a415b88023d5c0c18f5282ab01e46a741299b6235ec698411d9e523c840c18d4681e33a8c0aa8f0681af3f1c2a18ed081771cb4a3695870226035c31140a380261402045c08b07ca3b040ad8dae80cf07b431140658976188a02ec01301f500fe3418129023a5a9200ec01d014a003c033803f00ca4b743f8813d0176081c02e403f803a0294381800f00ca019c078872f009a05d405d80d309d21c2c45687e30ad2365405186dd02e626ec01f838f19a62632012c4050049062e2148024831310bc0124185885a00920c1c431004905fe219802482fb10dc012417b8872009203cc079004905e6268802482e310ac012416f887600920b6c529004905ae205802482d3148401241578a7e1f5a002c5590009054e2ae80048297157c0024131890e0012094c489000904762c3800482230624002410f89e60012056c093015900c60068030821b18ec21a41078bb20f72055c72d04c5029e00b8d58811b0e2c094403f81ae00fa00ec38922ee0074046405da78a0172046c005071245dc09e8561011a00d400680d3004a13a42b5852109a221dc2ce894d2a8a01c4423847102e21b6c414908f01461b4c28b8403014e0fec1428106814f0e248bb813d001a0094268808d01a614842b0856b0b3a211442984e9129a11c401a8067002248b409885e5265d0236078875d000a1c04147807107120b24008922d22ee250c09e82430ac20a82033c0671b8a19bc00885cd0cfe0232033c0bb1b8a03c43378011059202942e69411014e44b4033811d021a20d43f18d9501461b74055410d9b8a03c433780110592029c896899d08e2047400287090a9613a406940a780ca19bc0c38010801f003c0028563014e04248bb400f801e029a083c89b0b965acc4e580abac0a0982053c00d020e13b405383450021029e0a58071021e041c384801d021a3f4c088401d814e13b4519924b0712054c00e802d061e0a6c6908415015608d4685414b820e055c0a5810c82af029c36d84ed24960e240a9830f29cd029e00684832d1a0fac92b80a7202a3e5a0a9c00d2c460ff410a87191a21052e083810f0602159c01a86db0222052c44d8d710021052e00684ed1da604ba0a3c6d91e561bda07ed169010a4cd407e80c50e75051678186f51e39050e0a58024826304f406980650176148433e412fa05e1152096c30105fe026a094c31107090496094874680f715841ef962300090046008807a81f3004407c411d802211d208ac0111ca901c6008807082230044517410f80225342086c0111b3504260088a78820f0044a714101802243c2078c011126903b60088bbc81d700445ff40d58022321a069c01116d103360088be4817f004462140bb80222d3a052c011167d028e0088b30813700445ca4099802225fa048c01114d1023e0088b0680cb0044522405d80222b12028c837113a416c8688050806b00446268011027e0174557808f195200d403d8b1d133e07f43f8403580ca02441d4830905f2017436e81a303f2019401a8091802204fc5ec805d155e023c654836b191d023e397924b00cb004450c8065012232a40478243062644ba048c05d00ca1634006853d0341023e0088c17027e437c3e2906100ba2abc007800502ea0bf40cb88710ad205ea032c01100ca32a4008800f000a323c27490f10022) (ReplayFast.packedGroup 6 0x561c0044099a962002204ad4cb00110246a368008811f4e2c004407ba6660022037d069001101a637b800880cf1cb400440638dda0022030c6d90011017e29c800880b718dc004404b8c7a0022023c6f10011010600480410a724e2c00480410a72141422f8cfd0a0213c472c80471c42057c8f48e0a808f002402085390a0a117c67e81671cb101060048e5d00c6011c0208e4f02fe5b3467e4041808e426c0048e5d0082011e0048e5d00c6392c0bd8cfd0106002402f8e3b1cba018c725817b19fa011c00181711c9e016c718801f009638ac8f7895680bf00247258e5d00c605ec67e81711c9e222400f9127083901667378f2502b205747104039a24a0022016d6cd004b4144004402180c2008401c81d1015a009481684fd00b100960048021007201840e880ad0a6e00b47838021007201840e880ad04364d5c27c80250366019c0a94039801200b478381e900c2360c9b791091c8605947e28537043600de1c69524805b00840308d8302ce05844838fc51c8613f408b8015221e40b49b780d701dd008600480611b060084783816700dd0086004808f03d201846c1936f2212053472181651f8a14ec10d942123fe3e3c0108fbb089e3f22010c00900c2360c72181651f8a14ec01c803700421f0c03440218012042c01680611b0600dc18e805f0c7618f403d82751fd60efc00094db1e920b141128020811f00240308d831d46057c037c5391f8901860308f0700de3f140ae81631d464394721406f801214e4030933501060214721801b018a05340784061801201849e6806f0a76023a037c009279a447c8b4821b28423af478f91dd03d601a431d817680c3447c84c93cd1c863a8c0ac8fc508ce3f2201bc06f00c23c1c04880991be650848ff8f8f012a00da04cc21b037e070c6b081d080c301bc0b0890721c6390a01bc03722da3a8a01bc21b006e0384037813b03a206cc0308ed0812b01bca6d8283217e3d22030d1ff1f1e076c10d819926ae01845808ac905e202743aa877f056209bc2b680671f8d02460048537011f00247e291e7011e390c8718ea302ba057c6c1911f1e0d023e0b1816502b23c1c6c190991d45022e004851f02861bd40a28a77030a3c02007d1a9001d022629b800880ff426c6934079ac9a4cd402240178012005c09e872d00f2086c03f90932a76159436a817910da09fc424838f0e8a1c94338867f196204fa03fc00d0012005c09e953b0012005c09e820102f2204417a8ab900fe2b0203cc009002e04f410d820300f200245a58029002e04f4292821b001a01fe0048ad302d601fa03cc0090052005c09e852504061cb48498179156a01e453b841f14ad01fe0a28f2080fb3754709403f807e548203dc0090a3e116c23095f880ef1f4c00440759e9a3d5c0c58f5280e30144036c06b1fb901460288d9903163682035cfe5030a36a2029c1290e0e05f4057405182fa060c7eb40238046014a026caeb187a373461f403580121b5c31b8c5d19e1008e40e818501d1007600b80098012008c00e800d0735008eb598008803b0024189872f07f65a1c1309469232e464c92f80892c6d00460498022801f40b402e40098022003402680710b820024381801d02d6034c028866f001e4a6c01a871f0e8a18040c58692803b0134006863f22d60074803872f00d62c847f4406b801a14f200ec011009a01c4361800f003a01ac03f808e80d7002400886c3003a003c02680710d9e00d618087030b821b0c337806d23090026006804d22d618fc038800901d605ac66c86cf002219bc05280cd0b821b0c7e08075048600d4303885d10c6217c42987c7109a1fe443d80ff001d00d606686710ce600d4826806b0e5e45dc803810906c2003c10095b901e901ae0758099019a0034035853d19a901d6006804d00e20024075816b0c7e45ac66c86cf002219bc05280990b823d8c75093ab0f3e19cc007812d025600d43f683b50a7901b641b8373200901360048011009a19bc075870301a601440078785011d0146337800d01a600a4361807700a2401c121872f0e6601ec06a404d8db60034026806d00fa00d2036d0070e5e0024008864b0dfe170c03a806d0ac2047a036c13d00da00f203ac009002604bc4f1406d8dfe170c08f864b06023e0c121807713c602fc2b0801280d7003c01e807502f201b2026c00f0012003400886c302da040c18f8101003a01343619177021204cc96a817301320ecc04d404d822a086c29e8f2c80130034035807d00d60024006801100e218fc8f185c1009a034c07c8a310f3d0136006816b0d9e05b47f48fc10a7a0d84397804d07524d54a5084e90ce215a4303882b0a2d01ae01a86ff020200240078363024e01ac07680d301f25572035c363001200340b688310a7a01aa028c70300a101d601e8207012101b60b48eb280d7086c08a8f0880770dc4311402589f206cc06b80fa803356bc3d240058c6e18ec36b8e17206a184435f87a50e1a0e241c687d50b7e115400286f50a024cd408b835901ee0d5c17080190572125404f84650116093471f868f1dd600940bf8f1a80330d6418e863b266a04ac37a838d0e1a0f7c31b85fd056643e416d91e500320ca401d8e3f00ea009413287a10eae21d404a8de6807701e401283f306aa3f8a012ca771a82062469e40058dae18ec3ea870d0df6))) (q (ReplayFast.packedGroup 6 0x1c047806700c20ccc03784ad05ce18545a890950226007c27d802581720086006807a803f00040308007011e0ccc03784ad212a024400f80a51b56185403382e7022608ec11b80a30a0a009c05786670926071a00fc001000e023c199806f0c2a019c03082e7022612b411d823716a229ec0518505004e43e415c84930ccd002e000806700c20cd46ae8026800f000400f800b2342001c87b801d00ce017c27b80210022003c0128d6505d647fc03b900711e60fcc0ad824707f63f8a010c001001613f427b805f003e468400390f700c2008404d806f004e464405b90f91ac90086000801d06660cd46b291ff13f1007e000800b00c213dc09780b114fe032c008832f004d002e02f800a802b03bc720400b8002001c87b801d00c2002c00a80e5202e40cc073801f008a009c1998e34803f000400e8221202e039400390f700ce018427c801f2d8e4d6c1e79241200e467c02d80470c5605ac477401f8002018413d80950049005600a800b8002007400390f700ce01848b493cd01e208b403c80852d7a113401080c5004e0ccc13e83f300ea091cb1b8fe2800f000487b801d00ce00b402f8007005645a49e680f1010a4cd40418021018a032400d801f1c7e46dc311800b00fa0234039402b805e017c015801591420052015c001005e001c016805f21ee007403080e52066368c032802700560cbc19988ff011618c471f86b9008500be00084fd2342001c87b8061005e009c19a806b13f100be0338061015e35744fc40078002017c87b801d00f2001c01784fd00d227e2017c001005e0cbc02f807921ee0074018805100da039404580cd1c7d00c6022801300f2018403f88ff00a500be0008007005a004c02f807921ee019c04d802f017601bc04d801d004a0144036891f04421a2a017c00100de026c009805f00f243dc00e84fd001e009448f868b284227e2003c0010026017c03c90f7003a019c030936f1aba054c07390d7000e123c249870f01be04740e38e3e805b000487b801d00ce018402f870f063e336c96b916b020e00b427b84fd07fa0094668803101da00bc0378357004e19649b78152805f000487b838f066a07c409281b70435009e00e8067004d00b6000805f21ee0c7c083802d22d6007496b806719b6018405480e5206600d404580e700ca38fc4fc809109f204dc09a9143066d00b600090f700c247347bd968b016100960008333016e01ba011c359000100660b58c68802b000405a90f700e1000601c805f004a000401c801500324324011402b813212f405f402780760242011c01507d6005401c800109ee006405e8a43004a008c0198cd10009008e1fe80148033005400e8039012600ac04b80c1019e139427b809f005a107401f4015804a00040308019002a028404881dd00dd006601c80930056025c067809f0102017420e8022802b00041d88027029a01540668f11002a02f44e590e8802b0074069802f002a00041d8802500321af40098ac300ca0262017c02522d603a4277801980ce02b400083b1004e0534012801d00c20064017801f01d2043c343926901b500be00080271486019c0438032804f0004013801b005e13c401880552356140a02ac02500020bdc1a68000808f00a4736869a807f04140a54001814e000201ac067026200fa010d1a101f9000606680d3004200e4044821b00be000406380c904f2108c01a84fd01b2005404590171c7e3cf47c880550bda018c93340358112086c9cf40018042022410d939f0072086c02f825709fa034421080150116405c27284bd000238fa010c0390112086c02f8047006a034c9cf825709fa224406c93df224e3cf471f808b004234e206dc0d3043603249cf80d981a600e410d805f04ae13f4448841d002a022c80b8f3d1c7d034e66d803881a300e402f8a7b09fa09cc06380db01e6139400a404781c200e4023924b01a5016e2e5805b2ad102f632180248113022401c4021a33e05f4010400191de000407180d10c063e3203fd02d235e03ea035c01d00d3019c803821a80830104010800d0422019c0358359017a01a403f805709f6290c06c86110c16046c84f926681b30084020800d00d60d641088067017a01a403f84fb2366290c02b95e101b218348c880cf126d036605e802100820034108806b06b2019c03f84fb1486015c03494470d760364002813881b322a44bb407f8042084403f8068817b0084006835900824cd4108806b21ee13f427c806d00a6019c04a80bd0177401c0794053a05a4a2c2c886bf234e033c06c805d12ee0464029409586621882035c00d008201ac04a9335017502560208021001a084400e806700d601a4004c64300d213ec1ac80570bd60fbc38786bf24ce06ec1858cd1065e2cbc0a9968b001101ae0108041001a43dc03591af084249bc99a802f07ae0f2c1ea83590846025402e80d902ae014a035c021266a43dc03584fd1fb901fe99a80b509fe01fc27780e8817701fc05a400981760022002c005001103c60a3800881df106c00440ed82920022050c0a1001103ae117800881d3043400440e588220022055c0ab00110386ad1800881af048c00440d58b760022061c0c30011034e4758008819b372c00440bfa1560022057cb0d001102b63918008814f43bc00440a5814e002204fd6ad00110276a8780088137) (q (ReplayFast.packedGroup 4 0xcd4003801d043600142038015011e09648b496cd01ba0034099800300820044100800e802700040048335000e007410d8005080e0b34047400f8266010400183f50d22003c10180119c4638743fe8e1e801f00f4026836725a900360008009066a001c00e821b000a101c00a808f04b245a4b66832f01ba007c05583f5001e0c040068a71144229d4014852527821114025844d00310036003808f003a086c002840704b20bd471f8a2700b200340bc400f943e0bd452d40098012003c0488005003e001c8878e570a01003e000801f00c20c3419e83568013001400f800700c21aec1ab800b01450016066825714f600740048007003e023c0338061000a04e488c80570092013c48186b90d7a004c06b834301aa00ac4078099016602d48f882b8800b095c53d8009000e023c030801b061a13c4b0283950bd600142ee4009800e007c0478009002613fc008800d0c86003c4fa4011800e023c009806109fe00442f583ff1e8100260008009000e023c00e806700c2009c01084ef09f600ac04e8025200e1bba012c00700ce0092015c62300ca03ac064911d016900860008007011e01840048027065e007c5ad84ff0d7e17ac0038067004100260008007003e023c00e806700c2032c6ae83b101da01bc72b89b50cfe002427f401f8002) (ReplayFast.packedGroup 2 0x8c00180af003a4d5c03380011eb226b4002800701861402000c0dd00020014003801d0146140427880090762055c01b4003800a001c04780a30a0a002cb668406800300040028007011e007410d8009066a101cb66916904b2005400983f50006005c50d82f51469000e00080130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40493 : (runProg 6 (evenMask 217) (s40493,get4 s40493 0) p40493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h96 h102 h106 h107 h110 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u102 (R u86 Z2818 86) 102) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u12 Z770 12),Z4668,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1758 106),Z5559,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2630,Z7040,Z2630,Z2630⟩⟩,⟨⟨(R Z190 u84 84),Z3832,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z976,Z4996,Z976,Z976⟩,⟨(R u102 Z1900 102),(R Z5796 u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2863,(R Z7213 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z367 71),(R Z4172 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R (R Z5158 u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6745,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7445 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z628,(R Z4422 u96 96),Z628,Z628⟩,⟨(R Z1496 u125 125),(R Z5406 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2431,(R Z6842 u28 28),Z2431,Z2431⟩,⟨Z3443,Z7623,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4908 u84 84) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1815 u107 107),(R Z5593 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2655,Z7077,Z2655,Z2655⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3875,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1064,Z5037,Z1064,Z1064⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z7250 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4288 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5314 u90 90) u96 96),Z1358,Z1358⟩,⟨Z2247,(R Z6762 u52 52),Z2247,Z2247⟩,⟨(R u127 Z3257 127),(R Z7472 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z657,(R Z4455 u96 96),Z657,Z657⟩,⟨(R Z1578 u63 63),(R Z5438 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2478 u64 64),(R Z6867 u52 52),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3500,Z7724,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R Z4947 u90 90),Z859,Z859⟩,⟨(R Z1844 u52 52),(R Z5634 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7130 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4059 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5083 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z6173,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7289,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4335 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1379,(R (R Z5340 u90 90) u96 96),Z1379,Z1379⟩,⟨Z2299,Z6788,Z2299,Z2299⟩,⟨Z3328,Z7516,Z3328,Z3328⟩⟩,⟨⟨Z690,Z4508,Z690,Z690⟩,⟨(R u1 Z1666 1),Z5482,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6890,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,(R (R Z7752 u28 28) u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z4972,Z938,Z938⟩,⟨Z1861,Z5683,Z1861,Z1861⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7168 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4127 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5109 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2071 102),Z6718,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3071,Z7407,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z557 12),Z4375,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5383 u90 90) u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 Z2351 62),Z6814,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z7583,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),Z4628,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1715,(R Z5514 u96 96),Z1715,Z1715⟩,⟨Z2570,(R Z6930 u52 52),Z2570,Z2570⟩,⟨Z3595,(R Z7815 u52 52),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u12 Z775 12),Z4686,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1771,Z5566,Z1771,Z1771⟩,⟨(R Z2635 u52 52),Z7046,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5021 u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1911,(R Z5802 u107 107),Z1911,Z1911⟩,⟨(R u127 Z2869 127),Z7223,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z386,(R Z4255 u90 90),Z386,Z386⟩,⟨(R u121 Z1274 121),(R Z5165 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z6749,Z2196,Z2196⟩,⟨(R u62 Z3191 62),(R Z7449 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z635,(R (R Z4435 u96 96) u107 107),Z635,Z635⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z5418 u96 96),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R u127 Z2443 127),(R (R Z6846 u28 28) u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3449,(R Z7632 u52 52),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4915 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R (R Z5618 u96 96) u107 107),Z1819,Z1819⟩,⟨Z2659,Z7088,Z2659,Z2659⟩⟩,⟨⟨(R u86 Z290 86),Z3879,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1105 86),Z5043,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u7 Z1987 7),Z5848,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z436,(R Z4297 u90 90),Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5320 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2251 12),Z6768,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7481 u52 52),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z670,(R Z4480 u107 107),Z670,Z670⟩,⟨(R u127 Z1592 127),Z5447,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2487,(R Z6876 u52 52),Z2487,Z2487⟩,⟨Z3506,(R Z7734 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z884,(R Z4953 u96 96),Z884,Z884⟩,⟨Z1848,(R Z5641 u96 96),Z1848,Z1848⟩,⟨(R (R Z2718 u84 84) u120 120),Z7145,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4075,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5089 u84 84) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z6309 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7322 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z531,Z4343,Z531,Z531⟩,⟨Z1386,(R (R Z5346 u90 90) u96 96),Z1386,Z1386⟩,⟨Z2319,Z6792,Z2319,Z2319⟩,⟨Z3339,(R Z7526 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z701 u110 110),(R Z4595 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1677 1),Z5488,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2524 57),Z6894,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3566,(R (R Z7761 u28 28) u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z4977,Z943,Z943⟩,⟨Z1866,Z5689,Z1866,Z1866⟩,⟨(R Z2771 u125 125),Z7191,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4138 u84 84) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5119 u84 84) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z6731,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7416,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4387 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1461,(R (R Z5388 u90 90) u107 107),Z1461,Z1461⟩,⟨Z2401,(R Z6819 u28 28),Z2401,Z2401⟩,⟨Z3388,(R Z7588 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),Z4641,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1740 106),Z5524,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2586 u52 52),(R Z6944 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3610,(R Z7828 u52 52),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3654,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z782,Z4702,Z782,Z782⟩,⟨Z1787,Z5572,Z1787,Z1787⟩,⟨Z2644,(R Z7051 u52 52),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u22 22),(R Z5025 u107 107),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z1954 102),Z5817,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u56 Z2894 56),Z7240,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4263 u90 90) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5170 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2206,Z6753,Z2206,Z2206⟩,⟨(R u127 Z3243 127),(R Z7459 u52 52),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z646,(R Z4440 u96 96),Z646,Z646⟩,⟨Z1554,Z5425,Z1554,Z1554⟩,⟨Z2461,Z6856,Z2461,Z2461⟩,⟨Z3456,(R (R Z7695 u28 28) u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z4937 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R (R Z5623 u96 96) u107 107),Z1825,Z1825⟩,⟨Z2663,Z7102,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z304 7),Z3915,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u86 Z1113 86),(R (R Z5073 u84 84) u90 90),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u7 Z1995 7),Z5957,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z7268,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u12 Z451 12),(R Z4306 u90 90),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1369,(R Z5325 u90 90),Z1369,Z1369⟩,⟨(R u12 Z2261 12),(R Z6777 u52 52),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3302 126),(R Z7491 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z678 u30 30),Z4486,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u127 Z1598 127),Z5452,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2499,(R Z6881 u52 52),Z2499,Z2499⟩,⟨Z3512,(R Z7742 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z909 86),Z4959,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1853,(R Z5673 u107 107),Z1853,Z1853⟩,⟨Z2740,Z7154,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z327 71),Z4094,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5096 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),(R Z6443 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3033 57),(R Z7357 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4356,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1390,(R (R Z5354 u90 90) u107 107),Z1390,Z1390⟩,⟨Z2334,Z6800,Z2334,Z2334⟩,⟨Z3353,Z7548,Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4603 u107 107),Z705,Z705⟩,⟨(R u65 Z1695 65),Z5495,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6898,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z7787,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3823,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z961,(R Z4984 u96 96),Z961,Z961⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨Z2825,Z7198,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R Z4144 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1191 56),(R (R Z5129 u84 84) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6737,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3114,(R Z7424 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z599,Z4395,Z599,Z599⟩,⟨(R Z1472 u30 30),(R Z5393 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2408,Z6833,Z2408,Z2408⟩,⟨Z3427,(R Z7592 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),Z4649,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5528,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2602,(R Z6994 u28 28),Z2602,Z2602⟩,⟨Z3615,(R Z7846 u52 52),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z806 u76 76),Z4716,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1794,(R (R Z5589 u96 96) u107 107),Z1794,Z1794⟩,⟨Z2648,Z7071,Z2648,Z2648⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u86 Z1053 86),Z5031,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5823,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7246 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4279 u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R Z5181 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2212,Z6758,Z2212,Z2212⟩,⟨(R u127 Z3247 127),(R Z7466 u52 52),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z652,(R Z4447 u96 96),Z652,Z652⟩,⟨Z1559,(R (R Z5434 u96 96) u107 107),Z1559,Z1559⟩,⟨Z2469,(R Z6861 u52 52),Z2469,Z2469⟩,⟨Z3489,Z7713,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R (R Z4943 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R Z5628 u96 96),Z1833,Z1833⟩,⟨Z2695,Z7121,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z314 7),Z3955,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u86 Z1125 86) u118 118),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u71 Z2010 71),Z5969,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R Z7276 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4319 u96 96),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1375,(R Z5333 u90 90),Z1375,Z1375⟩,⟨(R u106 Z2282 106),(R Z6783 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3321,Z7498,Z3321,Z3321⟩⟩,⟨⟨Z683,Z4499,Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5476 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u110 110),Z6886,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3521,(R Z7748 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z921,Z4964,Z921,Z921⟩,⟨Z1857,(R Z5678 u107 107),Z1857,Z1857⟩,⟨Z2757,Z7163,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),Z4107,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5103 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2058 102),(R Z6647 u52 52),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3048 121),(R Z7390 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4370 u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5358 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6807,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3375,(R Z7566 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),(R Z4615 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5504,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),(R Z6907 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,(R Z7806 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3827,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z968 u84 84),(R Z4989 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1895 u38 38),(R Z5790 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2837,Z7202,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z363 71),(R Z4162 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u22 22),(R Z5133 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u106 Z2166 106),Z6741,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3119 u122 122),Z7439,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z620,Z4407,Z620,Z620⟩,⟨Z1485,(R Z5399 u90 90),Z1485,Z1485⟩,⟨(R Z2426 u63 63),(R Z6837 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3434,(R Z7596 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z751 71),Z4658,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1753 106),(R Z5553 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7017,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u12 Z771 12),Z4675,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1765,Z5560,Z1765,Z1765⟩,⟨Z2632,Z7042,Z2632,Z2632⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3833,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z982,Z4997,Z982,Z982⟩,⟨(R u102 Z1902 102),(R Z5797 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 Z2865 127),Z7216,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4176 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R (R Z5159 u84 84) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6746 u52 52),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z629,(R Z4423 u96 96),Z629,Z629⟩,⟨(R Z1497 u125 125),(R Z5408 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2435 127),(R Z6843 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3445,(R Z7625 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4909 u84 84),Z811,Z811⟩,⟨(R Z1816 u107 107),(R Z5594 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2656,Z7078,Z2656,Z2656⟩⟩,⟨⟨(R u86 Z287 86),Z3876,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1067,Z5038,Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z5839,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z7252 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4291 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R Z5315 u90 90),Z1361,Z1361⟩,⟨Z2248,Z6763,Z2248,Z2248⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7474,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z659,(R Z4462 u96 96),Z659,Z659⟩,⟨(R Z1579 u63 63),(R Z5439 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2479 u64 64),(R Z6872 u52 52),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3501,(R Z7725 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z4948 u90 90),Z864,Z864⟩,⟨Z1845,(R Z5636 u96 96),Z1845,Z1845⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7132 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4067,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5084 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z6195 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7302,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4336 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1381,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1381,Z1381⟩,⟨Z2310,Z6789,Z2310,Z2310⟩,⟨Z3333,Z7518,Z3333,Z3333⟩⟩,⟨⟨Z692,(R Z4590 u107 107),Z692,Z692⟩,⟨(R u1 Z1672 1),Z5483,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R Z6891 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z7754 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z4973,Z940,Z940⟩,⟨Z1862,Z5685,Z1862,Z1862⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7170 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4130 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z5111 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,Z6724,Z2074,Z2074⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7409 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),Z4376,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5384 u90 90) u107 107),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2358 62),Z6815,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,Z7584,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),Z4631,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5515 u96 96),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2581 u52 52),Z6935,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3596,Z7823,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u12 Z776 12),Z4687,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1773,Z5567,Z1773,Z1773⟩,⟨Z2640,Z7048,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5022 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1914,(R Z5805 u107 107),Z1914,Z1914⟩,⟨(R Z2874 u120 120),Z7224,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z387,(R Z4258 u90 90),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5166 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6750,Z2198,Z2198⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7450 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z638,(R (R Z4436 u96 96) u107 107),Z638,Z638⟩,⟨(R u126 Z1536 126),(R Z5422 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u107 107),(R Z6847 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3451,(R (R Z7650 u28 28) u52 52),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z4916 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,(R (R Z5619 u96 96) u107 107),Z1820,Z1820⟩,⟨Z2660,Z7090,Z2660,Z2660⟩⟩,⟨⟨(R u102 Z291 102),Z3881,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u86 Z1107 86),Z5045,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u7 Z1990 7),Z5855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7256 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R Z4298 u90 90),Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z5321 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2252 12),(R Z6769 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7483,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z673 u30 30),Z4481,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u127 Z1594 127),Z5448,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2489,Z6878,Z2489,Z2489⟩,⟨Z3508,(R Z7738 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u22 22),Z4954,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1849,(R Z5645 u96 96),Z1849,Z1849⟩,⟨Z2719,Z7147,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z324 71),Z4076,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5090 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z6311 u28 28),Z2030,Z2030⟩,⟨(R u57 Z3021 57),(R Z7333 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4350,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1387,(R (R Z5347 u90 90) u96 96),Z1387,Z1387⟩,⟨Z2320,Z6793,Z2320,Z2320⟩,⟨Z3341,(R (R Z7529 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z702 u110 110),(R Z4598 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6895,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R (R Z7764 u28 28) u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R Z4979 u96 96),Z954,Z954⟩,⟨Z1867,Z5691,Z1867,Z1867⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7192 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4141 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R Z5120 u84 84) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6733,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3102,Z7419,Z3102,Z3102⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4391,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1469 u30 30),(R Z5390 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2402,(R Z6829 u28 28),Z2402,Z2402⟩,⟨Z3390,(R Z7589 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),Z4642,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5525,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2589,(R Z6961 u28 28),Z2589,Z2589⟩,⟨Z3611,(R Z7830 u52 52),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z788,Z4703,Z788,Z788⟩,⟨Z1788,Z5575,Z1788,Z1788⟩,⟨Z2645,(R Z7066 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u22 22),(R Z5027 u107 107),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R u102 Z1957 102),Z5818,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7241,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4266 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1282 u90 90),(R Z5172 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2207,(R Z6754 u28 28),Z2207,Z2207⟩,⟨(R u127 Z3244 127),Z7461,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z647,(R Z4442 u96 96),Z647,Z647⟩,⟨Z1555,Z5427,Z1555,Z1555⟩,⟨Z2463,Z6858,Z2463,Z2463⟩,⟨Z3458,(R Z7696 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z4938 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z5625 u96 96),Z1827,Z1827⟩,⟨Z2664,Z7103,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z306 7),Z3919,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u86 Z1116 86),(R (R Z5074 u84 84) u90 90),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u7 Z1996 7),Z5959,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7270 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4307 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1372,(R Z5328 u90 90),Z1372,Z1372⟩,⟨(R u12 Z2262 12),Z6779,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3317,Z7494,Z3317,Z3317⟩⟩,⟨⟨Z679,Z4490,Z679,Z679⟩,⟨(R Z1600 u96 96),(R Z5473 u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2500,(R Z6883 u52 52),Z2500,Z2500⟩,⟨Z3515,(R Z7743 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4960,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1854,(R Z5674 u107 107),Z1854,Z1854⟩,⟨Z2741,Z7155,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z328 71),Z4095,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5098 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2049 56),(R Z6527 u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z3034 57),(R (R Z7360 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4362,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,(R Z5355 u90 90),Z1391,Z1391⟩,⟨Z2336,Z6802,Z2336,Z2336⟩,⟨Z3357,(R Z7550 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R Z4604 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5497,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),(R Z6899 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3574,Z7798,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3824,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z964 u84 84),(R Z4985 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,Z5700,Z1885,Z1885⟩,⟨(R u56 Z2826 56),Z7199,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4154 u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1199,(R Z5130 u84 84),Z1199,Z1199⟩,⟨(R u121 Z2126 121),(R Z6738 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3115,(R Z7434 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z603,Z4396,Z603,Z603⟩,⟨Z1476,(R Z5395 u90 90),Z1476,Z1476⟩,⟨Z2412,Z6834,Z2412,Z2412⟩,⟨Z3428,(R Z7593 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),Z4650,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1750 102),Z5530,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6996 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z4905 u84 84) u90 90),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1797,(R Z5590 u96 96),Z1797,Z1797⟩,⟨Z2649,(R Z7072 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R Z268 u22 22),Z3868,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1054 86),Z5032,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5824,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u57 Z2934 57),Z7247,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4280 u90 90) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5185 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2213,Z6759,Z2213,Z2213⟩,⟨(R u127 Z3254 127),Z7469,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z653,(R Z4450 u96 96),Z653,Z653⟩,⟨Z1565,(R Z5435 u96 96),Z1565,Z1565⟩,⟨Z2472,Z6864,Z2472,Z2472⟩,⟨Z3491,Z7714,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z4944 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R Z5630 u96 96),Z1836,Z1836⟩,⟨Z2700,Z7123,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z315 7),Z3967,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u86 Z1126 86) u118 118),(R (R Z5080 u84 84) u90 90),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u71 Z2012 71),Z6015,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z7283,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,Z4322,Z493,Z493⟩,⟨Z1376,(R Z5334 u90 90),Z1376,Z1376⟩,⟨Z2285,Z6785,Z2285,Z2285⟩,⟨Z3322,(R Z7499 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z684,Z4505,Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5477 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z6887,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3522,(R Z7749 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,⟨Z926,(R Z4966 u96 96),Z926,Z926⟩,⟨Z1858,Z5680,Z1858,Z1858⟩,⟨Z2758,Z7164,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5106 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z6713,Z2061,Z2061⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7398,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4371 u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5359 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6808 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3376,(R Z7568 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),Z4623,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5509 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6910,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z7808,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z164,Z3828,Z164,Z164⟩,⟨Z969,(R Z4993 u107 107),Z969,Z969⟩,⟨Z1897,(R Z5791 u107 107),Z1897,Z1897⟩,⟨Z2838,Z7204,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z364 71),(R Z4167 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5134 u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u106 Z2171 106),Z6742,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3120 u122 122),Z7440,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z621,Z4414,Z621,Z621⟩,⟨Z1487,(R Z5401 u90 90),Z1487,Z1487⟩,⟨(R Z2427 u63 63),Z6838,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3437,Z7613,Z3437,Z3437⟩⟩,⟨⟨Z758,Z4659,Z758,Z758⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5554 u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7018,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z773,Z4678,Z773,Z773⟩,⟨Z1767,Z5562,Z1767,Z1767⟩,⟨Z2633,(R Z7043 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3835,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z992 u28 28) u52 52),Z4998,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u102 Z1903 102),(R Z5798 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 Z2866 127),(R Z7217 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4182 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R (R Z5160 u84 84) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6747,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u62 Z3181 62),(R Z7447 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z631,(R Z4424 u96 96),Z631,Z631⟩,⟨(R Z1498 u125 125),(R Z5410 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2437 127),(R Z6844 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3446,Z7627,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z4913 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R Z5596 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2657,Z7079,Z2657,Z2657⟩⟩,⟨⟨(R u102 Z288 102),Z3877,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1075,Z5040,Z1075,Z1075⟩,⟨(R u7 Z1984 7),Z5841,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),(R Z7253 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4294 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),(R (R Z5318 u90 90) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u12 Z2249 12),Z6764,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7479,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z663,(R Z4463 u96 96),Z663,Z663⟩,⟨Z1590,(R Z5445 u107 107),Z1590,Z1590⟩,⟨(R Z2480 u64 64),Z6874,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3503,(R Z7728 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R Z4950 u90 90),Z873,Z873⟩,⟨Z1846,(R Z5638 u96 96),Z1846,Z1846⟩,⟨(R Z2716 u84 84),(R Z7133 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4071 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z6219,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7303,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),Z4339,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1384,(R (R Z5344 u90 90) u96 96),Z1384,Z1384⟩,⟨Z2316,Z6790,Z2316,Z2316⟩,⟨Z3335,Z7519,Z3335,Z3335⟩⟩,⟨⟨Z695,(R Z4592 u107 107),Z695,Z695⟩,⟨(R u1 Z1674 1),Z5484,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2515 57),Z6892,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,(R Z7759 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,Z4974,Z941,Z941⟩,⟨Z1863,Z5687,Z1863,Z1863⟩,⟨(R (R Z2769 u118 118) u125 125),Z7188,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4131 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R Z5115 u84 84) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),Z6726,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7412,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4385 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1447,(R (R Z5385 u90 90) u107 107),Z1447,Z1447⟩,⟨(R u62 Z2364 62),(R Z6816 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,(R Z7586 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),Z4632,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u38 38),(R Z5519 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2582 u52 52),(R Z6936 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3608,(R Z7825 u52 52),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u12 Z777 12),Z4688,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1779,Z5568,Z1779,Z1779⟩,⟨Z2642,Z7049,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5023 u107 107),Z1023,Z1023⟩,⟨Z1923,(R Z5809 u107 107),Z1923,Z1923⟩,⟨(R u56 Z2882 56),(R Z7225 u52 52),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4259 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5167 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,Z6751,Z2200,Z2200⟩,⟨(R u126 Z3203 126),(R (R Z7451 u28 28) u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z641,(R Z4438 u96 96),Z641,Z641⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5423,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2454,Z6852,Z2454,Z2454⟩,⟨Z3452,(R Z7690 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R Z4917 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,(R (R Z5620 u96 96) u107 107),Z1822,Z1822⟩,⟨Z2661,(R Z7097 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z3903 u84 84),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 Z1108 86),Z5049,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u7 Z1992 7),Z5858,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z7265,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4299 u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1366 u28 28),(R Z5322 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2259,Z6772,Z2259,Z2259⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7484 u52 52),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z675 u30 30),Z4483,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u127 Z1595 127),Z5449,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2497,(R Z6879 u52 52),Z2497,Z2497⟩,⟨Z3509,(R (R Z7739 u28 28) u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z887 u22 22),(R Z4957 u107 107),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1850,(R Z5648 u96 96),Z1850,Z1850⟩,⟨Z2735,Z7152,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R Z4087 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5094 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2036 56),Z6335,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3022 57),(R Z7354 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4351,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1388,(R (R Z5348 u90 90) u96 96),Z1388,Z1388⟩,⟨Z2321,Z6795,Z2321,Z2321⟩,⟨Z3351,(R Z7544 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z703 u110 110),(R Z4599 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1692 65),Z5492,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z6896,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3569,(R (R Z7766 u28 28) u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,(R (R Z4982 u96 96) u107 107),Z956,Z956⟩,⟨Z1868,Z5694,Z1868,Z1868⟩,⟨(R u62 Z2777 62),Z7195,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4142 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1187,(R (R Z5121 u84 84) u96 96),Z1187,Z1187⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6734,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3105,Z7420,Z3105,Z3105⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4393,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1470 u30 30),(R Z5391 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2403,Z6831,Z2403,Z2403⟩,⟨Z3424,(R Z7590 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),Z4643,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1744 102),Z5526,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2590,(R Z6972 u28 28),Z2590,Z2590⟩,⟨Z3613,(R Z7835 u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z799,Z4704,Z799,Z799⟩,⟨Z1790,Z5579,Z1790,Z1790⟩,⟨Z2646,Z7068,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,Z5029,Z1049,Z1049⟩,⟨(R u102 Z1963 102),Z5819,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7243,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4268 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5176 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2209,Z6756,Z2209,Z2209⟩,⟨(R u127 Z3245 127),Z7463,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z649,(R Z4443 u96 96),Z649,Z649⟩,⟨Z1556,Z5429,Z1556,Z1556⟩,⟨Z2465,Z6859,Z2465,Z2465⟩,⟨Z3469,Z7705,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨(R u65 Z847 65),(R (R Z4939 u90 90) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z5626 u96 96),Z1829,Z1829⟩,⟨Z2665,(R Z7105 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),Z3927,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u86 Z1119 86),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u7 Z1997 7),Z5961,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7273,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4308 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1373,(R (R Z5331 u90 90) u107 107),Z1373,Z1373⟩,⟨(R u106 Z2279 106),Z6780,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩,⟨⟨Z680,Z4492,Z680,Z680⟩,⟨Z1614,(R Z5474 u107 107),Z1614,Z1614⟩,⟨(R Z2501 u110 110),Z6884,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3517,(R Z7745 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z4961,Z917,Z917⟩,⟨Z1855,(R Z5675 u107 107),Z1855,Z1855⟩,⟨Z2743,(R Z7156 u52 52),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z329 71),Z4099,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5100 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2052 u38 38),(R Z6543 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7375 u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z547 12),Z4363,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1392,(R Z5356 u90 90),Z1392,Z1392⟩,⟨Z2339,Z6803,Z2339,Z2339⟩,⟨Z3372,Z7557,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R Z4607 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5499,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6900,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7799,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3825,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z966 u84 84),(R Z4986 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1893 u38 38),Z5703,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u56 Z2828 56),(R Z7200 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4155 u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1200 56),(R Z5131 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2128 121),Z6739,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3117,Z7436,Z3117,Z3117⟩⟩,⟨⟨Z609,Z4399,Z609,Z609⟩,⟨Z1478,(R Z5397 u90 90),Z1478,Z1478⟩,⟨Z2423,Z6835,Z2423,Z2423⟩,⟨Z3430,(R Z7594 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1751 102),(R Z5551 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6998 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z808 u96 96),(R Z4906 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1813 u107 107),(R Z5591 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2651,Z7074,Z2651,Z2651⟩⟩,⟨⟨(R Z269 u38 38),Z3873,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 Z1056 86),Z5034,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5826,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z2938 57),(R Z7248 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4283 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5188 u84 84),Z1341,Z1341⟩,⟨Z2215,Z6760,Z2215,Z2215⟩,⟨(R u127 Z3255 127),Z7470,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z654,(R Z4451 u96 96),Z654,Z654⟩,⟨Z1574,(R Z5436 u96 96),Z1574,Z1574⟩,⟨(R Z2475 u64 64),Z6865,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3495,(R Z7716 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z4945 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1839 u52 52),(R Z5632 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2706,Z7124,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z316 7),(R Z4050 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R Z5081 u84 84) u90 90),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u71 Z2013 71),Z6029,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z7287,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4333 u107 107),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1377,(R Z5336 u90 90),Z1377,Z1377⟩,⟨(R (R Z2293 u76 76) u107 107),Z6786,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3325,(R Z7512 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z686,Z4506,Z686,Z686⟩,⟨Z1659,(R Z5479 u107 107),Z1659,Z1659⟩,⟨(R Z2506 u110 110),Z6888,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3524,(R Z7750 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨Z932,Z4967,Z932,Z932⟩,⟨Z1859,Z5681,Z1859,Z1859⟩,⟨Z2761,(R Z7165 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z333 71),Z4115,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5107 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2067 102),Z6714,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7400,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u12 Z553 12),Z4373,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5361 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6811,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3378,(R Z7578 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),Z4624,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R (R Z5512 u96 96) u107 107),Z1706,Z1706⟩,⟨Z2556,Z6913,Z2556,Z2556⟩,⟨Z3593,(R Z7810 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3829,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z971,Z4994,Z971,Z971⟩,⟨(R u102 Z1898 102),(R Z5792 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2851 u63 63),Z7208,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4168 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5136 u84 84),Z1235,Z1235⟩,⟨(R u106 Z2177 106),Z6743,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3121 u122 122),(R Z7442 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z623,Z4415,Z623,Z623⟩,⟨Z1490,(R Z5403 u90 90),Z1490,Z1490⟩,⟨Z2429,(R Z6840 u28 28),Z2429,Z2429⟩,⟨Z3439,Z7614,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z764 12),Z4666,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5555 u107 107),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2613,Z7038,Z2613,Z2613⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,Z4679,Z774,Z774⟩,⟨Z1768,Z5564,Z1768,Z1768⟩,⟨(R Z2634 u52 52),Z7045,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z194,Z3839,Z194,Z194⟩,⟨(R (R Z994 u28 28) u52 52),Z5000,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u102 Z1905 102),(R Z5800 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2868 127),Z7220,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4254 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z5163 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6748,Z2194,Z2194⟩,⟨(R u62 Z3182 62),(R Z7448 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z632,(R (R Z4434 u96 96) u107 107),Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z5413 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2441 127),(R Z6845 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3447,(R Z7628 u52 52),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4914 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R (R Z5617 u96 96) u107 107),Z1818,Z1818⟩,⟨Z2658,(R Z7080 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3878,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 Z1103 86),Z5042,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u7 Z1986 7),Z5845,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),(R Z7254 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4295 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5319 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z6766,Z2250,Z2250⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7480,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z665,(R Z4478 u107 107),Z665,Z665⟩,⟨Z1591,Z5446,Z1591,Z1591⟩,⟨Z2485,Z6875,Z2485,Z2485⟩,⟨Z3505,(R Z7732 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,Z4952,Z879,Z879⟩,⟨Z1847,(R Z5639 u96 96),Z1847,Z1847⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7143 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4073,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5088 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z6271,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z7305 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z519,Z4342,Z519,Z519⟩,⟨Z1385,(R (R Z5345 u90 90) u96 96),Z1385,Z1385⟩,⟨Z2318,(R Z6791 u52 52),Z2318,Z2318⟩,⟨Z3337,(R Z7520 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R Z700 u110 110),(R Z4594 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1675 1),Z5486,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6893,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,(R Z7760 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z4975,Z942,Z942⟩,⟨Z1864,Z5688,Z1864,Z1864⟩,⟨(R (R Z2770 u118 118) u125 125),Z7189,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4135 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6727,Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7413 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4386 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1458,(R (R Z5386 u90 90) u107 107),Z1458,Z1458⟩,⟨(R (R Z2370 u38 38) u42 42),Z6818,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3386,Z7587,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),Z4635,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1739 102),(R Z5523 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2584 u52 52),Z6942,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3609,Z7827,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,Z4695,Z778,Z778⟩,⟨Z1782,Z5570,Z1782,Z1782⟩,⟨Z2643,Z7050,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u22 22),(R Z5024 u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u102 Z1951 102),(R Z5812 u107 107),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u56 Z2888 56),(R Z7238 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4262 u90 90) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R Z5168 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z6752,Z2204,Z2204⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7452 u28 28),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z644,(R Z4439 u96 96),Z644,Z644⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨Z2459,(R Z6854 u52 52),Z2459,Z2459⟩,⟨Z3454,(R Z7692 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z4919 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,(R (R Z5621 u96 96) u107 107),Z1823,Z1823⟩,⟨Z2662,Z7100,Z2662,Z2662⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z3911 u90 90),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u86 Z1110 86),Z5052,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u7 Z1993 7),Z5864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z7267,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z446,(R Z4300 u90 90),Z446,Z446⟩,⟨Z1368,(R Z5323 u90 90),Z1368,Z1368⟩,⟨(R u12 Z2260 12),Z6775,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7485,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z676 u30 30),Z4484,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u127 Z1597 127),Z5450,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2498,Z6880,Z2498,Z2498⟩,⟨Z3510,(R Z7741 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z897 86),Z4958,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1852,(R Z5672 u107 107),Z1852,Z1852⟩,⟨Z2738,Z7153,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),Z4091,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5095 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2038 56),(R Z6343 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3032 57),(R Z7355 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4354,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1389,(R (R Z5350 u90 90) u96 96),Z1389,Z1389⟩,⟨Z2332,(R Z6796 u28 28),Z2332,Z2332⟩,⟨Z3352,Z7547,Z3352,Z3352⟩⟩,⟨⟨(R Z704 u110 110),(R Z4602 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6897,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z7778,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3822,Z141,Z141⟩,⟨Z958,(R Z4983 u96 96),Z958,Z958⟩,⟨Z1870,Z5696,Z1870,Z1870⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7197,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4143 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1189 56),(R (R Z5123 u84 84) u96 96),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6735,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3106,(R Z7421 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4394,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1471 u30 30),(R Z5392 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2406,Z6832,Z2406,Z2406⟩,⟨Z3425,(R Z7591 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z4644,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1746 106),Z5527,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2596,(R Z6982 u28 28),Z2596,Z2596⟩,⟨Z3614,(R Z7844 u52 52),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z805 u76 76) u96 96),Z4715,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1791,Z5582,Z1791,Z1791⟩,⟨Z2647,Z7069,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1051 86),Z5030,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5821,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7244,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4278 u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5179 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2210,Z6757,Z2210,Z2210⟩,⟨(R u127 Z3246 127),Z7465,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z651,(R Z4446 u96 96),Z651,Z651⟩,⟨Z1558,(R Z5431 u96 96),Z1558,Z1558⟩,⟨Z2467,Z6860,Z2467,Z2467⟩,⟨Z3472,Z7707,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z4940 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R Z5627 u96 96),Z1831,Z1831⟩,⟨Z2694,(R Z7108 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z312 7),(R Z3939 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R u86 Z1124 86) u118 118),(R (R Z5076 u84 84) u90 90),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u71 Z2007 71),Z5963,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z7274,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4318 u96 96),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1374,(R Z5332 u90 90),Z1374,Z1374⟩,⟨(R u106 Z2280 106),Z6782,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3319,Z7497,Z3319,Z3319⟩⟩,⟨⟨Z681,Z4495,Z681,Z681⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5475 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u110 110),Z6885,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3519,(R (R Z7746 u28 28) u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z919,Z4962,Z919,Z919⟩,⟨Z1856,(R Z5676 u107 107),Z1856,Z1856⟩,⟨Z2744,Z7158,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z330 71),Z4103,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z5102 u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2057 102),(R Z6559 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z3046 121),(R Z7381 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4364,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1393,(R Z5357 u90 90),Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6804 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3373,(R Z7559 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R Z4614 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6906,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z7801 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3826,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z967 u84 84),(R Z4987 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5789 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u56 Z2829 56),Z7201,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4160 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1202 56),(R Z5132 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u106 Z2164 106),Z6740,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3118 u122 122),Z7437,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z615,Z4403,Z615,Z615⟩,⟨Z1484,(R Z5398 u90 90),Z1484,Z1484⟩,⟨(R Z2425 u63 63),Z6836,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3433,(R (R Z7595 u28 28) u52 52),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z749 71),Z4655,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1752 106),(R Z5552 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2610 u122 122),(R (R Z6999 u28 28) u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z4907 u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1814,(R Z5592 u96 96),Z1814,Z1814⟩,⟨Z2652,Z7075,Z2652,Z2652⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3874,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),Z5036,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5830,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7249 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4286 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5313 u90 90),Z1355,Z1355⟩,⟨Z2242,Z6761,Z2242,Z2242⟩,⟨(R u127 Z3256 127),Z7471,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z656,(R Z4454 u96 96),Z656,Z656⟩,⟨(R Z1577 u63 63),(R Z5437 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2477 u64 64),Z6866,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3498,Z7723,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R Z4946 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1843 u52 52),(R Z5633 u96 96),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2713 u120 120),(R Z7126 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4051 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u86 Z1128 86) u118 118),(R (R Z5082 u84 84) u90 90),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u71 Z2016 71),Z6031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7288 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4334 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1378,(R Z5338 u90 90),Z1378,Z1378⟩,⟨Z2295,Z6787,Z2295,Z2295⟩,⟨Z3326,Z7515,Z3326,Z3326⟩⟩,⟨⟨Z689,Z4507,Z689,Z689⟩,⟨(R u1 Z1663 1),Z5481,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6889,Z2507,Z2507⟩,⟨Z3545,(R Z7751 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z4971,Z935,Z935⟩,⟨Z1860,Z5682,Z1860,Z1860⟩,⟨Z2764,Z7167,Z2764,Z2764⟩⟩,⟨⟨Z334,(R (R Z4126 u84 84) u90 90),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5108 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2069 102),Z6716,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z3059 121),(R Z7401 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4374,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5382 u90 90) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z6813,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3380,Z7581,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),Z4627,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z5513 u96 96),Z1712,Z1712⟩,⟨Z2560,Z6926,Z2560,Z2560⟩,⟨Z3594,(R Z7813 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3830,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z973,Z4995,Z973,Z973⟩,⟨(R u102 Z1899 102),(R Z5794 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2862 127),Z7211,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4170 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R Z5157 u84 84) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6744,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7444 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z625,Z4416,Z625,Z625⟩,⟨(R Z1495 u125 125),(R Z5404 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2430 127),(R Z6841 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3441,(R Z7616 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z765 12),Z4667,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u102 Z1757 102),(R Z5557 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2629,Z7039,Z2629,Z2629⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40493 ok40493)
