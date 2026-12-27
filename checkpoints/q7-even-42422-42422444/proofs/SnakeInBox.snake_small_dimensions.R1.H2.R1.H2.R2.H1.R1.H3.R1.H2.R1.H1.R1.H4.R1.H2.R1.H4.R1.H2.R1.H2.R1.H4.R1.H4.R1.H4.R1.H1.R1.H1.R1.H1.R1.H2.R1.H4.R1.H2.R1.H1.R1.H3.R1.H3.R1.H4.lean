import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s33341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117009263874179083) (lf 90117) (lf 90117)) (node (lf 11879702699) (lf 8265123239698251857992) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1103512761998884906) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 765703202024013862) (lf 2056413) (lf 2056413))) (node (node (lf 1663115) (lf 8486457120597125791768) (lf 1663115) (lf 1663115)) (node (lf 69823350956079) (lf 1117009263874359380) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956382669815962) (lf 1130525565817438282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 1071961177267748926) (lf 3195157) (lf 3195157))) (node (node (lf 1253523) (lf 1144030862041055272) (lf 1253523) (lf 1253523)) (node (lf 125908377247941) (lf 1103503963624030216) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 909801897425715208) (lf 7181475939) (lf 7181475939)) (lf 3408201)) (node (node (lf 15235080355) (lf 1026920777712959542) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 134703328296992) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 909811793030365210) (lf 17114718383) (lf 17114718383)) (lf 3375485))) (node (node (node (lf 1597579) (lf 126450951569419) (lf 1597579) (lf 1597579)) (node (lf 11215908654132681310224) (lf 9150620998433449492552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544200349672429731860) (lf 1130525564072607792) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310388927) (lf 882796792335859750) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 81605370723245044590002182) (lf 9371972893730832941080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581121) (lf 1144034160576118874) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 891787497707929608) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 122058139484248) (lf 3260711) (lf 3260711))) (node (node (lf 101165338624136) (lf 126450951569448) (lf 101165338624136) (lf 101165338624136)) (node (lf 15503794375) (lf 1130512367516958732) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 7010555458514021908492) (lf 15369543845) (lf 15369543845)) (lf 3539285)) (node (node (lf 1368103) (lf 7822338327135587500096) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1130500274499485732) (lf 5436465227) (lf 5436465227)) (node (lf 203417570787410) (lf 114361557975072) (lf 203417570787410) (lf 203417570787410)) (lf 1116976279800709144))) (node (node (node (lf 11074084997) (lf 1116976278524985368) (lf 11074084997) (lf 11074084997)) (node (lf 170432221601830) (lf 9150566957436944203852) (lf 170432221601830) (lf 170432221601830)) (node (lf 2023623) (lf 134706147819630) (lf 2023623) (lf 2023623)) (node (lf 17248821441) (lf 855777393594843178) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957261) (lf 1144014369366392872) (lf 5435957261) (lf 5435957261)) (node (lf 1153027620096901296) (lf 1117019159479009382) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17114603743) (lf 747672310840082440) (lf 17114603743) (lf 17114603743)) (node (lf 3391797) (lf 891820484265033796) (lf 3391797) (lf 3391797))) (node (node (lf 120958896783500) (lf 8043681236124437119030) (lf 120958896783500) (lf 120958896783500)) (node (lf 114912455614661) (lf 1103486372243030036) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711999717) (lf 7453340371076686266388) (lf 16711999717) (lf 16711999717)) (lf 3490145)) (node (node (lf 1333091880732491784) (lf 981890278997311552) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714443) (lf 1103475378334548006) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 828755800930730020) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 900819990360948790))) (node (node (node (lf 79791760605864921497911300) (lf 864774698452910104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136352328261814) (lf 8486484175180238897236) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398212635) (lf 138001863344196) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 1035937872303685672) (lf 10403094675) (lf 10403094675)) (node (lf 8338874188302428700867) (lf 1103478674856214536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 101164197281800) (lf 53332689952801) (lf 53332689952801)) (lf 3375425)) (node (node (lf 35736342700049) (lf 8412670160794827784246) (lf 35736342700049) (lf 35736342700049)) (node (lf 99740291233317385788735498) (lf 1130512368456482842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 7305676349792728727578) (lf 7315742797) (lf 7315742797)) (lf 3482023)) (node (node (lf 7315267621) (lf 1144019866924957760) (lf 7315267621) (lf 7315267621)) (node (lf 15101206735) (lf 137999850078246) (lf 15101206735) (lf 15101206735)) (node (lf 2089207) (lf 1071957877390688292) (lf 2089207) (lf 2089207)) (lf 1008911876090232843)))) (node (node (node (node (lf 286731) (lf 119856096428122) (lf 286731) (lf 286731)) (node (lf 11745452199) (lf 9150566955237920948296) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 1103486374122078256) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 855785095410728998) (lf 2105533) (lf 2105533))) (node (node (lf 13758472325) (lf 8412697165899917639704) (lf 13758472325) (lf 13758472325)) (node (lf 106115691372719) (lf 8486511200076538052698) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869901) (lf 1103503968455868496) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 107764488273988) (lf 3195163) (lf 3195163))) (node (node (lf 1499283) (lf 119853881704488) (lf 1499283) (lf 1499283)) (node (lf 8412670172896167502018) (lf 1130488178260787212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 1071931485487562760) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 1351717) (lf 9150620988537844842550) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 134704133701664) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105583) (lf 909817289648668704) (lf 2105583) (lf 2105583)) (lf 3473789))) (node (node (node (lf 873787397950750852) (lf 136348770959466) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12282388643) (lf 9372062992111659581512) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 138001461477438) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445881521099733975230) (lf 8781559997477323096102) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1695889) (lf 1143997876692402200) (lf 1695889) (lf 1695889)) (node (lf 175926222913568) (lf 9150612004428334268512) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701915) (lf 6493992579054663139336) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 7453367415764194721854) (lf 3457321) (lf 3457321))) (node (node (lf 14698143899) (lf 139646433312808) (lf 14698143899) (lf 14698143899)) (node (lf 1646665) (lf 134699570364428) (lf 1646665) (lf 1646665)) (node (lf 65428391780391) (lf 7453340366678639755276) (lf 65428391780391) (lf 65428391780391)) (lf 3359067)) (node (node (lf 88859811120685952419553286) (lf 9150503900445091135552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 1130507971080994852) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 936853181466918944) (lf 2007251) (lf 2007251)) (lf 116557561364520))) (node (node (node (lf 13221601413) (lf 7527091320773662916632) (lf 13221601413) (lf 13221601413)) (node (lf 12819308727) (lf 9150593979034708475980) (lf 12819308727) (lf 12819308727)) (node (lf 53332287332377) (lf 1130514569895690302) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 7453376411968333201450) (lf 3219847) (lf 3219847))) (node (node (lf 3288604689) (lf 981890277923356712) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 1103458883646619656) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 7453250292487068925960) (lf 14967070927) (lf 14967070927)) (node (lf 3522869) (lf 936857580050448454) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 900819988146356278) (lf 2214846491) (lf 2214846491)) (node (lf 114912455614601) (lf 134700107235348) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040037) (lf 909808494495481876) (lf 2040037) (lf 2040037)) (lf 3424613)) (node (node (lf 7181033515) (lf 8486511185782886891584) (lf 7181033515) (lf 7181033515)) (node (lf 8781650092566125297862) (lf 134702523793446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 765702102512386084) (lf 2023543) (lf 2023543)) (lf 1008906381418037302))) (node (node (node (lf 900803498022609028) (lf 7822320290746845429784) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4228210715) (lf 8412724220483030745172) (lf 4228210715) (lf 4228210715)) (node (lf 12765570287955625000986) (lf 1130534361507938372) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178765) (lf 891809489148756016) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 954875276826345512) (lf 12013756563) (lf 12013756563)) (node (lf 55530505183301) (lf 1103486371437723656) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517664) (lf 7305766411889671651336) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3547567)) (node (node (lf 10625756967207516225552) (lf 9371900852629469298742) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 120410416439491) (lf 137999044771866) (lf 120410416439491) (lf 120410416439491)) (node (lf 893005) (lf 8191120065332397817882) (lf 893005) (lf 893005)) (lf 3473779)) (node (node (lf 1351139265060569100) (lf 8412634141893413404744) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 14027432081) (lf 1130534359494672422) (lf 14027432081) (lf 14027432081)) (node (lf 2023607) (lf 8781505953182282924068) (lf 2023607) (lf 2023607)) (lf 1144019866924613643)))) (node (node (node (node (lf 548899) (lf 1035951068926492768) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 1008916274808094792) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1103490772168654896) (lf 1744981) (lf 1744981)) (node (lf 1153058959936684220) (lf 936849888703545382) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 385041) (lf 8412724187497681911832) (lf 385041) (lf 385041)) (node (lf 140200551833775) (lf 8486529214475047567450) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305051) (lf 134706147213400) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 999907981276201030) (lf 3211553) (lf 3211553))) (node (node (lf 18143619751945) (lf 1035951066443415592) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412670172895966150788) (lf 1130494775330652172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 7010501415318493364236) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 303109) (lf 9372062982216054931510) (lf 303109) (lf 303109)) (node (lf 114912724033677) (lf 138003608223776) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105553) (lf 909818389160312864) (lf 2105553) (lf 2105553)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 864774695634141208) (lf 2483101701) (lf 2483101701)) (node (lf 2523156) (lf 8486457149184428113996) (lf 2523156) (lf 2523156)) (node (lf 9003002017000365523092) (lf 134703731900490) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105599) (lf 7453277332776530870314) (lf 2105599) (lf 2105599))) (node (node (lf 1433759) (lf 918834384642424872) (lf 1433759) (lf 1433759)) (node (lf 141300197744825) (lf 9371981940512506298464) (lf 141300197744825) (lf 141300197744825)) (node (lf 105785658228184424664121374) (lf 7305649318299359805448) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 7674737351848366751806) (lf 3457325) (lf 3457325))) (node (node (lf 12684845205) (lf 8043645207327418089526) (lf 12684845205) (lf 12684845205)) (node (lf 48933703852103) (lf 1130488178797658132) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007335) (lf 828753600833699860) (lf 15504007335) (lf 15504007335)) (lf 3490139)) (node (node (lf 126456052375714) (lf 8412670166292385923136) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731143) (lf 1103492970386636836) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 108857557303328) (lf 2023635) (lf 2023635)) (lf 125353654517800))) (node (node (node (lf 73735) (lf 8412535036313332006936) (lf 73735) (lf 73735)) (node (lf 12819292327) (lf 1035940071595622476) (lf 12819292327) (lf 12819292327)) (node (lf 66526963769417) (lf 1103503967247908926) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 936842186887659562) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 105560230330408) (lf 11879456909) (lf 11879456909)) (node (lf 13624713411) (lf 134699301470216) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 7305703361494888349704) (lf 140202699612319) (lf 140202699612319)) (lf 3522871)) (node (node (lf 6375596059) (lf 8043699250522946633782) (lf 6375596059) (lf 6375596059)) (node (lf 13490495625) (lf 1130493676758532122) (lf 13490495625) (lf 13490495625)) (node (lf 136354878750920) (lf 7010501423015074758682) (lf 136354878750920) (lf 136354878750920)) (lf 3539303)) (node (node (lf 95668988559498) (lf 8486529200181396406336) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750395977) (lf 1103489671985922086) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 7305703376888051138596) (lf 8523800679) (lf 8523800679)) (lf 1144014369366392843))) (node (node (node (lf 1138699) (lf 900803495471939608) (lf 1138699) (lf 1138699)) (node (lf 21072527386) (lf 9371954912317672259668) (lf 21072527386) (lf 21072527386)) (node (lf 122610245066955) (lf 134703462678598) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 8781560002974881234992) (lf 3326221) (lf 3326221))) (node (node (lf 5704425477) (lf 1117004865827602472) (lf 5704425477) (lf 5704425477)) (node (lf 97926681079912863791333380) (lf 1103490769484300296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 7305793433487435923464) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260741)) (node (node (lf 2617548835) (lf 9150566945342316298294) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300426) (lf 134701314785312) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324303) (lf 101165405241370) (lf 69826438324303) (lf 69826438324303)) (lf 3408249)) (node (node (lf 4228259887) (lf 9371864833728054919240) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 1130507971483648042) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161176) (lf 7674737337554715590692) (lf 206716307161176) (lf 206716307161176)) (lf 1117002668079775816)))) (node (node (node (node (lf 1335429) (lf 1144037459110920203) (lf 1335429) (lf 1335429)) (node (lf 4362477615) (lf 1026930673317609544) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 1103496269726875696) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640414) (lf 7453340380972290916390) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 647179) (lf 9371954879332323426328) (lf 647179) (lf 647179)) (node (lf 1144019871287656606) (lf 1035947768177016922) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305045) (lf 7010429355525432049672) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 1071967774337515594) (lf 3326241) (lf 3326241))) (node (node (lf 10268876937) (lf 1035953265466703912) (lf 10268876937) (lf 10268876937)) (node (lf 98531217785703672605851654) (lf 1130500272888872972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134568224772871192612) (lf 828755799320117260) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375445)) (node (node (lf 125355399856260) (lf 8412616123096857378880) (lf 125355399856260) (lf 125355399856260)) (node (lf 990906280989769868) (lf 1130494776941264932) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753461969072) (lf 909823886718533664) (lf 140753461969072) (lf 140753461969072)) (lf 83565568262155))) (node (node (node (lf 4630683653) (lf 1008889885857480728) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 8265123241897275113548) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 16443179096) (lf 1728711) (lf 1728711)) (node (lf 17249018081) (lf 101166478983210) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187857) (lf 1026920777309929512) (lf 1187857) (lf 1187857)) (node (lf 9445602264933595545776) (lf 9150621013826612281444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025195727) (lf 828753600028393480) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260721) (lf 936853182003937342) (lf 3260721) (lf 3260721))) (node (node (lf 14832279693) (lf 864791191127326774) (lf 14832279693) (lf 14832279693)) (node (lf 44535120437257) (lf 1130493676355878932) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 765693306419363860) (lf 15503777959) (lf 15503777959)) (lf 3244383)) (node (node (lf 26940786663433) (lf 9371900858127027437632) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 1103503965503078436) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 828753601907441700) (lf 2056371) (lf 2056371)) (lf 136347495235595))) (node (node (node (lf 40134925950981) (lf 7822284261949826400280) (lf 40134925950981) (lf 40134925950981)) (node (lf 136902151184567) (lf 1144026463994724428) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691792317210304249880) (lf 1103492972534120516) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3547567) (lf 909828291610361904) (lf 3547567) (lf 3547567))) (node (node (lf 14027202705) (lf 954873077803057192) (lf 14027202705) (lf 14027202705)) (node (lf 14161600707) (lf 1103473177297993736) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 882806691161735176) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 14966579355) (lf 9150503894947532996662) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 134702523695130) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535279146) (lf 828753601236353050) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3457387)) (node (node (lf 2885984269) (lf 1035933474525855808) (lf 2885984269) (lf 2885984269)) (node (lf 12396644407632502259728) (lf 1130514568285077542) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 891813892295540772) (lf 16712130791) (lf 16712130791)) (lf 981890277923356679))) (node (node (node (lf 614411) (lf 8412634115505134338072) (lf 614411) (lf 614411)) (node (lf 4362592303) (lf 9371972926716181774420) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029675210) (lf 1130534361642156102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 909831590682116158) (lf 3260687) (lf 3260687))) (node (node (lf 14295441557) (lf 1026937269984591912) (lf 14295441557) (lf 14295441557)) (node (lf 125908377182403) (lf 1103496267042521096) (lf 125908377182403) (lf 125908377182403)) (node (lf 140752589668560) (lf 7453376393276635529224) (lf 140752589668560) (lf 140752589668560)) (lf 3227975)) (node (node (lf 12013838499) (lf 1008906379203444790) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 138000520839200) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 855768597501820954) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506553)) (node (node (lf 7449468971) (lf 8486457146985404858440) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 1130514568553513002) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 999889283538681892) (lf 2056411) (lf 2056411)) (lf 1035940073810214988))))) (node (node (node (node (node (lf 286725) (lf 1008926172627337306) (lf 286725) (lf 286725)) (node (lf 11879702695) (lf 8412697192288196706376) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1130534359763107882) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 828759099599880230) (lf 2056381) (lf 2056381))) (node (node (lf 1155085) (lf 954846691000483864) (lf 1155085) (lf 1155085)) (node (lf 8523341879) (lf 1144030862041235540) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1103512764146368586) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 891820490707484740) (lf 3227925) (lf 3227925))) (node (node (lf 12282224793) (lf 1008926169741606952) (lf 12282224793) (lf 12282224793)) (node (lf 117111747289221) (lf 1130525561388253192) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 8191264170624869285896) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 12013887651) (lf 9150611981338590085174) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 138001863180320) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452495) (lf 8191264180520473935898) (lf 140203773452495) (lf 140203773452495)) (lf 3391869))) (node (node (node (lf 1335443) (lf 1117019160754192486) (lf 1335443) (lf 1335443)) (node (lf 12953460911) (lf 9371981927318366765128) (lf 12953460911) (lf 12953460911)) (node (lf 12544182333624451366932) (lf 1103512762401538096) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203773386943) (lf 7453376409769309945894) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187979) (lf 1035911484293300248) (lf 1187979) (lf 1187979)) (node (lf 35738356162593) (lf 9372063002007264231514) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810637) (lf 909801896485847048) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 130854232637528) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 1117019159478976552) (lf 1269787) (lf 1269787)) (node (lf 15503777987) (lf 1103492968776024076) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 792710506137124876) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178841)) (node (node (lf 56628540153895) (lf 8043699256020504772672) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 134702523777060) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 12348751904) (lf 2023669) (lf 2023669)) (lf 105557411561483))) (node (node (node (lf 13221568645) (lf 1143997876691861528) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091763) (lf 9371927886321861476428) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830104774) (lf 138004682702958) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162371) (lf 7305793452179133595690) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 900825483422728232) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 1144040757645885542) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 828755799051681800) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 936856480538820676) (lf 3424565) (lf 3424565))) (node (node (lf 990895282450497676) (lf 8265042165009354391606) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13490512069) (lf 1103489670777962516) (lf 13490512069) (lf 13490512069)) (node (lf 15504023753) (lf 855765298966937620) (lf 15504023753) (lf 15504023753)) (lf 3514795)) (node (node (lf 1400875) (lf 9150566950839874437184) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 1130496976098770982) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 7010528450110397169700) (lf 2040053) (lf 2040053)) (lf 918834388870463542))) (node (node (node (lf 79791760605869320014209030) (lf 9150449835259330035736) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 136351858475160) (lf 981901274113589332) (lf 136351858475160) (lf 136351858475160)) (node (lf 52232909840411) (lf 1103503967650562116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 7453367408067613327408) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 109958276907048) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 1130500272620437512) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 999900281473581064) (lf 53332555735073) (lf 53332555735073)) (lf 3408193)) (node (node (lf 53330676293657) (lf 8486457137089800208438) (lf 53330676293657) (lf 53330676293657)) (node (lf 113813212455107) (lf 1103492969715548186) (lf 113813212455107) (lf 113813212455107)) (node (lf 893035) (lf 7453250302382673575962) (lf 893035) (lf 893035)) (lf 3359091)) (node (node (lf 1351139265060618276) (lf 9372062987713613070400) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 123709085556937) (lf 1103503965637296166) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783927) (lf 7453340379872779288612) (lf 17114783927) (lf 17114783927)) (lf 1008911878976176192)))) (node (node (node (node (lf 548875) (lf 1117012562409111563) (lf 548875) (lf 548875)) (node (lf 12819226795) (lf 9371927884122838220872) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 1130507971886301232) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 882806693175001126) (lf 2007261) (lf 2007261))) (node (node (lf 918813498284261508) (lf 981868288764755992) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 140200686117047) (lf 1008926170412744794) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 1130525566220091472) (lf 6510321749) (lf 6510321749)) (node (lf 3244315) (lf 909835988728627270) (lf 3244315) (lf 3244315))) (node (node (lf 1499295) (lf 1117012562409111592) (lf 1499295) (lf 1499295)) (node (lf 7822338331541218279556) (lf 137998104789004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (lf 3457357)) (node (node (lf 335909) (lf 9371981917422762115126) (lf 335909) (lf 335909)) (node (lf 114912724082829) (lf 138002668584992) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958097) (lf 999889283538255904) (lf 1958097) (lf 1958097)) (lf 3506557))) (node (node (node (lf 1089541) (lf 139646433312779) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 8043735291414593568844) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 134703329247300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099197104318) (lf 936839987864404006) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302667) (lf 9372062965723380514840) (lf 1302667) (lf 1302667)) (node (lf 106115691421881) (lf 9371972933313251541088) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701855) (lf 828752500516749320) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375405) (lf 7674728344649111994430) (lf 3375405) (lf 3375405))) (node (node (lf 14698111123) (lf 1144050653250650152) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453701) (lf 1103503963892465676) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 88859811120685952352403462) (lf 9371864829330008408128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 1103489671851704356) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 104459510726688) (lf 2007219) (lf 2007219)) (lf 119856096297000))) (node (node (node (lf 11074183301) (lf 7822239225953552613400) (lf 11074183301) (lf 11074183301)) (node (lf 12416639143) (lf 8486529206778466173004) (lf 12416639143) (lf 12416639143)) (node (lf 66526426865737) (lf 1130517868430622782) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 891806190613872682) (lf 3252619) (lf 3252619))) (node (node (lf 5436088337) (lf 1008911876090232872) (lf 5436088337) (lf 5436088337)) (node (lf 5570650179) (lf 1130480481410842632) (lf 5570650179) (lf 5570650179)) (node (lf 17114587355) (lf 765686709349597192) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 1071971067906162768) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 9150485880549023481910) (lf 4228128799) (lf 4228128799)) (node (lf 13490512009) (lf 1103503964429336596) (lf 13490512009) (lf 13490512009)) (node (lf 1876169) (lf 765696601867157530) (lf 1876169) (lf 1876169)) (lf 3457381)) (node (node (lf 95668988559498) (lf 1008911876761583680) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712209) (lf 138001058676774) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 828759099465662500) (lf 8523817079) (lf 8523817079)) (lf 1026920777309929483))) (node (node (node (lf 109960827576452) (lf 8265042148516679974936) (lf 109960827576452) (lf 109960827576452)) (node (lf 21072691242) (lf 8486511196778003169364) (lf 21072691242) (lf 21072691242)) (node (lf 12765570287955624935450) (lf 1130514570432561222) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195149) (lf 7674755358550294872112) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 1008918473160097832) (lf 14161240211) (lf 14161240211)) (node (lf 55531042054213) (lf 1130507969201946632) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944727638820388896) (lf 7453340364479616499720) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178821)) (node (node (lf 87046201075363972919787536) (lf 8265123229802647207990) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 981897982156300482) (lf 1130525562596212762) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1957999) (lf 7453277323980437848090) (lf 1957999) (lf 1957999)) (lf 3506547)) (node (node (lf 1433647) (lf 8486421118188385828936) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 1103478677137915946) (lf 15101206729) (lf 15101206729)) (node (lf 2039929) (lf 7305793448880598712356) (lf 2039929) (lf 2039929)) (lf 954873077803057159)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123152416636939) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583343) (lf 9150593976835685220424) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 1130512369932877872) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089087) (lf 101166210547750) (lf 2089087) (lf 2089087))) (node (node (lf 647185) (lf 8486511163792654336024) (lf 647185) (lf 647185)) (node (lf 140200551833759) (lf 1026940568922259546) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832853205) (lf 138004682096728) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 1071965575314260038) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233365) (lf 123152416636968) (lf 48930482233365) (lf 48930482233365)) (node (lf 8412670172896167501956) (lf 1103475376589717516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603340847750594628) (lf 738667310608580620) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3260753)) (node (node (lf 827429) (lf 7822320312737077985344) (lf 827429) (lf 827429)) (node (lf 121510062301325) (lf 134706147213344) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105521) (lf 101166478606368) (lf 2105521) (lf 2105521)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 900803493189976088) (lf 4630585349) (lf 4630585349)) (node (lf 20669825044) (lf 954875278302806092) (lf 20669825044) (lf 20669825044)) (node (lf 1098999269653250196) (lf 138002266783818) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249067233) (lf 792726998811541546) (lf 17249067233) (lf 17249067233))) (node (node (lf 1695903) (lf 954863182198259752) (lf 1695903) (lf 1695903)) (node (lf 141300197744817) (lf 1117015860944126048) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913288357932668928030) (lf 7453223270889304653832) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522861) (lf 7674755366246876266558) (lf 3522861) (lf 3522861))) (node (node (lf 12684845197) (lf 8265006136212335362102) (lf 12684845197) (lf 12684845197)) (node (lf 44535120453641) (lf 134700106776596) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 7453232284685629177876) (lf 16040911047) (lf 16040911047)) (lf 3539291)) (node (node (lf 126456052433063) (lf 8486457142587358347328) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449862223) (lf 1130514568150859812) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 936859778536783904) (lf 2023603) (lf 2023603)) (lf 126450682626059))) (node (node (node (lf 319495) (lf 819738702179123224) (lf 319495) (lf 319495)) (node (lf 16577454263) (lf 9150621000632472748108) (lf 16577454263) (lf 16577454263)) (node (lf 53332287234073) (lf 1130525565012131902) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 999892582073565226) (lf 3350935) (lf 3350935))) (node (node (lf 14026940557) (lf 1116998268757737512) (lf 14026940557) (lf 14026940557)) (node (lf 14161584323) (lf 137997836353544) (lf 14161584323) (lf 14161584323)) (node (lf 17114587343) (lf 7453277314084833198088) (lf 17114587343) (lf 17114587343)) (lf 3359035)) (node (node (lf 6375858207) (lf 8265060179407863906358) (lf 6375858207) (lf 6375858207)) (node (lf 14027399305) (lf 1130494776270176282) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 7453223280784909303834) (lf 61030076604459) (lf 61030076604459)) (lf 3359083)) (node (node (lf 3288686629) (lf 1026926275271098432) (lf 3288686629) (lf 3288686629)) (node (lf 101553310987325458780586000) (lf 1130511269750145062) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 7674638258362913259556) (lf 8523800631) (lf 8523800631)) (lf 900825483422728199))) (node (node (node (lf 106507) (lf 9150485864056349065240) (lf 106507) (lf 106507)) (node (lf 1581245) (lf 8486529211176512684116) (lf 1581245) (lf 1581245)) (node (lf 122610245066907) (lf 138001997561926) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 1071953475720118320) (lf 3162383) (lf 3162383))) (node (node (lf 10182981044251920580612) (lf 1144026463994478632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 112713432342723) (lf 1130512367248523272) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709958095056) (lf 7453367386077380771848) (lf 123709958095056) (lf 123709958095056)) (lf 3342661)) (node (node (lf 2886000675) (lf 9371927874227233570870) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 137999849668640) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438291535) (lf 999900282681540634) (lf 69826438291535) (lf 69826438291535)) (lf 3424633)) (node (node (lf 7449485359) (lf 8043735289215570313288) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 1130511270018580522) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 25233924184) (lf 891802892078989348) (lf 25233924184) (lf 25233924184)) (lf 954875280517398604)))) (node (node (node (node (lf 1597573) (lf 125351439925259) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 9150611991234194735176) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 1130517867491098672) (lf 51133264076821) (lf 51133264076821)) (node (lf 1720444884563640382) (lf 855775194571587622) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 385055) (lf 8486529178191163850776) (lf 385055) (lf 385055)) (node (lf 1144019871287591070) (lf 9150621008329054142554) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101305037) (lf 7453151213295266594824) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 114361558040656) (lf 3162407) (lf 3162407))) (node (node (lf 12416393365) (lf 125351439925288) (lf 12416393365) (lf 12416393365)) (node (lf 12027736542807803314182) (lf 1130507969470382092) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1603340847750348836) (lf 7010528436916257636364) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3391829)) (node (node (lf 125355399856260) (lf 8486403099391829803072) (lf 125355399856260) (lf 125355399856260)) (node (lf 990904631520952460) (lf 1103475378200330276) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 104465953177632) (lf 974947) (lf 974947)) (lf 864774695634010119))) (node (node (node (lf 4630814725) (lf 1026904284635398168) (lf 4630814725) (lf 4630814725)) (node (lf 65425170161703) (lf 8412697194487219961932) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577716423) (lf 16845832280) (lf 16577716423) (lf 16577716423)) (node (lf 17249018049) (lf 999900283755282474) (lf 17249018049) (lf 17249018049))) (node (node (lf 1140957193) (lf 1035927976698888232) (lf 1140957193) (lf 1140957193)) (node (lf 1153027620231151800) (lf 9371981942711529554020) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140202833862875) (lf 7231871349203642138632) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 8191291221909447508030) (lf 3309873) (lf 3309873))) (node (node (lf 103364428988556) (lf 9150449851752004452406) (lf 103364428988556) (lf 103364428988556)) (node (lf 48933166948361) (lf 1130496974890811412) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 7453277320681902964756) (lf 131407143297191) (lf 131407143297191)) (lf 3277151)) (node (node (lf 26940786647049) (lf 8265123235300205346880) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730831) (lf 1130525563267301412) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 7010510435711887654948) (lf 1859795) (lf 1859795)) (lf 136348770959400))) (node (node (node (lf 40134926082057) (lf 8043645190834743672856) (lf 40134926082057) (lf 40134926082057)) (node (lf 136901614297241) (lf 9372062994310682837068) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 1130514570298343492) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 101166881636400) (lf 3383707) (lf 3383707))) (node (node (lf 936845489248239752) (lf 981894675969933352) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15235342531) (lf 1130494775062216712) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051105) (lf 891813890416492552) (lf 53332690051105) (lf 53332690051105)) (lf 3506491)) (node (node (lf 1564831) (lf 9371864823832450269238) (lf 1564831) (lf 1564831)) (node (lf 99739700883462732043010058) (lf 138001058578458) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355929156955920744490) (lf 7453232287984164061210) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3285391)) (node (node (lf 7315218469) (lf 9150620994035402981440) (lf 7315218469) (lf 7315218469)) (node (lf 14027448525) (lf 1103496269055787046) (lf 14027448525) (lf 14027448525)) (node (lf 2040055) (lf 909828290805055524) (lf 2040055) (lf 2040055)) (lf 981890277923356683))) (node (node (node (lf 1155211) (lf 9150503878454858579992) (lf 1155211) (lf 1155211)) (node (lf 4362592287) (lf 1035944469642133588) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956933029675162) (lf 1130517869235929162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 936853188446388286) (lf 3293455) (lf 3293455))) (node (node (lf 14295408773) (lf 1035944469373550632) (lf 14295408773) (lf 14295408773)) (node (lf 117111747322053) (lf 1130517864806744072) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589652176) (lf 7674737322161552801800) (lf 140752589652176) (lf 140752589652176)) (lf 3260743)) (node (node (lf 15235063971) (lf 9150593966940080570422) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140427) (lf 16443179040) (lf 51132727140427) (lf 51132727140427)) (node (lf 17114718439) (lf 7453367395972985421850) (lf 17114718439) (lf 17114718439)) (lf 3539321)) (node (node (lf 4228243495) (lf 954873079279550536) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 1130517867088445482) (lf 5704933395) (lf 5704933395)) (node (lf 893021) (lf 1071946878650351652) (lf 893021) (lf 893021)) (lf 112159515033676))))) (node (node (node (node (node (lf 548869) (lf 1026940571136852058) (lf 548869) (lf 548869)) (node (lf 12819243183) (lf 8486484168583169130568) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 134702523875376) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 7453277330577507614758) (lf 2105589) (lf 2105589))) (node (node (lf 9887797105876965343236) (lf 9150539907251877609496) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8523341871) (lf 9372062998708729348180) (lf 8523341871) (lf 8523341871)) (node (lf 6510321755) (lf 1130534361910591562) (lf 6510321755) (lf 6510321755)) (node (lf 3277077) (lf 909834889216999492) (lf 3277077) (lf 3277077))) (node (node (lf 1302681) (lf 1026940568519524392) (lf 1302681) (lf 1302681)) (node (lf 125907840311429) (lf 1103512759717183496) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024067) (lf 8781559980984648679432) (lf 6913024067) (lf 6913024067)) (lf 3195211)) (node (node (lf 15235113123) (lf 9371972910223507357750) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947140) (lf 138001997414432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452463) (lf 855774093314916384) (lf 140203773452463) (lf 140203773452463)) (lf 3416479))) (node (node (node (lf 1597587) (lf 1144040757645852683) (lf 1597587) (lf 1597587)) (node (lf 12953460881) (lf 1117002666804592712) (lf 12953460881) (lf 12953460881)) (node (lf 12544200348022960848916) (lf 1130534360165761072) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445881521099734106334) (lf 7674755353052736733222) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302673) (lf 9150620972045170425880) (lf 1302673) (lf 1302673)) (node (lf 175926223028272) (lf 8486529217773582450784) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 936823494652723208) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 1071978769453793374) (lf 3326247) (lf 3326247))) (node (node (lf 6107160603) (lf 1144040757645852712) (lf 6107160603) (lf 6107160603)) (node (lf 15503843527) (lf 1130514566540247052) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 855785093665898508) (lf 1892455) (lf 1892455)) (lf 3227993)) (node (node (lf 88858040197222780681601030) (lf 8265060184905422045248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 138001058660388) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 130854232637472) (lf 2056437) (lf 2056437)) (lf 109960491499560))) (node (node (node (lf 10000375941) (lf 7084369463003828371480) (lf 10000375941) (lf 10000375941)) (node (lf 12416639155) (lf 8412724216084984234060) (lf 12416639155) (lf 12416639155)) (node (lf 53332287332425) (lf 1130511271360757822) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 7453367404769078444074) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 918839882200645672) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 9372063008604333998182) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 7231889363602151653384) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473717) (lf 999906875724726340) (lf 3473717) (lf 3473717))) (node (node (lf 120958896734348) (lf 8412616117599299239990) (lf 120958896734348) (lf 120958896734348)) (node (lf 110514274869385) (lf 1103490770289606676) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040039) (lf 7453367392674450538516) (lf 2040039) (lf 2040039)) (lf 3375461)) (node (node (lf 352291) (lf 9371927879724791709760) (lf 352291) (lf 352291)) (node (lf 16040714439) (lf 1103478676869480486) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 7231889378995314442276) (lf 2007269) (lf 2007269)) (lf 954863185889493046))) (node (node (node (lf 110511187435657) (lf 9371810764144247308312) (lf 110511187435657) (lf 110511187435657)) (node (lf 1116998273120780440) (lf 9150566961834990714964) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 50033349713947) (lf 1130525565414785092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 882802289893998640) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 1117002666804314152) (lf 1269907) (lf 1269907)) (node (lf 46734143692867) (lf 134702523547656) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332287299617) (lf 1071957875511640072) (lf 53332287299617) (lf 53332287299617)) (lf 3440961)) (node (node (lf 10625612834976808763408) (lf 954863183674900534) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 120410416455883) (lf 1130514567479771162) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 7674611231267590848538) (lf 7315693645) (lf 7315693645)) (lf 3391859)) (node (node (lf 1351139265060618252) (lf 7822338331533634011208) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 14027432137) (lf 1130525563401519142) (lf 14027432137) (lf 14027432137)) (node (lf 2023655) (lf 7674701308757696561188) (lf 2023655) (lf 2023655)) (lf 1035933476740448320)))) (node (node (node (node (lf 286739) (lf 1117012563684425818) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 8412724213885960978504) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1103489672657010736) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 891813892429758502) (lf 2007229) (lf 2007229))) (node (node (lf 139275) (lf 9150566928849641881624) (lf 139275) (lf 139275)) (node (lf 140200686117039) (lf 9150593986731289870426) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321741) (lf 1130534362313244752) (lf 6510321741) (lf 6510321741)) (node (lf 3277083) (lf 936857586492899398) (lf 3277083) (lf 3277083))) (node (node (lf 100066162573458) (lf 1144034160575987752) (lf 100066162573458) (lf 100066162573458)) (node (lf 8412634141899923931268) (lf 1103472078054785036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 6778331173) (lf 1116992771199942710) (lf 6778331173) (lf 6778331173)) (node (lf 112713566560397) (lf 16442392608) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958065) (lf 1071946878649925664) (lf 1958065) (lf 1958065)) (lf 3539325))) (node (node (node (lf 872488965) (lf 1144050653250650123) (lf 872488965) (lf 872488965)) (node (lf 100067571941522) (lf 8265096220299510841420) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098999269653364884) (lf 134703463465030) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9408965512754617893054) (lf 1071947978161979430) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1433739) (lf 864791188308672552) (lf 1433739) (lf 1433739)) (node (lf 106115691421873) (lf 1035951066711900256) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364451359) (lf 7010501413119470108680) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391789) (lf 882809986475393086) (lf 3391789) (lf 3391789))) (node (node (lf 981871590588432522) (lf 7379562420672666271798) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964805) (lf 1130525561656688652) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238163494748198) (lf 909808493555613716) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440987)) (node (node (lf 100067236438178) (lf 8043735284817523802176) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449731147) (lf 1103490771363348516) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 999903577189629984) (lf 2056439) (lf 2056439)) (lf 123151745089547))) (node (node (node (lf 13221666949) (lf 8043600154838469885976) (lf 13221666949) (lf 13221666949)) (node (lf 16577405111) (lf 1026932872340865100) (lf 16577405111) (lf 16577405111)) (node (lf 48933972287513) (lf 134702925807678) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 7674755355251759988778) (lf 3260675) (lf 3260675))) (node (node (lf 5436219409) (lf 1026926274868150312) (lf 5436219409) (lf 5436219409)) (node (lf 6644392003) (lf 1103463281693196296) (lf 6644392003) (lf 6644392003)) (node (lf 14967070879) (lf 828759097586614280) (lf 14967070879) (lf 14967070879)) (lf 3408183)) (node (node (lf 6375612447) (lf 9371846809433940754486) (lf 6375612447) (lf 6375612447)) (node (lf 14027399365) (lf 1130534358286712852) (lf 14027399365) (lf 14027399365)) (node (lf 16711983305) (lf 909811792090497050) (lf 16711983305) (lf 16711983305)) (lf 3506533)) (node (node (lf 11678343306) (lf 9150593972437638709312) (lf 11678343306) (lf 11678343306)) (node (lf 53331750412365) (lf 1103486373450989606) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147495) (lf 7010555471708161441828) (lf 8121147495) (lf 8121147495)) (lf 100064887128118))) (node (node (node (lf 109961364447364) (lf 8412616101106624823320) (lf 109961364447364) (lf 109961364447364)) (node (lf 21072691226) (lf 1008922871877861460) (lf 21072691226) (lf 21072691226)) (node (lf 12765561280206010400794) (lf 1103496271203270726) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244301) (lf 909823887658270768) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 1026932871938015272) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 1103489669972656136) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 7674701293364533772296) (lf 123710025212113) (lf 123710025212113)) (lf 3195205)) (node (node (lf 10625756967207516176400) (lf 8412697182392592056374) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 8043708269824413548682) (lf 1130534358689366042) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 792718202718519322) (lf 69826438324327) (lf 69826438324327)) (lf 3252619)) (node (node (lf 3288719403) (lf 918844282260521032) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 1130500274902138922) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161176) (lf 7674728330355460833316) (lf 206716307161176) (lf 206716307161176)) (lf 1008916274136809479)))) (node (node (node (node (lf 1138821) (lf 1117015860944044043) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651750) (lf 9371954905720602493000) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995625029) (lf 1103492971191943216) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975227999) (lf 999900283486847014) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 253963) (lf 1008889886529028120) (lf 253963) (lf 253963)) (node (lf 864796144030826654) (lf 9150612001129799385178) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853197) (lf 1130534363252768862) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 936859785516154954) (lf 3277089) (lf 3277089))) (node (node (lf 48929945329673) (lf 1117015860944044072) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 1130496974353940492) (lf 1630279) (lf 1630279)) (node (lf 1603340847750594596) (lf 828753600296828940) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3293521)) (node (node (lf 11074289796) (lf 8043681241621995257920) (lf 11074289796) (lf 11074289796)) (node (lf 990906280989769924) (lf 138004682096672) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1712305) (lf 909820588183601184) (lf 1712305) (lf 1712305)) (lf 3441023))) (node (node (node (lf 1409392645) (lf 918817891967893528) (lf 1409392645) (lf 1409392645)) (node (lf 20669825044) (lf 9150539935839179931724) (lf 20669825044) (lf 20669825044)) (node (lf 14967005383) (lf 134704134553680) (lf 14967005383) (lf 14967005383)) (node (lf 17249067201) (lf 855785095679164458) (lf 17249067201) (lf 17249067201))) (node (node (lf 1695919) (lf 981884780365135912) (lf 1695919) (lf 1695919)) (node (lf 106115557171377) (lf 1144037459111002208) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913288357382577569822) (lf 7674584199774221926408) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178801) (lf 909831584239665214) (lf 3178801) (lf 3178801))) (node (node (lf 14832328845) (lf 8412580088802280210486) (lf 14832328845) (lf 14832328845)) (node (lf 48933166964745) (lf 137998641659924) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 828755799856988180) (lf 16040911015) (lf 16040911015)) (lf 3162463)) (node (node (lf 26940786663461) (lf 954868681233039424) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 1103496268921569316) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 111056580591648) (lf 2056419) (lf 2056419)) (lf 126453166161960))) (node (node (node (lf 581639) (lf 9371765728147973521432) (lf 581639) (lf 581639)) (node (lf 9076653869361651925158) (lf 9371981929517390020684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 1130534361105285182) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 1071950177185234986) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 1144019866924613672) (lf 11879456905) (lf 11879456905)) (node (lf 15235326147) (lf 1103472077786349576) (lf 15235326147) (lf 15235326147)) (node (lf 17114587295) (lf 792708307113869320) (lf 17114587295) (lf 17114587295)) (lf 3391803)) (node (node (lf 1302683) (lf 8412634131997808754742) (lf 1302683) (lf 1302683)) (node (lf 936859236700815496) (lf 1130496975293464602) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13355938164705535475786) (lf 738675007189975066) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391851)) (node (node (lf 3288686605) (lf 9150611986836148224064) (lf 3288686605) (lf 3288686605)) (node (lf 12396576851988690042896) (lf 1130512369261789222) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 792723700276658212) (lf 7986798647) (lf 7986798647)) (lf 900825487919087680))) (node (node (node (lf 221195) (lf 9371846792941266337816) (lf 221195) (lf 221195)) (node (lf 1564735) (lf 1026937270387376212) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1103503967784779846) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 882809992917844030) (lf 3211535) (lf 3211535))) (node (node (lf 14295408787) (lf 981901273039798312) (lf 14295408787) (lf 14295408787)) (node (lf 117111747289283) (lf 1103492968507588616) (lf 117111747289283) (lf 117111747289283)) (node (lf 140752589668572) (lf 7674728314962298044424) (lf 140752589668572) (lf 140752589668572)) (lf 3162439)) (node (node (lf 11208532131) (lf 8412724203990356328502) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 138000118136864) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503516619794991923246) (lf 1071957876719599642) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3449251)) (node (node (lf 3154468903) (lf 8265096218100487585864) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1130512369530224682) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 7674755351953225105444) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 981896878281670732)))) (node (node (node (node (lf 1204363) (lf 1117018059967332363) (lf 1204363) (lf 1204363)) (node (lf 4362477609) (lf 9371972920119112007752) (lf 4362477609) (lf 4362477609)) (node (lf 48933972254741) (lf 134701986283568) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 7453367402570055188518) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 647199) (lf 1026904285038542872) (lf 647199) (lf 647199)) (node (lf 9371810785588483047582) (lf 9371981937213971415130) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843421) (lf 7453178234893030866952) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 999913478834339920) (lf 3211559) (lf 3211559))) (node (node (lf 12416393353) (lf 1117018059967332392) (lf 12416393353) (lf 12416393353)) (node (lf 12027736546106405347334) (lf 1130511268005314572) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789637) (lf 7453250294686092181516) (lf 15369789637) (lf 15369789637)) (lf 3473749)) (node (node (lf 125355399856260) (lf 9150485886046581620800) (lf 125355399856260) (lf 125355399856260)) (node (lf 990906280989720716) (lf 1130496975964553252) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974931) (lf 108863999754272) (lf 974931) (lf 974931)) (lf 900803497686532120))) (node (node (node (lf 9463472261) (lf 1035911484024356888) (lf 9463472261) (lf 9463472261)) (node (lf 1396180759832092710) (lf 8486484170782192386124) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1827015) (lf 134705074077790) (lf 1827015) (lf 1827015)) (node (lf 2105569) (lf 1071957877793341482) (lf 2105569) (lf 2105569))) (node (node (lf 2214731789) (lf 100062672109608) (lf 2214731789) (lf 2214731789)) (node (lf 1153027620231151792) (lf 1117018059967381604) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025195679) (lf 7453232278088559411208) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326257) (lf 999903577189843006) (lf 3326257) (lf 3326257))) (node (node (lf 120956615032972) (lf 7527172402059630149686) (lf 120956615032972) (lf 120956615032972)) (node (lf 48933703852041) (lf 134702523645972) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 909828289731313684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 1333091880732508196) (lf 8412697187890150195264) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893198023) (lf 1103512761596231716) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 7453232293481722200100) (lf 1859763) (lf 1859763)) (lf 139646432772107))) (node (node (node (lf 79790579942186610048679940) (lf 8265006119719660945432) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 136902151184537) (lf 8265123246295321624660) (lf 136902151184537) (lf 136902151184537)) (node (lf 52233044189259) (lf 1130517868833275972) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178761) (lf 7453340386469849055280) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 1008916274136809512) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 1103475376321282056) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 909828288926007304) (lf 53332690018385) (lf 53332690018385)) (lf 3522875)) (node (node (lf 1826975) (lf 8043735279319965663286) (lf 1826975) (lf 1826975)) (node (lf 99740291179273090748661770) (lf 1130507970409906202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 828755800259641370) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3309935)) (node (node (lf 7315218445) (lf 9371981922920320254016) (lf 7315218445) (lf 7315218445)) (node (lf 123709085573321) (lf 1130517866820010022) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130743) (lf 101166076330020) (lf 16712130743) (lf 16712130743)) (lf 981890281211904064))) (node (node (node (lf 1269899) (lf 8265096191712208519192) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 9150621005030519259220) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956933029609626) (lf 134703731114058) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 104465953390654) (lf 3326223) (lf 3326223))) (node (node (lf 954846693886673028) (lf 116555346772008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125907840344261) (lf 134699301928968) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 891787498916200456) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 11476983971) (lf 9371954895824997842998) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 16845832224) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 7453376403172240179226) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 7449468967) (lf 9150539933640156676168) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 138000118513706) (lf 6107586627) (lf 6107586627)) (node (lf 25502253148) (lf 828755801064947750) (lf 25502253148) (lf 25502253148)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 155655) (lf 1035947770391609434) (lf 155655) (lf 155655)) (node (lf 16040468655) (lf 981894677043822664) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 138001058758704) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 792724799788285990) (lf 2105565) (lf 2105565))) (node (node (lf 13758505101) (lf 9371900836136794882072) (lf 13758505101) (lf 13758505101)) (node (lf 69823216672799) (lf 8412724223781565628506) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241869909) (lf 134704133767248) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 936856486981271620) (lf 3162395) (lf 3162395))) (node (node (lf 1499289) (lf 1035947767908483112) (lf 1499289) (lf 1499289)) (node (lf 125908377182341) (lf 1130534357481406472) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 936823495189987336) (lf 15504023779) (lf 15504023779)) (lf 3244363)) (node (node (lf 8338730055520019054755) (lf 1035927976967716918) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114897932) (lf 138002265882656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144045712428351662) (lf 882795691481792544) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3441021))) (node (node (node (lf 1597603) (lf 136347495776267) (lf 1597603) (lf 1597603)) (node (lf 105564995960976) (lf 1144024264971468872) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544200349672429617172) (lf 134702926594110) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445881521099734106302) (lf 8191264187117543702566) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1433745) (lf 1116976278525526040) (lf 1433745) (lf 1433745)) (node (lf 175926223028256) (lf 1026943867457142880) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 74772696530952) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408169) (lf 7305793463174249873470) (lf 3408169) (lf 3408169))) (node (node (lf 10404368998033136959498) (lf 136347495776296) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1035941177416278210) (lf 1130517865075179532) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61029808365607) (lf 909828289194442764) (lf 61029808365607) (lf 61029808365607)) (lf 3277145)) (node (node (lf 88859811084653856798556166) (lf 918839884214009920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 1103486373316771876) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 909831583300042784) (lf 2007267) (lf 2007267)) (lf 116553870016523))) (node (node (node (lf 11074117765) (lf 7379517368183718068248) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091751) (lf 1008918473831350348) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1130512370872401982) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 882798991359115306) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 954868679756480552) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 1144050653250650218) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 7305676339897124077576) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506485) (lf 1071964470836396100) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 8486403093894271664182) (lf 1302559) (lf 1302559)) (node (lf 14027399367) (lf 1103496267847827476) (lf 14027399367) (lf 14027399367)) (node (lf 1892553) (lf 7674755343157132083220) (lf 1892553) (lf 1892553)) (lf 3391845)) (node (node (lf 876587) (lf 8412724209487914467392) (lf 876587) (lf 876587)) (node (lf 16040845519) (lf 1130500274633703462) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 7453250307880231714852) (lf 2007253) (lf 2007253)) (lf 981884783653765174))) (node (node (node (lf 83572548509828) (lf 7527172385566955733016) (lf 83572548509828) (lf 83572548509828)) (node (lf 136352328261784) (lf 9371927890719907987540) (lf 136352328261784) (lf 136352328261784)) (node (lf 12765570287955625001034) (lf 1103512763743715396) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326217) (lf 7453376415266868084784) (lf 3326217) (lf 3326217))) (node (node (lf 1466515) (lf 1144024264971190312) (lf 1466515) (lf 1466515)) (node (lf 46734412161093) (lf 138001058430984) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 7231979435594699227144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522881)) (node (node (lf 10625756950164884619280) (lf 9150539923744552026166) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410282221763) (lf 1130517866014703642) (lf 120410282221763) (lf 120410282221763)) (node (lf 893029) (lf 765696604954247194) (lf 893029) (lf 893029)) (lf 3424627)) (node (node (lf 1351139264657915916) (lf 8043699260418551283784) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 15101206733) (lf 1103512761730449446) (lf 15101206733) (lf 15101206733)) (node (lf 16577781943) (lf 855774095059959844) (lf 16577781943) (lf 16577781943)) (lf 1116998270033264704)))) (node (node (node (node (lf 548883) (lf 1144034161448697946) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 8486511190180933402696) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1130511270421233712) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 909828290939273254) (lf 1810621) (lf 1810621))) (node (node (lf 253969) (lf 9371927857734559154200) (lf 253969) (lf 253969)) (node (lf 140200686117023) (lf 9371954915616207143002) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 134705073340504) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 108863999901766) (lf 3178785) (lf 3178785))) (node (node (lf 1253401) (lf 1026943867054456872) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 1130493675819008012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1035953273856082082) (lf 909804095509102604) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211601)) (node (node (lf 6778331173) (lf 1144014369366818870) (lf 6778331173) (lf 6778331173)) (node (lf 121510062301381) (lf 134705073340448) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040730801) (lf 101166210138144) (lf 16040730801) (lf 16040730801)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 819738698689347608) (lf 1409359877) (lf 1409359877)) (node (lf 2523172) (lf 8412670172889455689804) (lf 2523172) (lf 2523172)) (node (lf 1098995421161226388) (lf 138001998348358) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067257) (lf 828759099868315690) (lf 17249067257) (lf 17249067257))) (node (node (lf 1695883) (lf 900819985864507432) (lf 1695883) (lf 1695883)) (node (lf 106115691389105) (lf 9150621011627589025888) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 7231862342004387381256) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 7453376422963449479230) (lf 3440941) (lf 3440941))) (node (node (lf 10403094669) (lf 7822284278442500816950) (lf 10403094669) (lf 10403094669)) (node (lf 40136939708425) (lf 1130534357749841932) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007367) (lf 7453223277486374420500) (lf 15504007367) (lf 15504007367)) (lf 3473755)) (node (node (lf 126455515504802) (lf 8265096213702441074752) (lf 126455515504802) (lf 126455515504802)) (node (lf 6375989319) (lf 1130512369127571492) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 936857579513495584) (lf 2023651) (lf 2023651)) (lf 125351036780555))) (node (node (node (lf 13221798021) (lf 8264961083723387158552) (lf 13221798021) (lf 13221798021)) (node (lf 12819292339) (lf 9371972922318135263308) (lf 12819292339) (lf 12819292339)) (node (lf 66526426865689) (lf 138001460691006) (lf 66526426865689) (lf 66526426865689)) (node (lf 3285391) (lf 909820589123387434) (lf 3285391) (lf 3285391))) (node (node (lf 9731940489) (lf 1035933474257109032) (lf 9731940489) (lf 9731940489)) (node (lf 13356277955) (lf 1130488177992351752) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 7231916385199915925512) (lf 140202699612367) (lf 140202699612367)) (lf 3424567)) (node (node (lf 4228112411) (lf 7822338321638029361206) (lf 4228112411) (lf 4228112411)) (node (lf 114912455598217) (lf 137999044313114) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040009) (lf 84668301180954) (lf 2040009) (lf 2040009)) (lf 3539301)) (node (node (lf 11476942986) (lf 9371954901322555981888) (lf 11476942986) (lf 11476942986)) (node (lf 53331750412361) (lf 1130507971215212582) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 7231916400593078714404) (lf 8121147447) (lf 8121147447)) (lf 1116992772475125814))) (node (node (node (lf 109961364504713) (lf 8486403077401597247512) (lf 109961364504713) (lf 109961364504713)) (node (lf 172627486654490) (lf 9150593983432754987092) (lf 172627486654490) (lf 172627486654490)) (node (lf 121510733373595) (lf 1130517868967493702) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 8191264192615101841456) (lf 3260685) (lf 3260685))) (node (node (lf 5704458261) (lf 112157300195368) (lf 5704458261) (lf 5704458261)) (node (lf 97926090784102505085681668) (lf 1130511267736879112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490641) (lf 855758701897170952) (lf 141302345490641) (lf 141302345490641)) (lf 3227973)) (node (node (lf 1335331) (lf 8486484158687564480566) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 134701180551200) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833871) (lf 909828290133966874) (lf 61030076833871) (lf 61030076833871)) (lf 3375481)) (node (node (lf 3288719399) (lf 9150503904843137646664) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 138001058709546) (lf 14027399313) (lf 14027399313)) (node (lf 25233924214) (lf 882795692824231972) (lf 25233924214) (lf 25233924214)) (lf 1008916277022687304)))) (node (node (node (node (lf 1204357) (lf 1117015862219309152) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 8486529204579442917448) (lf 1450033) (lf 1450033)) (node (lf 51132995624981) (lf 1130514568956166192) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826438225983) (lf 1071957877524906022) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385035) (lf 9150593950447406153752) (lf 385035) (lf 385035)) (node (lf 1144019871287656622) (lf 9371972930014716657754) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1810651) (lf 7453115184498247565320) (lf 1810651) (lf 1810651)) (node (lf 3293473) (lf 111063023157322) (lf 3293473) (lf 3293473))) (node (node (lf 48930482233353) (lf 1144037459110920232) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027628456416746422278) (lf 1103478675124649996) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603336999258325028) (lf 7453232280287582666764) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342673)) (node (node (lf 15302172834) (lf 8265042170506912530496) (lf 15302172834) (lf 15302172834)) (node (lf 936861435992506508) (lf 1103473179177041956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248690353) (lf 93464394285088) (lf 17248690353) (lf 17248690353)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 954846689523728408) (lf 4630618117) (lf 4630618117)) (node (lf 20669825044) (lf 9371900864724097204300) (lf 20669825044) (lf 20669825044)) (node (lf 1827027) (lf 138002669437008) (lf 1827027) (lf 1827027)) (node (lf 2105593) (lf 909828291207708714) (lf 2105593) (lf 2105593))) (node (node (lf 927837191354318986) (lf 1008906378532012072) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 869299194305118384) (lf 9372063005305799114848) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321435) (lf 738665111585325064) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 8191264200311683235902) (lf 3244337) (lf 3244337))) (node (node (lf 12684796045) (lf 8486367065097252634678) (lf 12684796045) (lf 12684796045)) (node (lf 48933703852101) (lf 1103472078591655956) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 7453250299084138692628) (lf 16577781959) (lf 16577781959)) (lf 3211615)) (node (node (lf 22542605918217) (lf 9150539929242110165056) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 134701180977188) (lf 14027448519) (lf 14027448519)) (node (lf 2056403) (lf 114355115524128) (lf 2056403) (lf 2056403)) (lf 9329000488))) (node (node (node (lf 1122313) (lf 7379562404179991855128) (lf 1122313) (lf 1122313)) (node (lf 106115288719513) (lf 1117004865827848268) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426767385) (lf 1103490773510832196) (lf 66526426767385) (lf 66526426767385)) (node (lf 3514795) (lf 855785096081817648) (lf 3514795) (lf 3514795))) (node (node (lf 14026940553) (lf 918844280247222312) (lf 14026940553) (lf 14026940553)) (node (lf 13624729795) (lf 1130493675550572552) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161129118) (lf 855785093397463048) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440955)) (node (node (lf 12819095707) (lf 918834386655871030) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1130500273828397082) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 6272640667264605274138) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3441003)) (node (node (lf 7315267627) (lf 9371972915721065496640) (lf 7315267627) (lf 7315267627)) (node (lf 12396644407632502292496) (lf 1103492970520854566) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114800375) (lf 855785095276511268) (lf 17114800375) (lf 17114800375)) (lf 954868683447631936))) (node (node (node (lf 352267) (lf 7822338305145354944536) (lf 352267) (lf 352267)) (node (lf 4362592311) (lf 9150611997831264501844) (lf 4362592311) (lf 4362592311)) (node (lf 120410684874907) (lf 1130525565549002822) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 891817192172601406) (lf 3244303) (lf 3244303))) (node (node (lf 10268876933) (lf 1008922871206674472) (lf 10268876933) (lf 10268876933)) (node (lf 125907840311491) (lf 1130514566271811592) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564942032) (lf 882780299661443080) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211591)) (node (node (lf 11476967587) (lf 8486511180285328752694) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 134701985955872) (lf 1679437) (lf 1679437)) (node (lf 13503584176538449985582) (lf 7453340374375221149722) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473785)) (node (node (lf 4228243499) (lf 8412670170690432434248) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1103492970789290026) (lf 6107603027) (lf 6107603027)) (node (lf 2089211) (lf 936838888352776228) (lf 2089211) (lf 2089211)) (lf 1008918476045942860)))) (node (node (node (node (lf 1335435) (lf 1144039658134208523) (lf 1335435) (lf 1335435)) (node (lf 3288670225) (lf 1035937872572366920) (lf 3288670225) (lf 3288670225)) (node (lf 12544200349672429731908) (lf 1103503966308384816) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1720444884026638398) (lf 7674728331454972461094) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 647215) (lf 9150611964845915668504) (lf 647215) (lf 647215)) (node (lf 1144019320927797406) (lf 1117012562409242714) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832804045) (lf 101164196823048) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 1071971072872398928) (lf 3227943) (lf 3227943))) (node (node (lf 101715094446217) (lf 1144039658134208552) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736546106338197510) (lf 1103490769752735756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789605) (lf 765688908372852748) (lf 15369789605) (lf 15369789605)) (lf 3490133)) (node (node (lf 15302172804) (lf 9371846814931498893376) (lf 15302172804) (lf 15302172804)) (node (lf 1695823) (lf 1103478676735262756) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 111063023042592) (lf 811091) (lf 811091)) (lf 1008889888743620632))) (node (node (node (lf 10000343173) (lf 83569997578264) (lf 10000343173) (lf 10000343173)) (node (lf 170432221659191) (lf 981896876067078220) (lf 170432221659191) (lf 170432221659191)) (node (lf 2023647) (lf 138003608961118) (lf 2023647) (lf 2023647)) (node (lf 2105537) (lf 7453340383171314171946) (lf 2105537) (lf 2105537))) (node (node (lf 3288473613) (lf 1116992771199516712) (lf 3288473613) (lf 3288473613)) (node (lf 1153027620231119024) (lf 1144039658134257764) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321423) (lf 7674593206973476683784) (lf 15101321423) (lf 15101321423)) (node (lf 3375413) (lf 7674737355146901635140) (lf 3375413) (lf 3375413))) (node (node (lf 120958896783508) (lf 7822320307239519846454) (lf 120958896783508) (lf 120958896783508)) (node (lf 12101460473106039078920) (lf 138001058529300) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892581) (lf 101165002588180) (lf 1892581) (lf 1892581)) (lf 3408225)) (node (node (lf 1333088032240467976) (lf 8486484164185122619456) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972619) (lf 1130534359360454692) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 747687704002871332) (lf 1728691) (lf 1728691)) (lf 864791188308672523))) (node (node (node (lf 79791760533807327459983364) (lf 8412580072309605793816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105565532897432) (lf 8412697198885266473044) (lf 105565532897432) (lf 105565532897432)) (node (lf 52233044189211) (lf 134703328460868) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211529) (lf 855780692129726512) (lf 3211529) (lf 3211529))) (node (node (lf 1220755) (lf 1026930672914726952) (lf 1220755) (lf 1220755)) (node (lf 15235375299) (lf 1130496974085505032) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 936849886690279432) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)) (node (node (lf 14966841503) (lf 8265096208204882935862) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385855918090) (lf 1130511268944838682) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742821) (lf 7231889373497756303386) (lf 7315742821) (lf 7315742821)) (lf 3342703)) (node (node (lf 3288637453) (lf 1116998268758081600) (lf 3288637453) (lf 3288637453)) (node (lf 14027448521) (lf 134701315194918) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 999900283352629284) (lf 17114783975) (lf 17114783975)) (lf 1008911876090232839))) (node (node (node (lf 1400971) (lf 8412670144302153367576) (lf 1400971) (lf 1400971)) (node (lf 69823350956087) (lf 9371981933915436531796) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224362949183415074970) (lf 138002265997386) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 999903583229689918) (lf 3178773) (lf 3178773))) (node (node (lf 12282175635) (lf 1117009263874179112) (lf 12282175635) (lf 12282175635)) (node (lf 125908377215173) (lf 137997836812296) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 7674755336560062316552) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 12013854883) (lf 8486529194683838267446) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710789) (lf 138001460477984) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 7674755346455666966554) (lf 17114718415) (lf 17114718415)) (lf 3219847)) (node (node (lf 7449600047) (lf 9371900862525073948744) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 1130525563669954602) (lf 1745107) (lf 1745107)) (node (lf 2105595) (lf 7453250308979743342630) (lf 2105595) (lf 2105595)) (lf 981901276328181844))))))
set_option maxRecDepth 524288 in
private def p33341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47408d856f0c8a1974347816515a63fc459a456f80a607cc2fb86730d3602841d683b1204a06e47fc856f0ae624a2812c5f915ee3c645794ff180a606e48124fb78c9e07cc7e685f7206a40dc7f8815b1f2609245a9829716e60a840a4903b021a043c08e8adb00a23eda81dcf930c06180481cc0df027d3fc6038807500ee2d4c5e181571fe140de0648b72a06b17e41d683b117b23c645ea5033845e3cec13650318f221b4a7ecc0c5017e3f647d28acaa05f02cc14f502d8bf2020478c837116420e2c637502b819203145695029845e409e7ac85ee961f074c5875025805e0172360c6c1045d408e5ec852b18d519ae3bf866aa04308e47ca501f8bf22d4c5b2852b1e322d82770c5a10bfa3b843b1501d8cb6187280dcc6f087a322a7d3c5150b423e9c3a2400d82b610f45ff846302a201e40298f93001a028405c80cd018a2fec56f86498692404a006c07900a619d433b86490c961a2434f81a7001a049a7efcfdf0d3d40660298ff8a02f052405080850ce61df433450158092022a809c6030c02403c0349011823204fa807c6030c0200f401f8142a01b00b43288061034e197400886450dea0c627d2c3b51f49402e1d683b118d53f7637f86538142194c33e46518d361a8c32286510cba1bf47ee50098c96401e33b80a0a00b028433986770c8a192c32e86f91fbb3f7403050038eda1be2800c4d708853ffe351873d0df93ff6029805517a93fee0b781d09ff305cc0d34ff798263fd62958ff49f4b01ec2fc8fa49feb0b2418f4ff38a560c627f8cf6f0416008c0e84fef8bf20eb41d88fed982e3c646094feb8aa60b2423183609f2701f47c94fe99e3231da7f3cb611e322d927f2c0411e053f8e01f80669fc302041da80b69fbf1db433b46bb8ca21aea7eec00506313f6e03a807716a93f6606680c515f53f5e02381949fab00f47e9c54700d53f4608780669f9f01747c8c0a11f2219727e6c15b1f991a363ad868c9f9b180c10785ff0bee0a6c14f824705813f2e128829e9efb180c2ff85f7014a3df27e4c34106193f1e292831e9f8b17dc1578247052d3f0e01e811d00cd3eb67d6869a9f831df434d4fbf8efe1a227dec17703a13eee3be86f498870e8c02a8151014219dc32586f9062d193e3278c429f731a3c0b34fb782ca02847dacf910d1d3ece05282268c9f193c7d8c15b0bee2d36124829e965f055c7b7464f833e300c30186010bee029c05881eb041e08145f48c2503a607545df8b2f008e092414b82a1172a193c5838067032a047c0118f6f027d193e327810f02222d347ccc0df0219193e0dc80c91f32059434a864f0d7208827d7c6030c0204fa7d6c77d0cb93eae3488fa98efe1a027d3c7910ec5067e03f819e9f4b0e2c1b84f0b81023c2a7d1c6510d453e8601e80669f3f1e4c3aac7850ea93e7608d810c9f371a8c05086510cf53e4e2fc8f92833f082c0e64197832e00640cf4f99828e17e40a48b6d1f2f01f47c94f9582e606927c9c0e502593e463be86729f1f135c7c6c4d902d13e2e2fc83af07563e2663c8f1919093e1e08f813e9f0b17dc7c1c0a5014e0a7a7c0c17503593dfe0ba81ae9efb0b0414d4f7b8b963d5430d4f7980363dde01381949de7010c7794f75819e01aa7b9c5d11ee3186c32dc78f0cb61e063c085fc9edf17e47b6c07d02593b4e2e58ed29ed70b3c30085ff1dea0c9c1e184f08533172c2f74297853202c414b4f698bee084c2c380b305353d9e318857b0c4d1b462e382fb093e10aa32cc6590da13cee79d86d29ecb171c2fa417f82fe06042e04f2384e6128c791465788421c7c2f886570ef13d8e7a38f558f1e196c7aa4f61810e0e727afc4211ebb1c7c32b86c704613d6e2e5861c9e5f3cbc3694f598ee23d5e3c286c08cab1dcc32a86e505493d563b785ec9ea70f2c2cc4f51845200a27a7c0ed04613d362ee85c30c7609642fa4f4b8b9617c27a4c17900511b8632d86e09e8f174c30e4f4582c60a9a7a1c65b0dc20a9a365c7910d953d06273871b0f0a1cfa79fc5c707fe128407c842c8d871b0c15386550dc93cf63c78f3b8f221afa79cc2311e1f17f478786c29e6f068c11e47678ece168279ac3e90b313cce2fb85d70c4d3cc602581988e531e443944f2f8f221dba796c6550d9e08fa795c7750d853ca615e8f27844a088c05b4f25804600942874f23810e0502790c2730c213c7e10481ca9e3b005c012830a9e3703540334ef985ae3be278cc081077a0b5c1ba4f178d361df435a4f158bca0c9a297c3270a5e14dc2e04f13815e00a2788c5fd0e923c3e3ba878682f305e40bd85c09e1b02045818f0b877e0dd2784c3c7016d3c1e24d83988e6b1df439a4f0589360e72781c35300d53c062e185d70be93bfe06a806a9dfb0d440354efb8efa1c3277cc081077a0db2277c4ef09da184277bcaf708c62c0a776c08105a23bb277ac3b706820b3c1934ef381ae0d3c0354ef18772135a777c0d7069e01a2776c389076a0db2775c5fd054a1e0c3c286e29dd316dc2d482731dcf128c3084ee589120d642b08ee388ce17f43948ee18f221e0276fc20d03993b762f785151db71dc43a3c7850e8d3b66244856903c617f435887610f113b5e24d86109dab12241ac846c87bb0f741f680b69da717bc30d876f1da31e443c74ecf8b9e17c2202c403080a00a2766c27704d5) (ReplayFast.packedGroup 6 0x5dc1ba8bbb190206dc01883ad1f360284292852b0ce631dc3be8b1c80b30ecc87b8f93028e02cc05580510bf201645ad8b5316e63f6c5aa904f0142154c78c83750cee407c5b082c305a21db45af86f921912dce7c98147016602c4055805103a242a4859802702de2c245a88073005a06dc0508f9b0ce61494295877d16c22c7632e90e680b30ecc87b814700a201d405086770eda1be402c8b1d0cf21d6c39d815b016202ac5c1861716e6118c0e68bf8970702c405581cd17e12dce0a384b4963b02cc05880ab00a217e41ab8375004e0b0c16881d117e62f0c87e864a80b30ecc87b814700a201d405086770eda1a7c37c86750efe1c1434486730efa19a40ad80b3015617e487d8f1906e20dd41bb82c31fe60b441e58fa516e62c4402c8fc2962301d45e98b110066021202cc07500a214ac7fc831900b20cbc80b8b1c96e701445b98b85170643f629590c89fe702ac05985f902b60ecc0a3805100ea028433a877f0d121c1487d837505863c6433b876d0df243f45b98b8b170a0ccc7f950fd815617e4059815b0766051c0288075014219d43bf86890e0a43ec1b883771e3219cc3be870d04d2312c62384e106660f4a87dc0750766051c1348c4908c643ce2a990f2a1f309a45bf50f782b63e4c05880c301762d3c5bf8b0b215243d61348b749f373e6c0d350f386c243c60078126a1df17e41d683b1217d06a678b81a8a1db154c5f850eb83de02cc05885f70b0e14940d38f179e2e0882874c1d116e9439e193832900c11d963c287650b4143961348bfe92e709dc4b950e38bf217dc49882831389438602881b70062017286fc0b3016217dc2a28586a1bb2cd435b50db9f22018a831c0b1015605bc0b99062a1b314942c350d7980642cc5df50d583ee07b460550d3816602c42fb83a9075a31dc64a90d18a76161a867c3b321863e2a866c1ff1805432e15182209f0302c47c050c9865e0c62863c525035d431627083d8a18702cc05885f7208d43061d98f8a92e717e42fb827d12e542fe5c38f19170942f62c68b94a1771d6c34a81649f6b02847da816aa173028485bc6730efa1ad411050b58542089a61dc11718752e865d08bed1f7b01fc7de5079849241e2858d0b116d942ce0bb909ca16309a460146ef8eda1bba857c0df207d42b636f86fea15705245b950a980f60732853c04702ee0652852c67501413bee05083d91df619ca851cbed214309a4605509f80fe3c7a84ec07f039d426e81b8164a1332cd433646a98d521dda847c29920cf1dc4360c7850d81417e10e82a8a08708040e84faf84fa0a925adcf930be11e4e3c986d58f0a1b52598d0670dc517c682f85f1211e2d5c5988acf03722d6c1258b52966342648478faf166217fc01f8067014e035c8218598a133041c82f508f9f5e2cc4847803f01aa425608c8066a11f2b3c84a9061211d08d67ac8234a12f1c5c36f8670a12b423c2fb9093840a056c14d508f9f5e2cc482f85f10c0216942dc85ad0b6e423c12a8b53036e037c08d8b51009603f421590918a42065a847d05f04962d6a846c0d1044d422e3b986e48ca7194c38b508984fa40ca7d7c0ed1f5d3c7e0be8f1ea0e30cbc5af505f8c06180482f9070a10f080c0d650858bde420e2fe87710f0a1e0a354c7610d5206f283ec6c520f71d84354505f9f26417a83bc75b0cf1417e83b827520be41ec83e508184621b24374877b053141fe81382309fc702947f1507da0ee417c13a86030bee17fc06f810d02ba0af45a78b6b20fa41fc5b6858f16ce138455a828312f141fe5a785f70c2e2ad426f8b68a0fb18042ff84f4a0f7180c2ff811b0575195e1fb844f090e195a83cc5f7055e0a5a83bc5f1031640ca839c4fb09ad3ede7db8bc68e571e143954f438b9e17ba369cf430da51dce3ba8772a0db19ec05045f18bee24a430186010bfe41b413a827d0506234445e82bb04b2095c493883f0b9641cc11886c90dd21dec2f8845508ae244c471907587d613ea839c6030c0203b4838cf93027d41be7c98b4ea0db419483482490bee24a445e85d320d708fc83386cca0d33e4c5ad471b8f0a1c6a833c7850daa09b2832cf9316b9418e0e88bf0a0c30abc5ad505f8bee417c13b828313c1417e2fb898f04fa24e282ec2a50dc31b84369505b87ce166282ccc49075a315282ac07d20a9415e0ab829ea0ab073c0e6802301623dba7c9c1551f25414e141826c8f1f1e443c78f5aa0a31a043bf865ea09f2d542a98b649def3bdc56744ad824a12b45b5504d877602da825c1ed03de2f0a821c03f208541260708b2ea08f14d42c350458bee097412d8296a08717dc033806d0152151c2c3503f82b640fa820c3b50b3140fe124810ca07b173c8144b0f8ade2c3c58a503b8bfe3d4a81cc0cf00cd40b606b835300dd40ae1d883ad074e0e7c816900b164a31ec1a48f75807a3dd2325c5f917f23c645fa464580a607cc05086770c961a7c33986450d6a17dc7ca8239052e3f7e15082209f8717e41b8902d06ee00b40424f8582e614ac0d54b3b80a63e540d4852b17e915ce7ef8f948adf077c0ea8b9c817f17dc0ad8249052e3e1414f82a1041615bc06480bf20563f0c585456f9f263f6c30186010ade2dd42b9810f023a046c56f8b3b02ca3fc481bc693166b1db4330456f9f26180c300856f0ae740e4086456f821e)) (q (ReplayFast.packedGroup 6 0x2041e080b7044a3df288bc58b08c6440c30085f9222602041e0837106ea0b0c168839d0106445c0f5821318863f9a88bc463222602042fc83c106e218041ba82d1073a016404380b6a22731241099112a22b0fa405b51139f6230ca881c269220643a476fc07f1dbd444603f820d03a2009c2fc83c106e9440e13481250b160ebc231807500b218042fc90fb01020f041b88375004e0b0c168839d0106440c6218f81041a0742621c075018e0ccc621510383d607c405b81d101a22fb287dc051170e2fe463d80c300fe3c7c10681d106662f640bb81fb176643e605081b70062051e33b8b3500c101667c98147018a02ec063805916ae2c245b38fa50b1e43ea869d0d11826163c63750b78b2a305a7f5cb2d1f4a322a7f3cc5318962c6c23190b69f032ffc58a8bfb08c63e945fc4059828e0314061805916f23e047e28b7c9f03051c0618059213e43e45ba414780b23e4c05980b10bf23fac0a38b611e32434487d414782ba016484f81471fce02c40598feb2216193c0fc8f811f8a2fba0a3cfe700b23e047f590d322063e4c84f8fdb028e0144050815b0cea1dfc38286891fb6051c2fc8127001e443c1348c4718aa3c6487a8c48a21f19e43ad873b17e22dd45ff8c030c2e12c426f8bfc8cfb19f4050510da13e2fd48689106a217442c0fb81f9188e434462a510ba13e2fc45fa90d12199440e0ae9102a2132fd41348c46a20f192c1d68c02a17f433485f510380b23fac84f90e902b609a487f50d3816602c42fc9103218231dc8698fc2a20743442c78c77074a31ba7c4c5f91f1143fe2fc8c4718a63c642318c48a1d3192c2318bfe9fd73e4c02c909f1fb6051c0288fe721d23fac5b68b55220607e405050bf97e207e462a4feba1fe43a47f38f9300b2427c7ed814700a2056c85f8bf118aa07e405086750efe1c148838feb1891441e7c98059213e3f6c874814700a243fc7f38c5517e207e405080b3016202ac2fc910586ea431c1688c44896b185c25a50ff80b23f9c7c9909f1fb643a40a38051219a028487f9103a1d23f9c02c8f93016602c405585f921f60dd486382d116bd43fe87f8f9300b2427c7ed90e9028e01447f390cd014219e43ad873b04d2300c5fd8b75220605745ff861709c212c2881d0ff1f26016484f8fdb21d2051c0288fe7219a0284339877d0e1a02cc05585f917f62dd4199815d17fe118c2708bf907a644061bb8370a1ff16547c050fb80b2427c7c990f796b6413c5b650f58aa60d82877c27702c943360fb90cca18f19dc3b686f90586009c028832f218e0c62875c6030c020502874cfe700b2427c7c983b116da300c327826918a93bee2708efaa1cf3f1461f50c3966a1c427c0c0591f02430c7e68c0aa1a317dc86850c39f263e045ab8059213e09a45f64f8180b2430c7c0500580a2401285ecfdd06393e067c08b9500a23e4c02c8f811f9a427c7c58b7f1fb6051c05980ab0bf242f45ba855321de028433b876d0df209a45b28f1906ea2d84838c2c305a241c418b50bda1ea17c27e1cf1919013e0602c909f1f863f347c58f80a017402c63c83a919093e0602c909f217a045c5fe81d31f0142fe0ae8c52a17b016484f90bf2179433e0418140a17f014401881bb00ba19843b686b72196074c5f850bd80b2427c7c990bd217e2ea285ec059016242f2864c67301413e0602c815d17763e0461f50b79f4a31227e1c059219e3e4c02c909f1fb6051c05880511f9a3e2c85b81bb1f8642f485fcb5104d22e7285ec175035e14fc0cb4fc39f862ea285bc0a10ce61df435a909f177e432c0ba81ad049630a27f3d0c300b13f0e6148f8184963e027c5d0d503e22fc25dfc0a10ce61df435a90cb17e2074c5d440599f2602c4055815b00b22d4c5e781cd0ca709a45e14059816201640ae80ab00a23e2c3298b9101863f0c2c68c21054643ac0b78173177d3f0e329805902ba06e42c68c20977f07445ff4653977e02cc05885f700b2161c2928f93028e02ac02885f91f86194c5a780c31fce3fcc0e8802702de0dd47cd807916c93fce7ed8b5502e63e6a7f3c5f907560ebc7f346539f862efc05980b10bee01642c38525028e01442fc80750ca63fcc85b8f9b07560ebc85f50b7818a031c5bc858f17153fce05880ab02de05cc8744653818601d47e18f8b177e01640a380510b1a3fcc329906381420a8c85b4ff3816602c42fb858701560eac1d78fe9054643ac0b7817303a2192a7f4c53318253f0e02c856b03723fa42c680c30b16194c1d28c1a8ca73e4c02c8ff300ea15ac7f48bbf028e01443298fc29fe716345ab4fe9a17a2de27e1c0b30bee02c402c85870b1a14cc2c58c131836138419983d89f172efc05980b10bee01642c3852502b605740a3805120ca2dfc8318c5300ea030c7c58f9b037216346054f8b8bf20eac1d78c491e32311a5dfc0b102b63e4c30186011f1607ec0fa8bbf17e13e2e058815b1f26180c3008bcf03ee2f0c5dfd0a9028101660ad805916e72dcc0fe81ff179d2dce5f481fb18a9016687b815b02ba3e4c0a380b10156014402c8be916da2e5462a8c951f1601d405086730efa19745b98c0303a205dc5df90e1022e324a5b9cf9304d22db202cd0f702b605747c9805917ca314c5b58b7321c92e0e7f48c8096e73e4c5b58075028e02cc05880ab00a217e40e8802702de) (ReplayFast.packedGroup 6 0x12b688183c9192a19ec5ff8075024617dc5888c21037224a42568644962301642fb8205187e0a6a33dc07500b201442fb807f1e3e082c5f281d1053e07f40b7817704722eec0db81a50d461cf433d91290141149e1e48527213e4392293c3c921ca0f245f29103192a0eb403a814f00a211842328b0f184206e429345298a560c7a293c07f03fe073c0b781771f362eec294852703c23b82587c07f040207321e4c05907922c3c588826921fa030c05d80c71fce083c6078fcca1fb2c3c88183c9162209a459281f92182054403a8051014219cc33b877d0eda1c3437c91171f9a302c87f90fd03aa3f9a88bd10321822c3c1e48b1104d2445c59250fd8102014487e511780b2080c7d8807502a207e488b8fc598963f1461b51178406014405086730efa1a3c2fc8f1900b2447c0289101814219cc3be870d0cee1db437c808121fb17e419983d506ee0c5c1618372a013030c5c54b11961e0f2458882692012031405d80c71fce08148805009a2060f245878b1104d22c9404085f9016a0dd416882c303d63c64860815100ea014405086770eda1be487e8205226a40242958fb6a1fb440c592805121fe2f3c87e8c4496230f2402c8b11018603140639101181f3ec45c54b11961e440c88d8b2503f217e41e48f19010243040a8807500a2028433986770efa1db4334869f226644d488b91211f4a3bb41da837106ea0ddc1618c0f0a562c4288bd0c100ea054459281f900a2028433b876d0df244e42959116a2732f3c7dbcfb7179544d65928c4717aa44e46095133a206430403a8151161e446c59281f900a2028433b876d0d3e17e41e48f1900b23ec489a807502a207e402880a12266315289dcc4705360abc6175135a24231ba899c6730efa1a3c02c9133223f447c2708b8498ab01642fb8bcf18aa0a6a899c6770eda1be42959112a25f08e414f4fb181023ec2890c1f900b201442fb8bdd189605cc295829f047206aa88fc5f7188e0a6c15081691709446e1348b0ea1d30b44068839c9f630ed458ec0d9016d2c3e02c85f7161e2c7484f8bf11887083c7e54b1da2062c3c59283c9010243040a880750bf22c7462180b503d6082c100837521fe2f3c60582d10a5603140dc911b1889310e58e8c43079131561578bca988702040e64b258c9e315258ecb0f17e22c748818c03178607f45878bf121d20f2404085f9016a08141ba82c305a2310c88f4b1d9f622fba587c3c90102440c860815100ea01442fc8b1d016a07ac1b8837506ee009c00d82c305a22c9484f820321d22fcc5f68c4300660cbc0628f810142020c339877d0dd60bc4587851103312c961e480810bf22c7405a8375004e073c5925101a2423e9460d50c78bfe1662634c05117d231e46128c69037200cc1978060964b0f2404085f9163a02d41ba82c303d6440c8748c0318862c9405d8f80963b0f2404091032182054403a80510bf242dc58e909f21d2433405091011dda0ed45f990c706e9440684f8bfb0666430403a815100a2433405086770eda1be4339877d0e1a444c29280810bf206bc013837306ee0f5285bc08100b202e405d80c71f0202dc1da90a9164d2c7688183c901022c740e68b25a206430403a815104ea2dcc02880a10cee1db437c86730efa19a42fc83c9010243a45e1852b22262fec7c083b5005a44040424b1d8102073460143c988c6440c860815100ea321458e83c917f242dc624820f040a2c9489d50b788c60f2462dc26917f10f2688190c100ea054458e81eb00a2118c1008c17018a0284339877d0cba02b478f8bd9037232141058c490c2e0f242bc852520463bd462d803300c20cec63f4579814219ec39e875d0af12c960618b86963b440c2318c85163a2fe40fc83c92182054403a8051164a028406290b6964b440c2318c85163a2fe40fc80590bee19dc3b6869f04d244cc6244b1da206118c64290c102a201d4592912f16392c9605d90a916490f268818463190a43040a8807518f6031c1e4913517f209a4624820f040a44ee5ec8c17227306e432251358bfe08042cc43c988c631ec0639103190a43040a8807500b201442fb83c9163a2fe40fc80a10cee1db434f913504d244de7e58c48a26b07e402c85f717b209a4624829f053608e48984b1d80a201fc78f81d117b2009c0b7817703fa2ecc05081b7006219cc7cd877d0a4a2c7481143c988c631ec0639103190a43040a8807500b201442fb83c9062a44bc5fc81f9014219dc3b6869f04d243fc899c29f053608e48988bd9048e30ca898c0511f2a06e461982af182d44be057910308c63214860815100ea01640288f1f03a22f64011816f02ee07f45d980a1036e00c433986770efa1db432e869f00ba0694087912d84720432895c3c1222944a60a48b90a24f06e478b5123874201441649122a24b0144891c33306313c5e78b8f94987f0abc61f50f980a23c7c0e88be502ee07ec87c8bbaa01301441d79009181d448606280bb1631303e02886f90d3e0c641978bd3181e05cc0dc81a6a23f118c0a8807500a23e045f6864b17862fcc05d802d075e06e41978147828e028288ec77d0e1a0f5288dc32f200944562fc8081222a0dc288cc07f0399445e1d2911380a20ccc18e5103a206444c62982131f6230fa889c2691dbe2ffa881d103222e43fc10980590bee0a6c7d884632226))) (q (q (ReplayFast.packedGroup 6 0x2f740f78c1a8dff3f141b585f700b230dc5e9805120760cd462782130536161c15085250b16445c5ee8c1b063e06e435ec6ff04421b7c35e511785860b248a48c7aa0770dac61b807500a2049405086730cee1df43b6865d0df20c5c1618005059245240308c1703722f627e2c36b0bf20f242fb8059186e135c26c8bd32076303e19983a300a2303c1098c55062e0b0c164914918910dae18a85f9079217dc02c8c3709ae2f4c03a805106d644f4101913b1f8a2c94805914b03f2453c0509117226d453e2fb81491f962dfa88bc2c90406016402886010bfe19dc3b686f9063e14940d7801f222e450a8a5d09f0bee3f2c5f84fc58b1e3f1289dc36b040601642fc83c90bee30dc26b913d17a644dc0288c37079217e42fb805909ae136419983a32275303e1d185f70b0e14948a54b1d840a303a1b5cbd3186e163459283b100ea01641b58b1d00a22f848a6c6f90eda19dc09280a097c30ec418a805117c20b0c16491492046447c18e51498bf242ae0408374963b07ac0fc81fd17862f7403f8b1c97c30ec40288317063e0cd42958be086d72f4c61b858d164a0ec42fc83c90bee016426b84d900ea0144199914906d64534295914f03f242ac050514d80a230dc1e485f90bee016426b84d917a6163459283332299453e18a85f9204614ac04083751786009c821514d8762452e62a831c86d70ec418a85f90ce619dc3be876d0e1a1be41e98317063a0ddc161836b204545261998bd3186e163459283b10bf20f242fb805909ae1364028913b85920c5c62ac6f50efa1c341ec4c37879217fc1dc83c70b3201642fb80b517a60f241e1913b07920f1c1dc85ff0b3201642fb80b517a60f241dc8c5518960a6c1578c3698ab0f241e383b90bfe31542cc50d7866601448974c5598aa0f241df80b517a601642fb9137073e01d45e983c9078e2c9486b81f900a204948a3c0a10cee1db437c8333225f0b2418b4c5597a60f241e38b2521ae07e41df839f016a01d402c80510bee049405086770eda1be434f8c5502e614ac89181ab225e312286bc3c9078e0ee42ff90d70b3145060f981fd178d435e5e9839f016a01d402c85f72282435c8a3852717e20a6c1578beea28f2c3c58a514187920efc5878bf8a1af00b4164837d010a19b43b686f921ad2f4e5e980c3018a02ec5bc8269228145161dc83c318dd450e10180b6a2832dd42938b0a964f2c9c2938bfa97a709a45e950a98bee0e9c8548f8898c30cd41978c60a27f0ce41e9513d810217e41ba82d106e2080c7d880b701a23c12868c21121a144e60319133a06e05aa895c5f7215144a602885251f3606e47f4512187860f1c63c511f866a31fa87cc3b9078e323286bc05122512f4e0a783c900ea17e486b8081077e0dd40138bd3039e43361ab81230c06180432583a317f631a67d2814097a717e41df808106ea0b4416180271e3209d402890cd1e3e44440e88b730402028433986770efa1db432e86f918d22f4c8908bd497a7014418b831f065e14ac5e950cd8bf217dc02c83bf09ae1364040837505a20b0c1b8837706ae01443258bf322660cbc37a86f90efa1db4386867707a602845fd81eb2256433286bc3c90c8a43e486b81ff029e0f2403a8051014219dc3b686f9223e427c5fc90fd226b427c164913380a20c5c19a8bfca2530ccc18b511fa1ae0f2487d8b0f223e0f240a78075225244b621e8bd4a25307fc02880a1087a448603f86770eda1a7c339877d0cba07fc02c8051182606e40e7802302de05dc0d28baf04724384087810ca23f07fc03a814f00a2028433b876d0d3e1be418a911f17b2408c60b81b9034e004418f511f80ea014405086770eda1be41648529223e0c5a5ccc07f0ce61df432e805103a205dc5cc80310376018488fc33517c114a61648051014219dc3b686f90a51446e30085f90bee17fc1e184d7016e445e06c84faa207014429581b71f3543ee0ff8075029e014405086770eda1be45fc8bc321f643f621e8bf4a1f701447fa50d78792191464290d721f310f480550d7980601fc78f827516e6053c03a8051014219dc3b686f921ae439e21e8c78a1af0b2486b8c93866a324a86bc051062d42de33b876d0d3e19cc3be865d180601fc78f8be904ea2dcc02c805121ae08040db817121c207440d2810f004644b2322c5f7078e1914854c211208d19162c68c3f0c8a3fae21e8fe798ca31ac1d0858b18dd31961d483a30b1631ea61fc1f103f62f1a322c58d078e053c03a80510bee028433b876d0df21a7c322843d17ea19ec5ddc20d21b12c462fb820d0a66161a33dc05117aa2fd4609807f041a07440dc816f034d19162fb83c700a212b4164831f062e149419a8587041a2ff2256c58b21f50f262fc9103079212b478c8c770cf62eec1348c532252325432281f9076201d40288173162214ac6328f9a977702ec0638fea8cf7440c1e48c950bf212b478c8c770762020403a8bff1e3e2f940fe852b187e19ec629814f177530fe1e48bff095a031485b820118412eee0408f1f17ca30fc2fc8f1918ee2eec8028c658372308261fc5f91e3231dc197833318ca3bb46454bbb8bf23c6463b808100b2080487c8fb10666322a256c3c9095a031461080c70b2a322a293c201215112b688183c9192a32041d6852718a619ec5ff8553095a19165f290e71f99) (ReplayFast.packedGroup 6 0xf0c62342858e0e1bfc84f8285217e02fc03a80510bf217dc05086750efe1c145968bf1188e2c9478c83c31892314c165c553217a2a841af82cb059a0dea596c6ff213e0a1485f807500a2028433c875b0e761c1c05f8b8b096a09a45ff83c317e91c1e14286ff017e01d4028833318de053c2be8b25077e312416490bd0e0e1db437c8b2c98df1bfc84f8285217e02fc03a8051014231bc33a877f0e0a324c6298b25077e312416490bc99271bfc84f8285217e01d402880a118de09a4646d09f17fe0efc639c6770eda1be484f913517f131be19982850dfe01d402880a10cee1db437c8c69165b2cb46144c6980ea014462ac0a104d219e43ad873b017e12d485b4b2d8406092c0d9852506390a1637f909f078e0f142be8285221115f60a7815118a50a1603a80510afa02841428b2d03ee30a2596c6ff213e0a145f741c9879618042ff84e109ee07222bec28507820ccc2568c28850b1bfc101857d049606ca0e4c5f90bee2a3c54581c9050a2fc21e4c6770eda1be489191250792312237fc0590dfe2cb462a858d040a193c86083b1075a406c7d8900b087a320262ac39f07960e8c62e8bfc987701642fb820505360abc5be4b2d8dfe01642fb820505360abc596814916f92cb62c686ff0c9e081402c85f705360abc5e580590bee1bfc102829b055e0a8403a805103fa0284339877d16fa1a3c61d8164964307d47ca4b0b8bf201fc87688088dff1bfc585859518952c2e37f8b0b164216345968c37887a2e1609186030c02402c6348c6e965b016409183150762402c6468fb1040242c2590c5f90b1a430464a83b1075a3f0c8784b0b96421bfc596814f00ea014402c858d16e6028433b876d0df22c2c5f086730efa1a3c2fc85f709ae136421e8b8518e62ebe08b8166961701448738c9316152cb605f85f90b6a16b405780b507720f0c1e383bf21f245145ee8c7b0a7a14ac54c8553039a43ea590c14f00ea014437f8b2d0b1a2dcc05086790eb61cec590826900b22ebc6458bff01b22f4a5d7c14f017e12d2596c6ff015e02d42c68b73165a2ebc1db8269039a2fea596c14f00ea014405086790eb61cec05f85b50b5a0c5429e9023029e01d402880a10cee1db434f80b5015e02fc2fc85f7164214ac54e82690506185c5ff8ffb03552c860a7807500a22e2c05046ff986e2c845e786ff00b217e42fb900509ae163426c836b066631545965005817e01d41e183c7077e311c5928c490a560b2489190bd1f8b1bdc63cc77f0e092c865908c3787460e9c1d0858d1f112c8637f83cb00b218042fc85f70bfe2c848394bd380fe080405b4bb381020dc2596c05106662c2a590c14f0dfe01d402883c3078e0efc5b980a10cee1db437c8b2117aa435c5ec4b2180ea053c02880a10cea1dfc38283bf078602d405780bf165a0ccc8908c6b16420d7c2a98c36965b01d40a78051014219d43bf87050ce61df432e83c707860efc05f8b2d18d62c845e9835a965b09a403a814f00a2028433b876d0df242dc87d852b2166401489181b717651bfe05f807500a217e437f8bfd165a314c62381511e3231242c68b73164a028433a877f0d121c1463c90bc97fb17e41d283a117052cb637f858d16e643c403a814f00a202847e282690bf23c6433c875b0e7619d43bf8705029e02fc03a90b7165a185c25884dd161e2ff2878c269161e2fd230ac051014219cc3be865d00c2000c7cd437b8c2a15a41bd8ee0a17b43d41ad8bf106fa149c58d4b2d99022ffc1ad852706fa2cb2811cbe5096a2fa27e2c6750efe1a240a78c79817e01d48784baf817e17e42fb8c7717aa31e430b826917ea42cc5d781b7121930de0e68bf496430df4590852704d22fd25e9c051000a09a40308bf5036e42cc5d746ff80ea01441d183330dfe16345b98c3718a605445e94c378dfe16345b98333074601d4028814f17a7028433b876d0df22c2a5c5c269216d2c2e18a8317063a0b0c16491492046321237fc333074601d402886ff18a62f3c0a8858d164a2dcc29590bc8dff0e8c03a8051029e1bfc5b980a10cee1db437c86750efe1a240a78333074602fc03a805121e20c5a37fc3c1029e02d40578333074601d402884ad014207dc0fd81cd178512b602886770eda1be418b83c9829e01d41648269095902fe02c83c917a602fc05c80c3018a02ec0638b7f16f22c2c102807b17160c6e1dc80b6817f02fc61b8fcd0dfd02fe18d83c91f8a1bfc61b843d17aa2e146098149017e30ba61bc6ff0792016461b81230c06180462e820501b240ee05b807b02813f167e2831b186e2f4c592858d0dfe3fa45ee8c1b03de06a27f4c58b16493f161e583c900b230dc62ec5f90bee135c30085ff09f51bfe18d83c917a60dae21e8c468353016402885f704260a6c14f8587054208e429285331fd22f540dc81a8863730dc5e9807500a20dac18d912b164a3f341d88c0b189e2dfc0f983350292045c05086730cee1df43b6865d0df2017c35ec005062d0c6e1b58c3717a601d4028831b164a0ec45f0914122990c6e7e2836b0bf2016461b8bd320761bfc1d4831b066a0cbc88f8c4f01020dd410982d1222a317218dcc3706d63f1481d86ff07522f4c09186030c020c6c1098c4b18d2312218dd03b00b201442fb85870a4a162c6258bdd1836445c14d81b906360a8435e503b8b16)) (q (ReplayFast.packedGroup 6 0x2dcc05086770eda1be40d4837b17d22f0c1e48be0895b12d45f243c9816a2e621bdc0bf048e16b42da83150a7a0d7c03a805116e6028433b876d0d3e19cc3be86b5035206e41bd807f044225cc0e7823902de06921bdc3150bf217dc6018b3b0a560a0c54e435f829e05245bf4247848e162c04f82691895091e2c5809f1dbe2fea0d4c09f050a02fc2fc85f71836091c0d48c251f9a2f1c1bd8c1306be067c5f68553154224240db8c07068e281c02d888b208a423c54f437b9f9a2f1c61285f90b6a16b418a852b0a7a2a6448381b7038e2fb41058ba0848f0a1403a80511816053c0d48c2503fe028433c875b0e76091c6098c0b184a053c05f843d096a3082123c2851816053c03a8051035230940ff80a10cee1db437c809f017e091c84f83c917d9091e6128c1b095a0ee45f041a9850a027c2c58c1a813f0a142fc8247073e027c1d183a707422ff47c490a903520dec78c8c4904d219121bdc3a707460e847c48c4718d6444413490cc86bf17e47f6424787960a142ff82470b310b2e0dc8fb6848f0b2c02c85f706be084c14f85712256091c1bd4571850a15c42b981a9209607bc5888bd48ae701642fb8213053e08e403a8051078e0f145ea8c77037207bc0a8819f014215cc5fa457198260f1458890d103522c2c5f6435f85960d7c84f912b078a44221afc2cb06be053c1b5857c86bf0b2c35e86ff050a02fc03a80510bf217dc2b88c47179e3c6458881ef18922fc405081730cea44a43bf85870e0a02b405381d503a62c6c5d4804701160ddc0e3835e8ae309a4142807500a20b2c35e81f1014219dc3b6869f0dfe19ec5fa85710a660ca419c8327059e2fca33dc5f7041a2c442c385250cf51bfe05f807500a202bc05a83c7078a15f45ea8c4703f606e405086730cee1df43b686b50d3e08844b981cd04723e545fa46bd850a304c1e28b1121450b2e1e582850bfe0b2c2cc44ad862a16b42da853d0bf217dc6058bc7184a308430b852b15390b2e2568333017e17e42fb856b059609d410985870a8e15145058ed314110b2e256912b00b217e42fb82cb029e15f426b84d9181d0b2e199828500ea014416590d5014219cc33b877d0eda197437c83c904d22f3c0dc86bd00c10f2614290a085970a1416583c9187e07bc5e743c9859612b4199807500a217dc05085712222083486c83c88ae301d402880a10cee1db434f86730efa1ad432e8bc317e206e40308003034a09dc11042cb850a302c5f69111059512b61e582850bfe166437f80b500b217dc1e384ad1f9615f2256c6ff016a01642fb8fcb07820a1403a80510ae2435405086770eda1be41998051095a44bc624457187821bfc84f83330ae11bfe1e582850bfe1bfc2cc4b8b96e6450432746ff816a0a1402c80510bee0f1c37f809b02a215f45f28c2105360a7c0dc82a104721c1c78b8bfe8e0f02d405781cc8dff0a1438381c30dfe412c585c1f5178d1bfe38380590bee02d437f829f04720a6c1e0807500a2028433b876d0d3e2c2c8988bd8961701d402891468e0f02d402c85f70dfe0a6c15080af050a01d40e68706901f018432e877d0dea0c5a383c05117da2f0c0f781b921711bfe1e080b5015e0ccc142807500a21c1c37f81d102ee0b2c5e78c0b175207bc0dc8031028d0b2e199828500ea014461f82ca8e0f0f0405480af06660a1403a805121aa0284339877d0e1a0f54256837718920df41bc8b1b202a311237fc3c10ae30a1403a805117da2fc40f882cb895a0282142c0bf00b217e42fb82170dfe080c142839f05962c2c88690d3218209a459283ad0e0e036405b880f0ae22022585c2cb073e080c18a83a9075e1c1c7d8858f20151c1e2fc85f7191631ec89e84d685970e7c2fc85f707460e9c1d08bfd1f12135c868913d18d50a1637f820300b20b2c37f820300b217dc7e58b8b050a1bfc101909f042e02fc02c8c2f21a62c2c383826918a92c2e6258b2501b23ec458580b698ab17e42fb8c0317e22fec30b80d9101e02da617cc2f04d2312c1db8c46985f2fec1db8bf497172e2c37f80590bee080c7e54b8b850a1bfc101909f017e01d402c8051185e163485f80a10cea1dfc3828c6f171601d402886ff213e163485f8c54985f0a1437f909f00ea01446178c69217e02846398c4b0772314a639c6750efe1c1414286ff213e02fc03a8c8d21ca0ee41df90f9059a31ea634c3c70776322a617c2850dfe080c84f80bf00ea01640288c2f217e028433a877f0e0a31a4637cbf118962c947d882cd189130be1dd8c4b165b09a45fd42858dfe080c02c82850597053c8a742858dfe080c02c85f71f960a1437f8203017e01642fc8b2d059644ac3838b2518a6311c78c911b16172c2c6244707a13e439413490fc859701d402882850dfe080c596910b014219d43bf8705213e02fc2fc85f70b1a1c1c5f88b25188e3c641658c48965b0a1437f909f017e01d402c80510bf217dc596858d217e028433a877f0e0a2e2c5f88b2518a60b3426b913d18912e2e37f909f00b217e42fb90e509ae44f41348c72965b0a1437f8203213e02fc03a80510bf2163485f80a10cea1dfc382870717e22c941668c4901024412383c6790eb61cec37f909f017e2e2c30b84b104d213845ba42858dfe080c02c85f71f960a121bdc3c5185d0b3616490f4850b1c1c142814f0afa) (q (ReplayFast.packedGroup 6 0x4b4006809f059a427c0e683fb0966052c83744b38bf23c6400684b3001a01447c98b571fb62db406283b1014219dc3b686f90a5241c48a445298bfe41021fdc3c122550b362fc809f1e3204b4006805107f6023c04e82cd077e452416182d11f262d7c5ab8b6116a6318401981b9101d0fee2fc809f1e3200341fd84b39f262d821fdc12d013e3e4c61f823b06ae00340288b6d16ae2d4c80f83b1018a06e41fd914905a22d7c19786150ca200240d343fb801a0ed41df857116cd08ee2fc8f19001a016402883c12222452401282d11ede2d7c5ab8b6116a63f6c019832f018a06e4030865d0efa19cc05083a30b162d9a04fc09f07f608ec04f812d16e63e4c0068b6d096a2d5c5b28b6116a601e41d684b3087a0b32259c0c500a2028433986770cf21df43b6875b0cba1a7c39d81b9018a01fc006843d16d6185c2598023039d12ce03f800d00a212cc870805d16a200ac019817700520b3c5af44b3801a016421e8b6b00a2043c0868239034a12cc5b4800308a6018211dc09f04760fee84f8f9309690dee1518164847704b404f8b731f260c54805800d16da2d945a9823b02962d3a11dc079001a2d5c0628528813f08ec04f8f93001a2d845888b5506e3071c5ad423b9f26027c0068b6522560b241d4812d001a2d5c0628b5303722da40068051066a0c5c37a877d0cba018c08b8b4e839b43547c58bec813f04b47c9800d078e0b341dd809f078a0e7c0288b5716ca2d9c5b081f100f2451a096c00d20ca163402c86010bf20734096909f04060dec2b984b5079602041b8837521d2450a096c1cd001a01642fc823b07f6020478c837516c2009409643fb8b1a3e4c58784b4847716345b981cd001a016402885f90c960d5c040837106ea0ddc013802505860b447b78b5f16da2d4c80f8033065e0ec418f86f50dee1bf43be877f0e7a1bac32386a305e20bbc821800d16b6157c28080511fb62d540b98ff91f0a004c0db823b07f63e9a325c58d16e63e4c18a900b001a01445b68b5316ca12d429582c921660c7c5a886fd02e206dc39e86a3034d0dee30186010bf20dea25ac00d21ed07360e684b5016a163484f8f930ae700345ad805916ce2db47d8904e896b00340e68573096a3e4c5b383b716c115ce05a80af001a2d6c02c85f9077243e41df8b6718f604b42a9802303a22fea25ac1cd016a003402c85731f6212d22b9c00d059a16345b98f93073e02d4057800d16b62db45a98b65209e01e4859852703a22d44584816f0176440a0e6c5730b1a3e4c05a80af001a2d6c2fc8b6116da3c640e6904e8ae716347c985728c8b300c2958bc28ae7031c1cf800d16b601445b681ff0ae6427c7ed904f077e0b348804573801a2db40ff8333018e0e7c5ad8b530a5615cc82783bf0ae115ce00680512166149c5a88b09036e40322b8c00d16da2d4c29583150b5a16d429e81ff018e0e7c02885f7059a2dac30b8825014219dc3b686f9222512d67c98b66895b07ec5e1437b80fa04b407080b701a205121afcfbb0cb90b360a98f9316d50a16050911d0ce506a602880791fba448a006c00d018603145bc81a9001a030c61d4247979e2c942fc85b50b5a14f4623852b153106a600680c501862de400680c50176031c2ca8c1b189609a459340bf818a030c5bc409f818e4022006c0bf050a00340d4809f0c9e3f3412883b1206a067c88381b90959027e2c58285013e00340d4835f073e02fc2fc8c1b22562f740dc837a835306a4134800d048e027c2fc9059164a3c641d88b84859725cc87141a9801a027c14280bf0352430412882cb07620eb461b85f917050b2e30185f90bfe2c94601807f1e3e2fa415e8b9503720a8c46442519fde30920d4c00d03522fc4128864b06ae0eac3228bfe84a3433463241a9873e44445888fe6801b0a1405f81a9059a09447e6800d059612b62fc837b838e2422006c285059a09447e68b8b0c9e06a405f85f90b6a16b42fb819f178606e448689090ada241c29e8315001a192a128c2cd013e01642fb8213053e0dec2c5825117b90dee0d4837b03da01642fb82cd0793084c14f823905360a84028912686f70b3404f835f8b16067c5fd42cd83520a1405f807500a217e41af837b213e3e2c05086750efe1a2438283c9095a0b341348b25188e3c648798c48859b12b41e4809f06be01d402881a9050a0dec84f8f8b014219d43bf8705017e12d46258b25059a31247d281d5163512d613484ad86f6427c5f7837b213e2fc414280bf0c0617fc1258973057a438a1e4c09f06f617dc10884ad04d20f2462544ad8422427c2fb8bfb07930eec823437b813e0d7c0d480bf00ea01442fc824716e6028433a86770efe1db4382869f06f60f241348c4b188e2f3c5928f19037231247fc90f50a4a0b1c77a8c4487930dec04f835f00ea01441238b73014219cc3be865d035212b46258c47179e2fc40dc83c91dea311401980610676313a1e4c07f0a4a0f22256c37b06be01d4028824716e6028433c875b0e7602fc25a8be9225a12b225ac35f00ea01441238b73014219cc3be86b5035202fc2fc85f70372243413e822086f70d7c03a8051048e2dcc05086770eda1a7c0d4837b04d22f3c59281b90a563fe21bdc24716e60d7c0d4807500a20dec5e78bf1164a06e403f852b07933e6c0b781ce86f7091c1af807500a2) (ReplayFast.packedGroup 6 0x180c3009011207107262ca81c91892016484f8bf10b1a2c942a9800d15d603545bf86010bfe312c875803d00d60d4462784fb072a31142728379148d07260e48059213e316a0e4c1c900b2073c15c826901aa427c5ba80cb017a2fec58a83b900f605748a142b98b2a016484f8fdb0b1a073c0a78269213e42fc1018c0317f60eb415c8bf5063614e40d742b981aa015416480a10cee1db437c8317213e0ca4195806b00862fca0e7d09f06e9072602c909f1fb600342d685b70afa073c5758c4917e2314c06a846303922c942a982cd0885072662983ab16fe427c2c7809f18960dc462381c909c20154128c0a10cf21d6c39d84ae839f016484f8c5b00b216341e4909f0c0618040e7814101aa00f478141cf965a43942ff860109ee17e42fb846304d2300c1fd8b74813f0f14868405980b22d4c0298b6500f2027c5ae8c3f16ae2d3c0a580c904a22db41d680a10ce61df435a81cf218d09461288edf16a909460e385f0839f432c0068acf01ae06d47f28b5082c3010c777405982c2027c62480591852302c0068aeb218e035c1a9825100d62fc400a81ce84a3003457586030c02074c0ea8ba9163601047c39038839f035c1a9806b0032073a02ccc0b16fe2f3c02c82510a520ae41d4836a8573003457580d707762ea40b882b9078e03240a481ef00a601d42fb8f9b177612c22b7c20d0b0d12c60068aeb01ae052403a84b08a530f1c2fc85f707d612ce0ae84d6896303240f78053001a2bac15c8bbf0777010403542b9801a2bac0da806b00822ea2128c3c71816003457585f718ba02c405285871faa3f4c58d8041223215ba02cc58b16fe052403a8c0b0192014c0f78c530756028433c875b0e76118c02c8c4a82c30eec04f8c3f057205845ec8c17170e014c15180c9096605746404161857205742ff8603013e0af41dd800d09622b8c5e38b7904a23094610805302c10ae604f83bb187e053c03a800d0bf217dc15c8af717b2305c6428b8700a60a8c0648c5b0966320487580830e0e135c7c686950eb619e481580a089672e1c0a7807521820284339877d0d1e05a426f8c7e8573027c1dd84b3057212c4875852916fa003456982cb807a0b2a294cc3f029e01d42fc85f7054603242948be9206a16e426b8f8d0d2a1d6c33c80a1087a3ff22dcc5ff0ae114a606482a3029e01d42fc85f700a614a41d680a10ce61df434787071f1d14a602980c90546053c03a85f90bee1c1c26b8f8d0d2a1d6c33c80a10752439a258c5ff0c06027c15e83bb0bf243ac2588529054616e45f4903517ca118c3ec81608a5300f42948b908b73033c01e8615029e01d40648053187e0eb405086770eda1be42ff8603057a058432285b9218d19161d680531fea31da30ac03d0a523252258c00d0bf217dc5838ad31dee2c0c151861713890ae62ff8603057a30fc0068ae3178e2de41288c2500a6058461082b9001a2b8c01e82cb180d0ae6029814f00ea2c6405e80a10cee1db437c843d1fed058661f814f00ea17e42fb84630c2e0ae44e2811d111e058c0b084b1014241dc39d44b38bfe027c1dd821509660dd4875807b019e02dc2b8c3b90b3112ce13484b287773b7c2fb83bb016602c42c380a50ae116e61a4806a8ae30dd47ea90ea896717fc301809f057a15c425943bb8776316a25ac0cd074a02821ddc653013e12d4029857104d217e41dd85f709ae136461f8bed16ea0a8c064814f00ea05a434a875b0cf23fac05045738cf202822b8c09f06ea43ac13485708a53118c2944571807a020c1e58f810a530ae4165c11d20710ae630185b90b5a17fc12a82b9059512d604f86030c0217e42fb85ff057a12d41e39072896b09a4259c5ff0c0213dc2fc8bed16ea2ffc5fd82a308c613844dd44ad830e00a21e4c00d0c06180413483c915bd0fee30b84e1151d0f26293814086eb00341348ade813f2c3c04f431b81aa0064123c34b00d5049606c831a813f027c2c690f7029e15f46248bf1164a10f42a98125048d0b360068aeb062a43fc3248374813f027c2c682cd21ed0dd66298b7f0c0217e42ff84f71896138454542cd86ea03543018601201e0b321bac00d04d22baa1b8cc4b01962dfa11dc00d15a6032c57d409f97f2163460183ad1786014c0068adf01aa2d5404f8fdb0c0618045ba823b014202f458a803d059b425409f423b98060eb45e180530cee1db437c823b087a2fd41648645063d08ee60183ad17fe118c88741d1807a40e204fc09f03ee07d45e7409f895a2fc2047c46300b31384257400d8bee016404f8c431f26023c040809f001a17e411d8b5504160744013870706e908ee0068370811f3e4c04740bf8eb61a12047c2cd013e00345a98b57033e003405f808f0136027c02c85f7096a0f245aa40bf813e0fec05f823b00b217dc62140bf813e016406180c7163a02fa11dcf9307f60b342fc8f19013e00340288b5316c22d5c0dc81ef0476193c1d8852b033e3fca1fdc09f00b217dc62183fb1f26030c0068b4e87f70fec7c9809f00b217dc0f5829b001a2d4c0f7906116ad0fee7c982cd013e09d40068b5716ca2d4c1fd83ad07423fa45b343fb837200345b28079013e016402885f70142067c33b84b516aa1db4109869f20420a7a166c09f001a01642fb820505360abc834409f801a027c832412d873e0ea48688c46813f))))) (q (q (q (ReplayFast.packedGroup 6 0xca417284111c3a1484187488b8e52119a412ce0f0596194e0ea8d1683af364409e8653197a075c707480f829200bc32241d783ae1e4637a8d328f1b034c3c5c39101151a86167830e83af0144064814903da01dc08880dd005e017432e865f0cc6027c3818fa90d2a049c079816707ee121c25384670e52075c3c046538ca6383c332c13d0dea04ea329c1d1023a383a2f8c5fd0dce0a9a2dcc2d505a61702294c3a707a90f3e3178f0086e318cc2f084c10c490ae636586be827b0ae41b882bf00b204f41e78e3f0a5238da29ac7870e82139a294cd1d1b2a0a8c6b1814f0a5233240dc802d0c8e1912294cd1d03be371c5fb81ef0b72093408e853501be047407e83ff02f21d821e7c371079d12d61348cea87f709a469443cf896a09a4329437185720fec15f813d06e2358c71f8cc9029e365432382391c7e0a8c0dc81ef079e06940018644879f38fc15180c521761a821b8c2bf03de0fec029813d047201dc2948ceb1aee369c0dc80c50292193c39d8d410d423e8c34a866520da011433080c506e2018c0b380d3079e3aca294c529037209a464e452984721cec350869504d232746a680c50546052c2f842b9857239721fdc52907f6074408e878984d239e23c2cfff06310afe6ad82bf1c310dc6028837086d703341b5464980a219223c1c0531f351dfe05e901683530ea40d4465180aa19423bec0c7227d1dd61d290c48edb01e487a476781aa3e823b0c04b03291d7e0538f7c8ebb17e4786406180a2018202ec05100b9017e028805e80c7014403141a580a60692093c075024d0c6602a831886bb01e41ae431780aa0c5a18fc055063d0c7602a831c8357014c0d541a780a6069a1adc07906b50216039808486c301e41b0475b8eea1d9a367c7750d9d1d263ba87488e871e143c147098f0a1c22356c7850d591c963b687248d071db434147038efa4322321c77d0c851ba63be87028dcf1ba437346dd8dd21b72364c6e90d911ace37486b28e831d0c3a047318e861cc238fc7430e3d1d663b087588e171d84385474b8ec21d2a326c7910c991d4e3c887528dbf1b7c3af47178dbe1c5a379c6df0de51cf639e875c8e4f1d6c39346958eb61a52376c77f0dd917f63c685fc8f0f1e2c2fe47838f0617f23b5c7890bf91da63c385fc8b431dac2d047638ed21682326c7630b41004e32680128c87190c00946458186014432247d980a205240628111037200bc322473b80a62c82383c5db1ec91c162fb8f668dff013c77e436d81020db2045c07b01150dbe040836e86e702041b941cb80fe072a316c5f70c5918ae2fb862a8c4f17dc31346258bee1892314c5f70c5110b62e3842c88f717e423d447d8bf211f223fc5f908fd11e62fc84788a47171429144338b8e10ca217c5c7085d10ae2e3842a8863171c21845f58b8617d2240c5f909011be600690248deb046c85746bd80823bfa35cc0d71fc91ad60068b068d63003458146a3801a2bfa34fc00d15f51a6e0068af68d1300345794687801a2bba342c00d15c51a060068ade8cf7003456d4679801a2b5a33bc00d159519d60068ace8ce70034575464b8c66184209ec13d1c32397471f864b0ca70754694464b9cba369c6bb81491c7e192c675864f1a82194c08d8e788ca7037c02281b900a60434052815d1d6e194c330c1171d69194e06483710cc21db4349816709be3ad2327c1b9019205240b9807503de014c06e8111005e3fc432e865f0cc21df43bf876d0c861a1c34d86810d26004c0938ff91f2a03cc0b3850507fa17540eb848b1dc1192e0e882cd823a39e209ec13d059a0ae43258d0d03aa358a325c14f057e014c1348cc91a3a365406281b9005a0a8c3238645a1360172166c2b9027a0b346b18dff1992053c0dc86451b291926272833d227119163228647822e393a322c2a3018a059406281f10d2a1d6c35c90ca8c2b1b14258c7610d610b3609e8615059a09a464e8d4d096234ac08d8d6e8c2b0b340298269193a35340dc84b11a56037c086815d1b06029406f80450296031403b81f100f604e404580fd20c60ffc5b183a51afe0e4421545f182ca15f608b8d80896306e406281f102223fc4330876d0d6e432a18dc0c51fe104f615c81f1063612c42948d1d0b7215f471b413b827a183c09d45b98082077c6e3457d823a14d406f8fe3021914d668e8d950192358c03a80531a6e00d4033806d01ae0d2c1a88e4d1c9239141d18383202d14a61658e36896312c413484b583aa3432258c26907f70b2c6b742b9857235aa1bdc0c906f50f2601e80cf1fa10dc6062805d00663aa4031807b01160e44759833d1d690dae25a83a509c219cc3be870d07ad0c6e6ff82cd84d2356a15fc2691bfd0ae61348e30856f135c203847e839f0afc30482b6839b010478d41c9807e4252050c08f20f2016204fc77d0d0d023e0068ae680b33e4c02c909f011e2d9487b809f16c20ea416481c9213e3f6c5ae8b4f0296027c5b0805516aa07dc5ab80c9014219dc3b686f9042207340ba8fc7035d07365ab909f16aa074c5a841c9811e016484f858d21ed04b60ba82110a6a06ba047c00d039e2bac04780d7202600341a98aea811f073c6248059213e3f6c0e490c70b1604b45bf81491816032484f81cd013e311c02a80a10cf21d6c39d8c4b22560f1c0478c52839f016487581cf201e) (ReplayFast.packedGroup 6 0xe7c6cf81490ae61a5485a816487f700fc2bb42cd80560b3464e83fb1a1a07646a981cd023a35ba1fdc13d1add0b3601583fb096a07641348de3059a073258cc4850ed10fee25a83fb005609a409e8e78962b0e9c1424acf823e1d9a1e6c14f0292369a15fc02b1bfe2c640158d5b1bfe2c5465e8b3b1a2e0afc6c88b510292081405d802d00a201d40ec8dbd165a029406c8e25159e017c32e865f0cc61c0c3358695010a0f340b34acf817600b4028832906720ccc70e8e23009e14841678acf061a19a41bb8084965b2cb40154b51855e383a567c0750e060e9c1d28e29159e389a0fcc1f9200d2d3e05a83f2967700ac0688b2d857e081470782af044d2c9e0af8294963b12140288703094e076c7714b1b893e184258ac02b162a383c58d8dbd023a073258dcd1703b237fa58cc1f90b1a38a258ac02b027a383a2cbc5970c212c46102815f02492c2e0af869a8da30ffc3684aff89ca0f4a573c2c5062d04f608e8766805700ac09e8e5895bf14941934adb82ce02143358690827b00ac09e8e368f2300b432246ff891e17f234dc2131e11193e341866c827b07540158d6f0056349c3c8813d00561bfc34d8cdd0c9e242608b8e968c9f052432781b9186224243248e94921303245938e968c9f193c69e46ff819e00ac37f4665813e049a015c02b0cc91e2e2fe86dd04d50fe669b81131c9d0dae11781d79e7609aa0e2c383010904f66ad81c51bfd00ae09e827500f60b2c0eb8e051ad638c4669805303ea01d46cc8149018624241b58e6b01a600ac0db815b07f21c0c1cf80b7042639c41d983b11cde10f473343f98d1e05941178f570dc60a92015c0d31212030c0a4807503ea05cc029807b04ea00ac02e865d0cbe027c7e087031f521cec80c839f0baa08fc0ad86f50d9a02dc69d872b042603740798e710c86049c1fc83b3090e119a015c0d3005600cc3c58e629213044437a8d3a86d7030c0a486f51a7600bc1b5805f0cc61a54736869789ca059a1b5c33d1cd90bf61db83f283af0b2c09e81d71bfe332417e86f51a6d0bf60628d6300ea07bc029827501ba00bc6ca814902220c6c32e865f0cc6027c3818fa90d2a049c079816704d60fdc24384a70db61cc423341d785961a6c09e8aff03ae0bf40da81b915ea0dac324c139026e2bda1b5ccb3008e034c124808b072604fc13982610a92065a17ec13d04ea2c540eb82fd15fe04f41b586f51616034c0b981ed15be011c0458393072204fc57382730cba065c7e081a50472152413041d795fe014c165813d03ae029c05480b90c9206e464e8cff19461a5c37a8c9a8d2f052448481ed00ee08740b2868f0e060e8c1d383a519f2341468185330c46161a324caff059604f417e8649193a2c640b981ed04ea044418d865d1f82069480c85d520d519260eb82fd15fe04f41b586970dea043c58881490172029405381ed16363524324833d05422b6c0314b11814a029c0f687d906360a8456dcadb0cb91a5e37a86969613009c186469796362c2c34b48358e0619f432e90ad16111a5e0a480b900a607b403b8087106a1a5c0b383cd07a2436a34bc0b90d2d075e57f805303da01dc165807b027a2c440878b1d0372327467f8791029203340eb87030d1e08740b24b1d827a09d458e8b14964f0cf427280631643198c34a8166963b2c440878aff027a0dac58e8045008e2b7a58ec6f5021e2b7c04584a321220e5258dc64f1a8d2c4657f805303da01dc165807b027a2c440dc8c9d19fe1e440a480cd03ae1c0c347821d02d213946804b11827a09d45888b1496331bd46954b1583a640ca588c2fd027a0dac37a8b1085630ac43084b11907e2c2e08881171a912c260308b07800a0c5a17ec2fd1a992c0e01e80cf1e05004e20e803900252bfe0e28d5a95f7032c57d46ff8dfe074c35c8dda9533107407946ff807a022c25183950dfe2a621b5c13d038a1e4437a836a95f7139435dc7031f71075e1cf83a5074e340c682815f03ad15de08f806686d72bec08786bb15f60524029811d0492074c659804706d633fc04584a3072233cc64d8d010866107447e436b819207b403b808b06ee128c1b5813f1a0609cc14b86130c4634141d3906d0e7a15da35dc0a5014e03240a48249052a0a840b28697814a029c0f686970d1e1aec7ef8ada95f72bec41f4acb95960a5257dc1d1193624260898d0080270b1407980bf00251e460e282fd0f2206e44844af78b221842579c05d005a349a56dc1731f82069411c829485fb367c09e82fd15b62bcc37a8d2c95e704546da4adb827a2b6c37a8d9e95b70bf40e981c502e6014c0f6807715b634b2577c17903392bae59a80608a53031419e852895af2b5c0794ae7818a0c6c02e80331a892b8e290839495bf05cc02981ed00ee074c6978adb81ba0c6c017865d0cbe3f043218fa9034a406428280f30baa2b5e11783f915a7193435f4acf8c460a6a565c2130c492a660e98dda92e70b1418c490999460b2c6cf48258bc2189217ec2fd0f23075468743bb82b63e6217ecca3019e00f40e9808b1b12128c1dd819705fa1ae41ca4653859e0d0c18742e58e1a0f4a0ebc213016d071609e8d9103ae209465e8e0f038a04443c841c58ca6209465e8e0f037636f40648047043a1e44028814900ee03740178165038a1a4c3478643166a1a0c161805f01e6)) (q (ReplayFast.packedGroup 6 0xc4e3a4875686130c2400d831297f718dc3084bf981a6022a5fbc049071a0b441854bf587ce13ea5f9c71f0f0d2fc6249840108592cee2af8b3a97df1c6c3a385130b3e107a5f6c40108612fa613e826e97cb158c3c087530ab12f861ff842e97bb18f483a4bd984fe08fa5eac76b0eb2156a5e7c3ff08591aae3a986aa978f1b545ba4bc38602148a5dfc4b708f52eee36b8f2b04612ea631e86108e5b1cb45d0c7730bdd2e66252847a972b0b8c2154b9187fe12842154b8b895211aa5c3c7710bd92e163b984210b3a17b25c1c0fb08612dfe285850900512df6200847896f3101c23d47338e661b745bac07500ee09c25b9c3e709ed11b6243846c96d716042bf80b707e213da5b4c581016d2d9e84582a696c703e421648218eb21daa3d9c7b30ac620823d9c07500e601dc13886d90962079c0c587b296bf1e04818827096b7132c314472f8e161cba59dc07900ee2b8a596d0830bd92bce1dc83f1016d2b8e280855a88db0fdc2364ad78416415a316c5e10c591bf602986fd20063e8c8038009034d2b3e03c83ad0e05242600b81949087128c791827320751e2630783948ecf2ecc85582d11e09198633586f686330c64323c35f00c115f624e814489f300cc197831909e70d7c02f44b5896a39a419d8e60896b0cbc19a8e6487f313241e4c40708f10b6e27c860709e50b6606a80431df904f6151814b0c89019e2038491096e11e2015c1210219004e015801300ce04f466486471b2904f66ca8e3707f60fe2033c01300ce04f42be8d4c839b00c4030413d8056004c03381cd027a1bd44848d9e839b09a43308da6827b073459682690279073669e81111b3d04f66a081111b4d019e0158067193a2cec25a40678056004c033810f039a354c6b7813d05b5019e08781cd00ce0f243c44067821e073406a876704d2019c16c47918c7218423c4cd2703b2376a282c4c109e10b6e0ec8d0c85b334a40ec8de2857f0b6c16c85c082df126c1ca401382de004c15f8cc90186365215fc01302de00ac6ca80bd1a3a04f471b401382de004c01580c7018616546d942b38b720c2a156c3b7064d004e0b78013193a0ab46a680cb1afe00f405c8f02855b343405e8d4c802705bc015801305660ab415f83fb0a090b361ff842a855b0acc1668045159e02e478182ac85670acc09d45059a4e02f46cf42b385662cea1efc75b0e5a119a159c07b040a02e401e813d00d60acc1ef82ad9b3e032c74a401382de004c15642bf992e02f46514013802605bc01582bf059b328c065859519fd0afe567878880270afc0b784b500260ab61348d29017a369a009c173011a02e4029803d00d609a46a08da71d6a03740658eb31de60d2475480131d5d05be01582ad02de2cb471b42b58afe1892126c3f708cd05be1568e37055a0afc166802b02de06dc6e3824d0a0a012c08d80df01fa12840a082b5032e099c2a6852110e2391419d8e4e8a0b371c09d824d81a22b5a0b7cd631c7e053c0fd824d1a3a00b402e865d0cbe3f0433580850ad2141469b811b0f2208e45ae81a51b8e05bc3b0479181be04346ca80b1014a42d43c8450583f6085c579827716ba2b8a126ce3f1ac614145ad8d37023620c413b827d105e210c126908d040e099c31b862696bb05c48708fad03492d6e0fd802f00ba19747e08af304ee06940b781711fae371a579c80f1b2914161508d95101e141469b4ae3845e1cee30a81e2859b0ab40158cc9059a38da1e6c63f05750b3609e83fb02750ab615f802b059a0f341568b2d1add0ab61568149165a367a156c1f500ee014c1568af3036e2cb46938ddb005a1cec05480d91b3e3a545718e85009e14840cc802716b6401c3bf8b3506ee017c194830c96b70e9c1d18e991d1614cc5abc343064d1cee102807716ae15cc34a822705421cea5abc5950b1a3a541d38e9895e70ab45794b51874a1c0a579cb2d04ea2bcc33186950cbe19ac10b8d271b3e00b43c881dd02ce02142468eea8e7705946cf42ad83ea014c03b82ad0cba1c0c102807b01a20e7c159c15b016d0ab60688205001a438484682ad05660abc6188ddb008e3b9c04543cd879a35dc5ab82cd079a00ac15f8b511aee1cec0db8d531a1a065c2908d7b0b2a2b8c6bf473b9a1a00b402e865d1f821cec13b86451a992d466bb8b5116af052c6a64b5181a235dc6a68b51036e2b5c6a94b519ade2d4432e86631f821a54877873a96a3017401785051a552c762f08633098218a21e6c2cd00560f3406880d904d234a47598ae31d5207648488de295c700b419c838300be0ff684c8084879b0f341fe4577867a017c271c6670e2e0f621fec2cd057e0ff40db802b15c609a46f18d29005a369c0ee81970a423aa42718693166a017c19c857689c7085c0b281671dd616542718eb295c709a46f18ad7808e022c25181970b2a2b8a321c15d02190ff61e683fc8aef165475943fd857e0b341348e7904d2369c1fe8d410a0b046c41f43fd83ea05cc03b805301ba00bc02e865d0cbe198c04f8fc10c863ea434a81270e764064282816707fa175458e8ad6859b0afc01582cd0aee327406a80671add0fee06a83fa8aef15dc06a8b3a8aef15dc59dcb2d19b915de2bb8083039204ea033c11d207e005c03345778aee349c596c15b040a0abc12482948aef056c10281f500ee014c03d813d016e) (q (ReplayFast.packedGroup 6 0x9147ce4fc784e63f1631a82ba82ff16bc2d385b50b7605fc10181ae9f870cdc1c1803701820e8c1628e630dee400c376871105de11241e94fb9a0060c5a7dbc04306a201a2289c5650a2538662e684ff1c3217ba7d8c4ff1e133c242f74e618a5639827d6c4a302893e9e24383f7083d3e8624383f71f413d567aa8618988b03b469944eb988a13aa7d1c1950a453e8638d841e9f3718c43084f95829a059a7c7c3891dda3e365f8830a9f1709f47964f898c1605127c3c035017a02127c2c4a1179d3e06341868a8c9f00d405e864e9efb16ec2184f738eee17ca7b3c6e705493d960b881a49ec7071c7664e839ec6336c19d8e829ec70cd41968cd89ebf159c0c982371eb734dc28d4b5d836e2d72796c78f053133461968cd09e3f0ffc6014f1b83a61a02210c487084136866d083331b393c5e24f82cc96432c848704f0d8bda3c26326876e9e0b14042af85148eff01d43bf4f039e0606dc0dd8e2b0b2a381a781cdbf1bee06e42ca8dd49e03419c2f94eff805a3f3a743c32f1d0d3bf623a838d02753bde2e286109ddf172c30c4ee384fa3d6a770c2c906b53b6e0c7822e9d6f35042f94eb58326159c28d4eb38c7e3c82327c0850c9e03ca18ccea919b5000e0088003063135262b38d489d5f121480e4ea986660ce47414e998cba3eec18b46618cc2021227cc2c509f12b4e569822e9d2b06d40db8cd49d0b34dc1174e7984fe3d1c738c2a50dce1e5a737c4970c21372e0dc81b71b95194633186fb06660c5c002805e834f19440d34e678b7616fc0c34e65892e0512731c2c5065a0c5a730c1fd034d2bae1e98aeb0e21397601e80cf00d10f161e28326856b18c415a4e5985a20db2726c0a5014e132c14f4e498bc6189a239c4731ed939162658f6c9c7f102416f85c09a5f11d477c46df83ea06aa1fcc49506ca0fe210fc0550a5601e42a98173043e069c35286df0ae9087e10f8d2f0ae938de0b18b670be538c62e08e2987820b7c1b747c98c661f22713c76b0eb21552711c7530d7d3876091826c9c331dc43a385129c0b15ec6ffc5df0c49376e2b483849b9b0ffc6e3c5e90b8136662b28d989b7b00fc036442385d61c84211859f0a3234dc11847218e4236d636482329b6714042894da78b3a3d7a6cfc49d09ed32ce2f1828b1965366617485129b2b167c20c8518870f1dac38583869b2317a42214d89890a12a42334d839bfa383c2a98e169b03140c77047058bbe1c126bfc2750c4d35ee24582830f1535360ef8d189a93063428d4d47810201f424b847c9a07126c681484387c613ea2d0c5a1015f1c7c20f401d80f6007400a807d01fa050a055c0af015a02ac03d807d04e6050409d8843090603b46a2c2310d9217f43fdc5690ff533fe2488cfe9a831dc469ecf57046134ee11886c90ef617b269bc74b0d891f5613987d49a6712645e74d2f8e7a41b2696cf2b045d34ae1418ed29a4307640e98d209a2f062c687cf0f045d343668881d51b9934160c581930f61340e040807b07ce0e62680c5010a2933fe040807d097611f25c2c48b088e1e1c3b4871f17091fee2b187fa99f3071c2ab4cf3889210861fb84208ab3071c2ac4cc9810201f42498cc899d703b409d4cdd86b2371a669c6c90e413326200847e997b005400f8194996718d43144ca38c6e31fa64ec563038e09c42ab87590db1326e3b5874b0a25208641085568f9b1f342f74481810201f420384cb09011f3e2e787ce99273cb43ca4c858f9a08fa3e7c23f0bda1f3632c877a8f93130427a47c7895211a23e2c08100fa1f0e203847e8f830074055810d00f601f464987cf0f8632143e047c38f9e0074055810d1e7e02bc056807b00fa09d414a827310861f5409d814101da120c24b8c970f8a1f243e187c707ee111c210871f0f9a15843c34c978b9e08c415c823e8f831f0464ac27305751f8e36086e28f83325479f87c10faa1f8c64b87c5088e1f223f1c7d7088e1f8a3eac07b00fa12740a047c1992a3cfc30787c1192e1f5c223844b0fc62f743ea4c978b9e01ec03e8277047e1b3409d8f571e9d1f063078f3f0f8a111c22587c917ba1f0264ac07f00fa322e6b88e3904d239f23e7c01d0156043464980ad1916182413982950f9d324e03d807d023604ea3e7c07f18fe1f3c3f382771c6a32360e3882899170074055810d00f601f409d81410236181c251849718fe1ff4406808100fe20a41ac81c71c6d321630386090281320603d807d027531fe2ed85f498f72fcc20f4c778bb618ec2fa417d841205f40d74c7384063dfa637c049011531ae47c88e905d22362634c5630ada3dca3c5c563038e1e2a632c6050bfe06160c181850b810d861d482c9063e3f141b04b57859e2d5a630c36f215612545bc4c5d80f20eac3814c5b8ba2186a3c7c78f0edd315676d85ee98a7140428c44f385920ea419a84f3062d313e12f85f48c8f0f14312431d87460ccc323831c989700b41be80849893012c07e4c478cd60212622c7410f0d2a6601c8a98987f01fc10580b69877083c0d64c378d0603ca617c33b083a017c82880f281d303a47b64bfd877a2ff2614c0d101151b9679586e4984b0a0c7b14c21840a0a7a60dc2c1162213ea60bc4ff0a29304e27f8fa6981f127427a4c0b822233ba603c63b0c21300e24c842a97ff10042154bfb8b862fea5fec2d7064d) (ReplayFast.packedGroup 6 0x28aa516ca2d091229727d0cfa1224f158c89347c787ee1f1a8afc5630ad2291a8abd15722814576223844b089e21aa8adcf1908854026251808920114566251801b01120c14830515788921134509515594e211444ff515392f611144a55151956631a4557514f8916121c5465147a28e26ba8a6c21d0549452e54683f714dd451e2288992a28b257c2258942a287121c4dd5141912e21cc2228884a27f1214634513d890a29927d1c5cb0b9e17344c54ebd804e006c2848fa29d772ecc6d6c3bf078243026d4cda91d7613946d64da989be13746d44eb99b563ae42708ebc828701f403d8142964336ac75e8e1b19de0534590513b8032022a830d061073544e62e28f9aa26f1b2424685fca26b0c04898c2d106dd29662b1856914b1376e1e88ddaa25f1154228912d9e7e21d2275c45309d544ae22a84511e7e21c2894c5630ad2295a893c569147d448e1fa91229ce339c430d5125a08e09fc73851239e9e10c2890c1790329447e0c5822e94c7122c2428a62a23b0b441b950c18c5e430211ac2350be5446e2468485147d445e69b8c168e93064c3a45115891a121451d5113a22612242428a48a2272a342468a408a1b179c28685c0a2232a542428aa89b3f18fc6cf510f92ea12144b6510da21a269424489baa21b121424689a2a20b29142448a868e931da479587490466441428c510b8316245a52ac5cb0b9a2952884c18b121d441e8508b64a20b0b8c0768430a2073b447a3510194c2122451850ff94d23fbc47b4f9f8ada42dc7cf8c5aa1fb299c2448a36a01f403c0e550fb85be0dca87cc95d090a257a87bc18b03c543d60c990d68cab19542f750f18ac643c2879c5cd210931562af8c551b6543c685b8f9f21c91d362b38742815f02bc3a650ef834634c2876c3e91ec3128c7b04f119e2236ca807c50b201d43ae243848b1515290e243848f148543a6027830ea047408c85b50e78b9a2cb2872c56d0ba21862871c3f718f53b760c68edc9473121c247848b14714386243848b151d426e077909aa1b7111c4ba4b7389362dca86cce85182d435e0c588f8884f3d7421350d58032421a20bc5550eae1d64795875b0ed6105c11850d38326434627f85cd1db943362ea864c89d7058c27550cb97fa110a864c193218f419c7674b858ac62e12862c2171dd543062eb86249c4f15ac71350bd85be42f285fc5cd0bdd42f6854836ea177111c59650b9832608ba6dacdb50bf90b7e013801b05bd42a605a80a9215142de281856d0aa942d606c8226949b159c2b48a4ca16303b484d50af8b6211ea854c22721310b7e16f82d11f45428e291854b061542866da874ea137369c69d5099876a0f042cc5095831e305a848c3b506dd41e62b28e189b1315846c44bf397e6109a83bc2d7077a0dba83ac95d04fe299a839c3f71e1141c6280855f20df3c4428a506d8a02157c713506b893e0e241da842b08061004855506981021014215842d05a203d40145065a0c6283422b8890a0c7114422a886ca0c342ac1ed839c970700948554303893e0c0c5c150598eae1d246d94b6784ee2d9a82bc62f1fb541460118025039602d4855500d816202cc806504f81de08c23c8c5c30f21195e077865695c7157c571504b84ce2e8a823c5d304fe186a822c2df2155410e31a8624a083179429e4f098a061734784503b8896282a2aec5030ba2157281cc27d05323cbc1354ff18ad63fc2806c1cb004e42aa3cad00d0f2940d6223844b142140ae79e861aa04b1dc42f750238b962e843ab50218782407e71f90aaa0371afc1174d898a062f52396c3f71b12172c39650198816170280bc4a91e59066e00d819aa02b18f427b50138b461842808c3211fc5301e2e18c06a01709c479d822e8abb402c2ae478f8f1e17b22aec5030ada1572807c1770a4535066a08ece96cf2d9c767500d8ee60a62805c75b0ead4026182839ca00b1d0c3b882989fef11142238a1a9fe711142238a248e431c842134fdb8bae18a271bce3709ba13945c74fcd8b962cb2722d0830be538de5c684e1191d37361308c3895d7031c575421f83da087a690c4551c6d30962e98c24805705740154d0d818e3f6a328c0c70ca133ce6908d0c98a705647224baf81862eba18ec0c7063906a606381a88d3701ec34d4c43890e33ca5c5c5c71b99071606081c4901f12145c547758222203a3b6c0cb0ee90eb61d6876c96db05647e64b658abe314a5b0c15b18852d5613f8f46848f0354123475f81a21d7a3aec00d0eb92d4e03a85f900f22d9478c8b6100ee2d5484f8b5322222db42da85ad1fed14c631a8ff281d70564075417f8a6205fa7ffc63918fd38163188e049ffb097463b4f338c5e3cca7fdc52b00053fe61e3820d016d04f60dd813c9fef14ac29e87b29feb064c0f341e58d5a07927f9c28b1c913fc613a8e489fdf06342b38c169fdb080c0d94feb8046005c0cd4fe982ea06c27f3c00b062d069e0628002827b0444017813c8007000c0d34fe5878e057c31184d68dbf05cc36f4fe38bc2101c26584429fbf132c5bc4fdd8c6618a2239c2ed05d6235a075c0eb08e51a6e067869a9fb70cf427283d8833314840bb81989faf12447eac40108f53d562e58f549fa318fc2cc45338a660f1256bc1570492039456b8f6d080e39142f084429f9b0efc23a84d69f97039481f4f9d81be)))) (q (q (ReplayFast.packedGroup 6 0x3d5c13e9039045e074c32a519da13e092c71c501984fa26da78ec27d1391107e538841f158e3c74542441f8be6107c3b84a71a33a29c220fc71b083e1d0c2b18a829ed3009c17b81af014e31ba169c2d300f6012428e85212436022c17b878d1ed217140cf90189ed317fc7b48598a437029c052829a85a7012416982f7240701ec2f4810704ce483412a4f1d8ac631ea169c5210f1a17146378d090b32181c3048c6f00920c2c01380a7039601641699203048a3c72901ce39020e455a169c049061601641698f1d8bd216e2169cc6f00920c2c01380a703960b4c0528f1d048a38e48aa810719c6474c0e392029c73396c6ee81d31c7148660c581c7124d47ce14c87951f161dc44e491f31eae08bc0ed818b1f9a12344625217838e2b1a90ac5f30ef21d04885818b146e139c1e888f2a03348340c380290bd24062909c04900f63d42908cf8b23f9483e7d18b2ca41b08a49064f5182123d445c5478d80921e3272fc261024138b607f82609a13029c054858696bb099c130810f04722d7430b8de719de397c75c80c516412d766fd8e731a1238b476580cd16b947c620391dc999b47c4666520d845600a2905c3b907e53a5e10881ae9d030ee49024e3d9c7a21a422a89f49c7b113c223886a843f35c471c8e971cb63a3c7098ea11d46054410f4d759aea38f41348e80a4130f1c15b80b10b0d481e09791d78242187e08382608c33186430f85d104fa276a748c561144926ae4d591d713c539ee73d827d1d223a96141893a9d231e5489584510ada266a73dce7b09ca366a455c45311550c7670a8e91063a3a92902cd910219480e09f81231eda099c8ee84a52406451c81c9156a407479c32d52019c2637740db8ce0a2f33e2c8abd157228245e453741a99d363a5c7098e7d1d1e33847518d7103fa14ac0a781a89393272c2b689c89357278c4d589cf13c212342b08b2c8f2709f430e879304dd47fe2b089a4a3fb3d54796828323f724e42b689368cb747cc4ef89cd13b626a4872848d0ac2196a8f9d1f3053147e674f86171cf50c76295831ca3ef0f441c34a378916123451b51f589162d7a8f9c7710daa09c2385c5610e15000e30b8e771cf6395c7048cd71b36032c0f9852b036a000a8f8c1bb036a32e2690c27d1a4141a62509068a3d717a4205822b0b8147a62508405005203d42164ddf9bbe235271dc71d1c7627328aad1eb23d24552081c267020609828f7cf0114b547b613e8e7ca2a7454c4b35147a28e26744db84451399451e8a3844b088e265a8f5ca29150a111455b51e98896111c50a4f7b84fa3dea71dced51c7547868f08f4b0ee21c6c7d38d2b1261479e73e8e5b0546368a8f2c27d04d5478e43280ef137133367018dcb199943be11685b89d3b09844ed893b11a626dc43180ef21dd377e76688c099c7013407e431d9bbe338c70a8e911d3a00c46e5831ca3c334ac49741d783ae08c276ac9c3095227324acc97112b2259c4a58ed512f5477e7b6813aa3bb125c23c519988120b82823c22f04fa075a73fd199208d38ee4d489c3136e3b544ce4d739cfe35cc1348e3aa3b7111c78051d9845e1b243bd85ef0532475e2e689dca1fb24540d18aae975312745d44eef881e11ea3cac7951ddd40ee81d8a669487290c87e51d5933a113443143639e0e1d9c1b18f0aa3a7474c225844f10e1474e4fd845711052b4e2e78ad2a3a326b422589949eb73d6c11751cf8c86110a001c333000515562808554a39b3e8c2f64951890e123c4a84f67843a3d9a14ec205053938661718e18a3870bb48e151cb898238128e4c6390982303a669ccd31f4d14163198504a38f12745fd51c5a38a121c2448a34a38b29942478a40a3870bac4f74d4985d235228dfc2ed237d4706262862aa37f0bac4f34b6b8c6612745b58624a37b128421651bb8a06155a8dcc563200946de364877b1e8525ae243896aa36b064c88351b38c7e3c9c16051b18912291a8d7c0ed1e7114567428514a35b159c8c251ab8e2e1a6276ec5010abe3b723c7c5cb0f1d3dce7b98514a207122c47a4b958326423a569c1930ace2b4c1fa8193045e1b143a58b950a312d961718e8516c91ab635686e28e3312a48818718a353425c1e94f0d87ee3c328d3c6310c5146963748668a34718c43134f738e963dca8d0c6311c91416682c91969e1b173c78650e199a61092445c88b0e8929c68708a70a33f02247d6519d891612145334ed98316087476c519b89420b341718eb4a3333cf411751978a02155a8cac18f1a01464e12d85f4a323122c2428a5ea31f122c24289f2a31b064c680ce851a01462e7a291898dca08c28c3c11b027d46160c98d0e870b0d641c251839e5608bc8c0c18b11bd29362b18a4c9e8300640118f40a2ff04fc0a0917d808a03f28bdc0ef0e4145e622989fca2ef02cc1f951758ad6129486051738a7e29f27d4cfa90ded3d0607e813e9dab0b9c1e884451e823e9a621c0ef1eba310a275c3d109d511ae1ac8ed508d6167c8b8c4a50aaa15ac8604f77809e3ddc185516f89462fea8b6c3bf06dd45ae0c58f00a2d3048c09f516781de310a8b2d1271f99426e227909aa2c71cac3e34a39894a18a2515d15f20091c7651c8a2a8e170fdc1ac844505ce0f4420f83850e161c728b0c5690ac6255a52ec2e71f4d28b62b48563146528ae516848d090a) (ReplayFast.packedGroup 6 0x9bc0448029025611ec75284a501be042408081b123fa3a72140c4970bf211fc1ca813315ed09be27c85af0b7609bc86591dc8123479c1338b5d021e02441408de71d722c82137c497094a45b423f812304de27825c2c3c3064d278632d91f3038e277a137cf8b225209bc3ecd219211109be13788ff23ea245227cd09d0b5e16ec03d84f9010e0224014812b0fb2089c1028cd719151f663ec89e11372278c4e7810123c62e123ecc1091ef513e627c860797fa0dbc1df844289f3125c23c847f094a048c27c8a59156e485c51b8b5e89f303fc1e2d2151e01040e72a86171ca5004e303808709460f14023818923de000c29f85c5032a2f540099147043e0d5c1ca83db020609d484789c3139a277c89f89da820716542c58175214e3dd403d805915ee08540998137016e040c3ec421fa3b23682009cbd5008e06540ba8023214e021c2518f7509f2162c2ca82ad07160f6c6ba82970026041c6b94013808e06540ba8023214e056c7b6818900260a5c90e82491d420eac10f4013931e004a6bdc78b153d35d62ca858b008e06540ba90a71eea01ec10a8059016e2bdc09b81030242479c6b9c31d22ad13e6251839517fa42ac78580b501660f04113829b1eda166430484f922fd2f56023819502ea008c8538087031201ec8aa8a7121e247ec13a8bd50b1616541ed8215016e040c8f34bd594e2455487891fb09460e541ab90ab016a02cc1e082271eda1664304917f020e35cc2cd8fa3158e485c2b18bd49ae740a44c8c2771321181e1e2804723de000c29f8f7517f2022c05380a50152034490d8d09201e0c9c26b85990c0e18247bf819500463db47a08cc309f3043c08382611ae635d427c91f89987455476c4591a28e1c7471d8d7b0b96062c5968569118912ce0c58cc2878b000c29191ef0a7e366c1e280030a4647bc29f8591055a0f6c2598e7499af38b413345918b5e16ec90943c5800614fc8f785230b5e16ec66b80030a7e47bc2918d9b0b5e16ec1e28e770b22400273bc5990c1239da90ec15f09ae02d414d4e778b5e16ec73b83270966110a73bc0a90166022c00b80451eda04fa73ac5af0b76110a6cdc5af0b76181c251900119af03448f6822689f30e9430b8d9b1cea382473b8cd7019613e2800c3c50b32034c90582ad08850f161e29001078e110a800c58701624002909c39517fa3c2c2214ed994e229647228ed8a40709f415351fba2aa419c2f9892b0fc71f8c8a651ef80063af26d4c49705323e2c3b884a50daa11ec091827d1b52414c8a24559892e0a649088771094a1b548ee847b06ae048c2ac905323f5156614c87710eaa34ac8b08559127143c64f089e313ba158c8735023a372474a76ac5632045368676a89df21e2276a64fcda1193d47b605880b509ae0c9c2214bd9892e2f628f0c4a51f15473603d9157020200a273ece7d1d42185c7514bd9881e04ac5ec9019a2da11fa752c1091d493dee14b826123cd2f6624b91dd08f60dbc0958f12857308bc15c8bd89d4b0a5c13091ec9cbf0a5c7f48215016e133471ac12908f513e629584f89b9742645d94d939216239438588f08fb334fc6b88ce11cb6384c6d191e70fb135ee8478e3a9a6b24fc4a1844712953336472891507a223c2661c8cb09522322001c53f0005289e4db8a81131f071c82345e78bce48342e044ad84fa3a920d4c02f00bd03fe4ff8a2714462854245856321ce28a2001c78d00923dd42e2851d0a42000c068858d0b26022c11384a3071a0c0417b80b1016a0804101820501421844099813709f60c9c15b847d0f1a01241718f7500f6107c0d480ff22ae480c72f41a98f1a01247ba807b063a03fe0d4826104ce091407f84ac883f4554538841f0b3a263c54283f71545263e2f98b2d0ee2158c38d8a831f4e2a820bec277038e263a09ecdc11c5e330c6c9813d1a69000e3c680030c7a00ae24e84fa8007148428e82e31eea020c0018bf705a20e3463780a70152486c8a4921304c206cc655802b02fa00ac0e18f3f199a210448a88d311ca23c42b484eb891a13aa666c2990ee21b5481c88ad0dc30a0c13542d38316402a137c27d229a1b8413740038a420b8c7ba808305a60a5c1308003060231bc05381b3195600ac666817d82fa0a0c13e88ac999b000c1808c6f014e4462015c91711ce23cc2b491ee80070b4c13082970a420b8c001802b02fa24ee666827d203224ec4e68d7b13bd333618e9211094a185c8f88dca82fb38d46eb81d31cad00ae130852122aa38e2001c2d304c20a5c290878d00920b8c7ba81c302fa32ac666909d004e0c2c2518003117e23fc48a88d30506122c823826b1cae1b740f085fc80074274013802304c23dd40be8cab0386333418e80030f8647c4097802a863b48748a34003852e372c2b59119016202d419384d7063a185c1d980031bad372e7bd91e0999b45546ef892b0dae1dcc8e64cab999a32ac6e58db885a70b4c03d8049060231bc28e82f9243601647a84ed9a42e296c4f1892b1db22a8a8fbc40123b947be24691f6a2a3447c4654f69831647ba169c2d316c201241698f6900f64834290851d22a1467613e9173a23e231a0dec18b0379454602c85c50bd21704203919d228e455490e921f22e6453c8a88c69888a3fcc6348a20a2e745cc5408a6f227e299290fc27d228d48762e582990ee2)) (q (ReplayFast.packedGroup 6 0x181c29141038c7e09cc00185c50d9a040c308860784e605040a286070ec1242683385ec8f8f0554072810c8eff055c7b6477582aa3db23afc1c720151d7601189088d9b18fc13980030b8a040c30885b50a4613e60a0814500fa181c0709049009a0164142c2d1005106562528f2c8207128c24b848304e614fc31f8103057609d4047c08f22aa1b342ae819518d22992047c08f00270a148af8fcd00250a163af84f88207040c8aa84970946120c29f82850d9b457c80280139566452c5248aaf151a071c00942858aba455c12b82848abb111c51690048207040c24b84a30906023e52c8e45150a023c55b410384e618fc2ae81030b1a07d612482bc820715740018273092e128c87d848303ea040c8948d170d99040e12b863f0ebe09d43e382bd044a088c2ca810300de4464728875d199639546cb8d1f1c9e0e846b38051005a07fc1be877e8ebf3cb425491648207088c15785952232040a3aec1591f2d040e75c87c702051c2e66b8213205d187600c80272145157600184970946120c29f81f50906125c25182850aba3f340918a2d216204ea0fac1f5073e18722aec28505323f343b88a2d22c6449a142c28509f306546bd4285850a12a41418958850b0a0c4b8423b91ee068c53541e594de29241738a12811f2b1c5148a5b0e162a8a009c3590ab9000e001863f04e63dd42e28013094218442da85f9011e148c5e1804921f601640f28679055e1b0c34241e58ebe022a047c0030c7e17141398013094218447ba808f03ca2b0c2db84a1025e148421841e58c7e171413984a10c22429c34080770bf219cc02c81f706ae3e9487d86f90d3e0ddc180805507460b7c343875d0656054c11d8284832b44a4254901d0ba21e2c5604013800609cc0ca853f09f2125c24e84a3027204d40f2878d002631ba0f2c4830a7e18fc1508f750a46142428581e5058205fc0908b211a7e35c47098ce11b461dd46ee41e586e6120c7ba807b010642740f282af0c7e2d342cc80d307e602d45674b4d99ae084c567c0b31699079627e863f05420af42ca858d02fe07945678b21a2aa408c8ab4acf96422b3c6568bbf14b2391490b4bbfa4321f1e0fa82990ee21cac2e58b2d145a449c13487c68d9b23fc6c98926873f062c48a41f5a2be3f320f2c257042e0a840fa839f22aa2efc642912922a6174c11f921903ca1b32642d1551f460a646428280873f0e7c5674cad9af233bc70d8dab0eea350a567cd67199638046cb8d390eeb06dc3ba439fa432483c51691271e1a45820facb2122aa0414793839f177e370c6568de51b7635446c28de31bd2014468680c303ea0524567870c977f2efc1419152977f0a0c1404b219b9235541348de689f318fc1398f750b8a18442da808f0cf2148c5fb8059055e1a1427c8ac38dea04fa361c19f1e3513e6303909d1e350656001863f04e63dd42e28195027204bc308808f09f2037c62444f984e6461a0cac53f0006065425184f88c3b29bc5248a13151a0b9c669822e832b011c31f82730b8a18440ca8273027e181e01380230bf23db459780b30b13452402c44f9808e022c5fc801381a234247e8400380062e44009431d89422ffa140d14508a234d209ec6c3045d004e00980030c7a127414084fb04de011c00c909d07ce14fc18e84a509f204f452c85890b43290c81d87430ee217bc2ce8a550b9a3b94561413d8006004c31e849d05023dd427d826f063a13e4252853f008a0f9c09e9129238a475c2d091d5136d16862fe87810dce3b44901827d0c3a3ce42e88113114904f600982811eea0c7425287950ad63cb413a863d093a14fc03d84fb07c20fc42ca826f00320114023909d098602dc10a81b10496041c09e81c723a513e631e849d0b8a17e425c8ba9026613ec1f3826f0036011c1b785230b7611fa18ec63d181d0a06009849d000614fc2e282810a4613f42da85090a162ea484e8133063a13e43038b21225247145df85a10bfa1e043648ed104fa18742e88c8b845e062c49145a1a38a26a44e1899d13b626dc17385d107ee168230cc7811da218642b5859904fa43125dfc63d093a1e22590c63d0b960a643b88f570f123cb413e8f0103161d948ce83f711911e2625284f48c0f0f9c3c48f0b202913e630390151e160e5427c460787ce13e627c858992562a145148a5b242e062c1738dc489f329645218e4487f30a643bd86e7054a074c81c431d8b7612745df4281802618f424e804709f609be1f38bf884a7083c0d740138026094c2039155092e47bc001853f1eea09bc29185af0a160a04303847f240e35ca140c089063a4732137c53f0026094c2039155228e125c2fc91ef1eea17140238195214e05e42f4829704c209bc30885890b260a0457b808b01520dbc6d4847f240e455a140c5e9080e125c03d808707f2397a137c407092e04cc09b847b024212948bc42538026125c2fc91ef000614fc2e2826f008e065485384f9010e0a041b282530b26089c30882050266101c0bc85e904c2322a129c047032a429c590840704a5335e109858697ab099c73e4b5d9ada0a8c6a7425382ea125c2fc807b02f211ec09981290c2202dc2c4821504a6397a590c5f908e210fc0bc4281880e0a0227cc047032a022c054836f080e125c2fc8179087e11e2137c0030a7e004c24b91ef00f6148c2dd850b09f2) (q (ReplayFast.packedGroup 6 0x23c0018091050a24ec14d839f873e105a14dc27d08020a6c23f81231662235613e914d11aa1234478429b8a3a1484664830705f2171489a8607053524ee894911311aa1d0c37148d584fa453420f40918026040c04780910e1210048fb847f094a048c8f947098f861c223ecc22f0f8b074c13547c39e961dc47ab83f984fa0fe41174709a21a3f342c9c5690ac6269a048c1031e96004c17c82e3011e0d5c1b9916d080211ec09180911e961dc436a89aa812302443b8429b84fa3cfc4e48267052e2992142c9cd13520a140eec22f0ad244da048cf5722a21c247ab822f03162314461848d1bb5004e0488013158e2a1455b892b0ac6122c68b401380260244081808f000614fc0ee839b073a0d5c2ca829b0312164a14dca270536105c24587c30ac6343a3e1c9270cb709f43f145938a46142c84e8a3683bb024408180030a4207741cf8593091618660c588fe83bb289c0ee89df139a158c3e24593850a062c20fc41f124d077620b848b03ba08ba20fc27d0f1507763648f570bfa1b8c2b181dd124e09d48a64417931e2aca0eed04704fa0774688429b93be276c2b185d10a0615b420b42858316234a009c091020644a414285fd0d66004c4f1892b242e087487b41e584fa4532009c1e50122040c89482850ed23cac29f808f0026107c2dd829b19de148a14dcf770535107e89482850f0240c48ee847f094a048c4f087d917d10a6e08180910a7e0794009808f0006147430e909d146e0a1489485950b26343c90c91f10f86129409186190cb50a161428a6f091a28d2142c48b091e29220f2c0912252040c16f8bbf22da02d405983c10536107c0c48f77144e0a140f287c58916343a20fc10300062efc05a8607223228da15bc12319d50a165878eac82fb38bc6a68dc081ff02041424091856e040c04780030b8a17cc3b88f570daa024407f841f11aa0e6c17b83050a3a14843e289c902f9235608185f30ee23d5c04880ff083e1de43a086d5056e023c00188d5094a24ec1ce83cb045e442c0c584e71643122c480493b85be02042908389127605f614b826102fa29924e4c5f9193d235608185f30ee23d5c07f853f0006023c36a8091083e23541b28bfd056e2db41ce858b07d22c844e44a37946e38cc69181d91ba92db646a8521139105f646a822f02fa062c6ef49c9880e2de46c88123052e0984138817d14c91cb613b826c883f023c001872d083e0e6a396c08f00060b7c830841f85c6107a07fc0ff23c21cb249dc5f90b8a0e74804851d193d1cb639691f10e5a03fc04881030a7e0adc047800317fa0d9449d839d0b160fa44e44b21a166351c2038b791b2204a414b8fe9042a02da51bca3703a6077c68f4a379a2607546e449c98be61dc436a89c91a8e101c5bc8d91024604a414b8fe9016e08540e18be8939339d4291493b81221cb416f8d470bf203fc08182b700061714182851d0a42327c14b826104fa2992396c0ff0122040c29f808f00061cb41cd839905c6162c780893b07f126ae13e826c927709d449d810717a91cb604882b7011e000c16f90ab0166426430483c502811b0e30b8df8878b3db40708fac81ff024408185f30ef21d0429f808f000603fc3618399079647c425283c51e011b0e081853f06ae3c040c584b391a23b5446740ff8a7e03fc1ab839907963c042f987790e8212cc1e2cf551392062c273848b118d087e34280590d8619e207fc21f0316232c463872d11910246081853f002602444d580ff195a0f124d5c0910206004c66181030a7e024404780130f86048c65689e08123040c009853f056e023c00182df177e4264304809114b2051407682351e7228dc8854091a2da0f0405a80b305362c847c589ab190a0ed45b680b50a46142c78981af028a00fc04849ab93560c2a677c189045d334e885822e96db06247804b4d891612344d049ab809a05123b0c0a3015a089a15bc53f056e023c001876113552c3e76286171d8d2b3e12a810704cd1d86081860705be452485580810ec20adc5878217011e000c2e285950be60e7480487710ef614742908f570daa1b9c1528acf169a327c7f64b4da15602045a68b6d1e9e04ea5a6cc85169a00a40918187045205f41384b4d990a11ec73380288ec31d842fc8b4d056d1d863b082b7856e040c3038bbf0a7e004c2f987711eae330c07f91f1094a48541174cc39f1632b625291f0969b1d84081808f0006171429f858d0b2a17cc1cc839d20121dc416f851d05b23d5c5a688d5a23e23525a6cbfd0102424c5a68c9fa41a31a2642c12b1ddd31a62038dc6969b48441308fed23f22d3427089c91a5624ca5a6cc9f1b3a36946c7852b13351d860818607011e000c3b089ab8b2a0e6215bc1030c0e256404780130bf22efc4d582b708f926ae081853f13562d340094bbf85be0dba303c0b50c0d2d3609189e1094a2c86590840723ba41dc6c84b21880e1562009c71d00252b3e7a5877b0dce3eba561c18b20cd28ae0e3826a8abb45542ae8a2a802714fc0094a8d834626fa2c8c0a522ed004e661859104fa004a532ce571a4a077c6eb495981623eca047c4a1020612742518497090614fc661859104fa023a303c0a9044d040e001863f0206127430341038006040c31f84a10c0d1d8616f90aa8d9b067c0ea8680838b00dc0e246078b8a09cc30885b509f2) (ReplayFast.packedGroup 6 0x18d439d862882e70cb4162817307621e1269fc0311a7d3546018805e9a9f00841864d4d84e605026a3c3bf08ea396269fc1bb00b934ae69586629a7307ec3814d2b8e4e1162692c02d00bd348e320849909f50676027802905f2067268fc07700ea342a689c027004a43ba688c6f30ce118e631c84fa98e70574778469781961a5a3c1c03f01f900465528a73088e2ae2005c00b00221e0a0bfc17f18e6148a57fc33115fd3426168916c99f3124425d847a99d708440d94cd389263f7a661d0290b36145264fc3a107a90676027819c99270efc1b64c859e16456a617c4cb23e10ae62e982b8834f07bc0d34bff8ba6324c7a3414780a2051a5f8c02f01ba030c093843100bd2f961d78e62841301fc10480b697ab0ea41648316975303740a4812696db137c0a68bae96d300bc6174b63858a0cb4587c41d05dd2ade2498fd494b3052c52c4a3984ea28e2558c0c500c1299679e823094b70ec40b8878494b3030c0b2903700bd29560919052949312847904a35893e10aa513cf570c9a1d0c241912293c732e42958cda847b09dc11e49e19eae3b6a4e4cf7d0a4519461d186508aab157c2aa49ab89422d8a4d3c55f232d268e2fb91389323157c6d9469b82be1a6a4c7c639181d1fbe31787ee856f124415b493b8bba18e48c947858a561e14730492b867200cc02f492580823d2246ac49d0f9123162448768915712643e447ef8bae18941098fda80d300fc034479f8bbe1614313479d8b1e18aa3c4c04d061513de26384f68eeb15fc5b4476786ca11e239dc28f051a02da366d18924051b0e81a89fb08a229b230cc4a91e8d16de021806c8b430124026813a873701ec040839a8b0f01f4040847e8afb09f409e455d819e022a0eec1dd1346123c4d644f9890e123c3fa44b3890e438a219c43308a211543ce44338f3e115c3f744319f7e197a1fcc2730af90e7e3b88fa114590a06140915286e7379c3618dfa85370dcc02c42859322278a081c50b0c3902b607c84f5027603ac216408f8a0633e2001c53f0005004e13e902b045d000e056863d011e2fd400181030026296c2b48430802702b431e808f0122040c3668003815a18f40478bf5020602b431e808f0006171400983f9217a0a142008bf1026211fa142c285002602b452c8d3301da08c479c86c90ef617bc52a85cd09122a72009c103050a02b431e8013011e42f40338a590f121682142c0ad0c7a023c5fa80ad011e000c2e2828507f20a6c2008bf117fe04c417c90191fad0a6e081808f015a18f414d839e883f071c0f143f9975213e42db8c02873f12cc181c18b211d0a16056863d011e024414242b7896e2de2142c0ad0c7a004c0478103050a0a6e13e8195832a13d2142d1d10b2640140eec48709122682056c013011e02b40ee915506020a142198ab7145203e445541dd815a023c00181dd06020e6c835839c83bb040c001808f002602b40ee9147243e0a6c1cf84450c32289a14dc55911c9077615b8301059902b600980ad22aa0774142d12f1562334c2e69026815b040c009808f000602b41428bff228e0adc20f4285815a040c047800306060a141cf829b083d0c0e05681030026023c00182b7199210045f882f9060e03e418191f708fe12942ae813107f1157628591e887f32fc407c82670b8a33242fc8af70f2a3cb44e482751cf63c72181c30705f2100466485f922da1474181847a856f451c14c87710daa0ada181cf510f8d02b60818013011e02b41668302815b040c00983f921f60c0c3018609011e157428e808f07fe3cfc5e780f5060e0be4081808f0a421cec3ba87670b3215bc2c380ad23da08448f485b3030d1d9e2c883f301461d9a3bac9590ec21d9e7a8810c8e7702cc303873b0b3214cc90492048e7702cc77a8e808abb04c45e743f98206004c04780030606050418382f900fa47a401187748607451c38e855d1275004e29f80130c7a023c081800306060f9c78390a90ece12dc80a430380260fe452c863d020642f42188067060510c64f1892b242e08740c5873b223d0c0e1818431091245ac4864431a1ce10c2366d1290d990fe608180130c7a42f41fc912900ce1b323f1c1c7223e388c2ab46cd8d9a09f42ac88f11246249c48583591f3d1b364ef89db1352270c0e3856d06b212245f243f98206004c31e90bd00ce3d2c3b88f5707f23d2c3b88f57223e12ce25988c511920d64468441f84fa156447f88f1091e107a33bc6850d9a19da15bd081056e26aa384c63d012115660c587e2882f123c68742df83a60a92048c4b709e9004e29f81030122004c04780030e120b7c52c8559082d1c260488013060229643848417956e24ac52d818b082d1c26180855994b20c0c2f98e450ee212347ab8cd28863345c49241dd956e24ac52d818b03b9105e2468d0e86073da447940918a7e004c04781030006024418082df87360e7404082df076a0fa4830840108620c0c07a85c50052142c29189c90b2a162c8598e5e8123004c081808f0122105c142839f1276100421880ed2312235220bc0910026040c0478f4b0ede3b443848cc9080210c407680f501f6105c2ac91f7094a3b8a2acc2df0052142c29181890469105e04780910026040c3848401086203ec07a8cc90bf2105c16f80290ab2142c7a84417880247dc23f84a502462782048c0130206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe520c0c027030218741884a8b951630e25c0c3a309ca0cc41ec4b77976e03c459b4b71809e0c425b0c5c320952bce1bc8af30aa61c3c63c835c95e70de464f4ad78b8637322bbc0c70aed2a2e0788b3c94b303c45a249dd95fa03c456649838b86098457249678d2a3e521ead09707a922162e1826715c920960c989748727034c1c9920a80d3035c0344803832623323ffc04300d51fde06a806e8feb12745ee47f39d9e3cbc76647cd893e0c041cd441b893a106a3e0c7c10fee12143fa47c18912123440144f989f21ffc24487f28f4f0bfc1664751893a141233ed0ad0cf9196601380250459192e25082731345132624f83011efa2f0a25fc55f232912ae2fd8da0883717dc325436586ca12e423c4315a23646c4545423b899620920c3c60b0c0a13ea0b8c565198505b606380c51831050e0b8822e824b2ed42ca8b9e820310f41aa40f1820210740a180ed08360484087860b0c1a170c092826101e20a840a289dd0476061c2e285c7032e2b545b78bab01861e340248bb50ca613945d6816d0d2a19420c3c9dd02aa0394306860b028a1f042e1812104c2168c30285a9030e0af418a84431e4e13247b64315887a0c520c3c5a30b52061c22183158b8a0bcc2238b89068e375a179c1932211061e13a818902aa03943e085a70b56170c2e384a5087a314c56b829f16c2029c0f58213030e0c540248c6f00520bcc5ff9154862b2e045e88c6715da315c0618335036e35c211dc0e50c16181427a84ab096e1dfa092c107028503c608081430836170c076812104c20a84078810f0b8a171c092831509560a0445b8975065208ea255c6050c1a170c13082bd020a1f0430584f5082712fc79343158b8a170c2228447117e260c11dc18f032e2b545b78a59174d049607685c30b8a09d40928447117e260c4ee818f024640ca092c0ed02421f043058605024a13ec27a843d1c5e2bca092c4130b8a170c2e3828112ea25ec6fd854712ed04060a180ed0836048430585a30c1a170c2e385a9110a08ec18a84ab020e09843e089670202041422184a5024a09d4796875112d104962e388b30b8a25840c785c312ce168c3068605057a04943138da512d112ae0a180ed08360484442823b062a12ac2d485a3088612942e185c711fe171453b818f020a040411c87c104c2182c306865904ea2ffc542875198a6461a32cc5a90b46110c25285c30b8e08e43068605057a04943138a851b862ffa092c5c5040e04940cb8bb50a5b13945b744ab8b9e17bc3b88f57045e0c6e2e285c721e90c562e285c30b8e29bc7118a68847722140a180ed0836048408785c50c1a18142e185c7062a10f4082810704c21f0418d8a6f14d2257c2e7823b064a1f3411f82751e5108ee535823b09fe14b412086590ea10c6e2e285c30b8e2e241db8d2b15a22e3c1a380510aa2162c7938e050a722e4c5bb915516e20ecc0fe80c5063612ac0dc865d0f4e1c0a695cb89076e171430686050b86171c26f8347050215447938e05057a455413a8bfe95e705742e285a70b46183430285c30aa22bcc2ca858b0a7a092c10782bd04c122160a180ed0836181430584f502ba13ec09085c50b4e18342e18107087a09843e08e2f0aa216542c582bd2082083c57947919a56017a20dc1430f22107420d8351023a30aa3c8c1431bce379471d87910286139408e8885186938ee0a18e2d023a2e8a716c5c5032d38067dd87229bcf04745bd4de58c16181427d888586a6106e076860b0c1a3dd40a241438836050a3c8c5c50b8e29a40c788f68837045408980ed0c16183420d81448b4b099c5bd441b83a22b420a1c41b0b86050c2e38885083a16948a085c5113e21040c78547114a13fc74285168b4b170c2e2889f1082063c30586051bce182c30685a50c0a170c6f288870f22098c79384fb09ea0af41448af2910f17140cb8ba28837106c71685c7106e063c44388810b9a40a2443c5c7106e151c434845110fa38046d288869c5b112c20d8e3b1c5a36944194e3b883638bc2098dfb0a8e36ea717c60b17b9106e076860b0b8a18342e3887f0826106c225844710da224470088a105321dc43958e2f094a12dc444916908d138be30585a30c0a16a4221834709e138b62e38e3d1c0221d21afc35f17a9388e2b38bee9c03182c3e44dfb8b9a3ec2644c66b1f0d2e2671b8b8909be1394644466181822f541be86609bf313fc64d4de9868630aa495c0c71255379e26184f49bcb182c30284bf07c213c26f1c55f1e21377e3ba83709bb7134c15a4dd78b86171c2e281931b9329dc7fb8aa89b8b112c6e24dc7941a3fdc4fb4dc588a229a26e1c5c30b8e259c1418a849b8329ac22a88809b77111c2278892828703b4305860d028536ce07788a49b570c245764b6380722d8a6d4c1c704e136960c7908e88e341f40de42dd85ba11c48554d7f8ad635fa5f7c19319852e1e5f78b869b4732d419a8df0961300645844da1831e330a6cdc49f060210aa26ac5e109aa18a23c8c79104cd05a627081689b27171c2fc84930c2135ee8608b111e6535e62b48f868abb00f42ae4d758b120b4402c488b890e0fdc28082ed0a260d644454d7381c2038c23d416f87ce05ba4eec60d0c1604fa49bc9dd050624da6b8c3b11ff519f60a580cb0cf935b610681ca9acf17540d1823c9aab3b3413b905c8f0b) (ReplayFast.packedGroup 6 0x37846ec45d98bb217d2667cccf19a233526f0c52b1bc140ae0dd8cc0a05312645ee47218bf61c82813c29317111c96392873b1ddd15564c8831386261552811c03f00d540760e38aa6a033181430682c08d671acc20f500f8c8213d27c4c60d1f11402614a9043053d0b9627082e4881f103c2068028a0030e9c1ec4431975210c47fd4ff987820dba525c07f1ff10b961d080cb0dfa0b92518c9eb14620bac525451789fe063c28b4b1b8b8e2c6a1e6c15b079a25627facff502753fee01780c3022201727face651e913fa603b81ed200d22fe45b88bf088e22ca7edc2371faf41f40e043bf82b20efc7b7802522913f562b3856315793ece0c791171db5366e2528ee49a9f366c2dd8bc2963b048c153472d8c1e2c72369c2770da61cb2598c0ef0841191e2f082cf0c8e0c9a51cc0151a9d1cfe13e8fb289d31cfc37181631e8a28e427442a796620a9a7e4d1b704613ece1538f97a1160a627aec55f1b41194e02785210ca510867ae842098b73b4462d4f0d81de350a771c4b716e507de0fd81f71bf934ae5328ee2993f327c695464789a6191a08fc149023d2fc60a48bf09dc300cc7864b8181962e0220fc563083d2f660118bd89d7f127475f4e5387523b826f3c3791ca5303e3208c0e95cf0e8c57344ed81aa379a1c9c4ed07250d9624883649a4b02ec6924ddb8bc2376a68fc0731a3d3d260aa8f968e93159c3a4446b891211aa680c55f1a01313e31b8c4e97b3005c5ec40ad893a02b275fc60901213a362b1918c99fb159c7fa4c698bf231a2421c49b108514362af9058845308a42864cfb86820bf267bc04b1e91047e05e816680d3047c0344cf582ae30fa106c20d1f7915e60a986170af133c66788cf7066a0cc41968cf499e333f4678833b066e33ea678cebf067a33c267eccfd1d810c6618c8e8c9f63083c0d94fad859e3f225c3c48d05da111c5c3437f888e0fdc3c384b30e620dfc2334fab891a15943a14fa589ce119c1e583570c392df626584931fc641dc5be42d585aa1c1a7d0c4cb1fbe3f2c82b4f378baa3cda7cfc57b0a613e7626782b49f2b12c40f44d9384e618fc6c94973a15a25ca15dc2730575306e320849d04e6306c64a4f8b81da45a26ccc4ff1b313cc609182b696e718f45b94ec98522392267eccfd1d9105ee0bd851f1e613bfe039805101763bfa7bec54b00050afe32c82be9ef7037c8e74e6f8bf239ba2eec5dd04b618dc2fa430d9bfa09a470442d587fe2f3c215804d061a009416a82d1059e110c0ae811b207e04347ce805917153dde1718b909ed3173c84241bf8d4e06fa7a0c18f1a1d344601b82ef1a220212360c1930d811e3e13e8fcd1e961e3c3bd84db1e813d5622a8f4a9e831b9c9014f3d8ada46ea797c48b217539ae12d8c7e9c4b3c9c31f8e809beb39ac6fa81b51c493ca61768f5a9e3b044c34b4c6b82262a625f8c11117e11c9639d8b890ee91c8e2c1862488e711cc39188ec82fb020c0ea817c8e4731ac23982e711bd11ce2398c6a8577095c15d409388b21c8c3928fbb0d260c5c04e809302cd38061d784df062e380422c4f1b8bbe18a2565cacb0c513c4e307860909e9267e13b8283133d3c461a382fc895f0eac26f84ae86ff0de41bf85349e1b0cec5b690371ca93c1e08986971f562a625b4c0dd16d13bee0a08045027d3bc631b87069ddf17848d144bd897a2e4a76cc02721393b160c78ec5046d0106020806c9dab057c3824c038c7a3b5a544c2ed0a2525be4b7890312de17345448ed50ace300a76ac96f0b9a2a246d08c038a7e2a1a4b7cc0312de0dc2601c5cd0b96166c5478a9d1daa2a5c486818f045e1b143a585171806151c5054ec59a6e145a601c2eb1d8a300a76ac5cb0b9a14fc54e4ec587fe299a4b7c96f0b96173454e8aa10a7e172c54b85cb097e2432601c2e305d6300c533496f8af625ba58ec39d07320b44855496f8b9a2a242e685cf12de130458e8293100e17245b54dc1876a0e2c5d94dbb9b76370264ac641192933f667b833919f93ae61ff8d9a9d5b071c3704b99a0a60a0c0918b990f1d3a968a7913d14dd09562de85af04a9089e75982269d430344023808b09463acc8464e9d871a44726f2c0c91bc93a0613982bc9cfb055c09d4e7b87162fe400d909096a3032c5a84e2f80660ce47174cd78c46335a41ac0511069395e1998e2e89c70cf426e84e31c5d0d7e1af80609bcb07cc803497387460cac4b94c5d859e379237ec14d18b90c7e06c8e5680171bf4005831e9cef1c5c6fd4bd189ba2f42727c14d1c9d39d60dc8ab09cc30f4c1bb8ef91cbf116c2574e57840e413272ac0c3022e017a573c32b15cd34fe0628d3e9ca70e841aec2c706b939461d187112006398a727c3a51df538f606a80b69c77052c0f887029c6b01dc0fb90069c5f031c0304dfb819a0f626f3d0d500d50b761df82dc97772eec1364de5868614ca1c3c48d0ad20e1a683c6e5223d15c631880b70eea15c415a4cf79a0e33dc1998ec29a0f0cac1978d0690fb455c71e915d08ae114443e4dcd87d60b6a6e1c56910f1365e227845514d135c64e384471361262e1518d96926f24dc13b898a9a57261413b89d6993f09f414189348a7709f449b44ad8a7633aa142c4ad0509314e767898498330a0c49944cd899a2e4a5e8c3a50aed2e4e24b8e34971318c426a461d8946)) (q (ReplayFast.packedGroup 6 0x341a30cc6d31429172613985c90c323d2c3b8863f128a250c3e785f916363eac49e47cf9e961dc45b3874c8b9303ac50e90c9129909a60ca82690b921f3c6e38d2b1b4a111c46c47cf832a09a42e486199e961dbc76882830f9e34ac30c893f092e3d2c3b78ed1050634ac30c893f0ee21b542038b98927f369446d47cf984a12941418f4b0ede3b443b886d5141a18643e78a028b9303ac50e9155218e063c4734269832a03ac4a68945127e34d44a18d211e95065609e863f032a02b4131899e832b04f40ca826905061722134c0eb143a27fc24e863f11ce13ec1f389f1031e1594794419581d625345b58944827b03ac09e8269032a12845e780ed192d265e79f886c8da7115489646b381da3f220cac2690b9e03ac09e8bf5032a1acc3699147132e30942f684a509521dc44ca86d50f9f125c70e8b788da735544fa87cf1e5a129426f84a90da627cc091849716f135563e784471a57369446e46b393ee1acc3e7419581d604f41348bf5093a18f40ca4bf581d628744ff8bf522aa28547678d2189161d343b84bf58c7a1274690856517ea27c2690c49d1a4202445054d21890e3da23c7c44f207509a6075894d128a24b4134878f12863484683cf3f108d1e3e4a68269094224b431e8d3301da13d42528d2a84d324b43c7863d093a09a42b28bf5127909a631e809104d240123c7cd3512861e3c2af894898370a0c76890311e8e129460d826c99ff12a47574c1b82462ada5f7c6411d012dae6d288ae942324fc2278846933f1f5460d8c0e8b9340e47964269927e121c4a0413d827a267c496413d84ee09f44a640eb84d2128431880eb0bee04f423385d705a90aa60c2909c81d704f43188269142239ac07584931f423bc2075c13d01d60aa42a2856716d617244cd819321b117262b385c91e8212145f74a1184d204f477883ff1356097a2e4ca0f0b922842154c631027a266446f821d01d6283467f89451cd621b40b18d07055133fe10e8d55038e28625f7c8db097e281a5b2c2251e692d6e0c690d0949318c4153c5c7149104f609e863104d2171c2fb8a48827b0a9c50d813d10e609a407585671426064c07c8d0f090a2824200842f16ca2892445c48d13dd0a9e445813d1c4621b2105c5e116b504f6075820b054e18c45f7899d0326284c11781630d8a04f43ac8275170e3924512856b0aa92fbe2fd8bee96cf250c2428940854f043c13480eb041618c44cc8a0d19fe058c2428a0316ce25142f184cb19a60a9c314446188c22b8a5b3c999143628340b18b668417359c2b3820a9acf09a425089a7a35e2f3a3a9c7450ea6269a67fca1b20c6283266ac1c715c52e1e4ce827712952dae46f8e8d11c51c8e2f084d30e4527ee3bf84d51ed927ae0c9903293cb1d0c27442a7824609d4153488b9e7e09a2075c8ab04d102b625080ad135603e45f084fb09ea01241c880eb19a9131e31a84c7057a089431a888a8e4b376c392488b9e4e1dd48e0486784ea3bba3c3c2ed10cd1d8e2ac88de84d309a42658c2f1c0a1b3e5fe8fe28be330bc83b8fe28b3b15942af89ec8527178c7ee829316d512ee67f84bb080e178425e8b6a8a2731ec2ce8b2c815f123c1768b870b361674057851288cf09cc8b743df831e13fc866901a84d3119c13489f70a8a27e423588d884d3119c13486cf0ec617c41ef47639406121c3adc8df0316082c68746cf89460f9c31c446b9db634dc7f7446788ce27dc71189fc88cf119c2358a0307bf28042b383de88d7119c243846b235a1ace7fb8a0c88d711ac2f8c567090e4612235c48714363914105c5631431072e0e58d6d0416189a233c26909361f221efc193231e343a1bfc46b1e0909a62fb863106fe170c134846713da279c4f289e907be24f412c828b1f8a183c79043df890e0fdc1ef854513d50f7e2af850107be17543b1856b1e6609d43c3446788ce27dc4fd84bf11b10f7e28183de84d309a44f389e513d227b446b855f090e3d022e4cfef031a0874235c6b30e9d09a61bf846713e627dc4fd875b13260d642b284890c621b3c73588690b9213044fa81630ed61e046c485f10eb21ca4134846a8d9f264c49f87690d9e359c46c475b8a8a27e22e4c5c921810f7e2ea875b07be1d5c8b8446786fe119c4459049140d222e1768565091e412c6fc8545143d119e50183f708ce38142528ee51431119e50183f7091e285c50c850308ce366c860446786b21584713437f86fe119c4f247878a021d6c36b87630aa609aa3b1c75b0eae15560e389a688cf279c24385510e0a09d43c589ec86ff0dfc50189f3237e123c6f18a0686ff12246c0856506fe27ec4fe83590f0e1cc487989f91c0a1294233859d21090dfe2aa8e05094a15944458e05094a1224512837f239628422aac6310aa917262b5906c8aab0fdc176856509124134280888b13221554252874b0ad618942e48762a09b37e450f455586b215526c0c48913ee286c1fb8a190ac23b942528e05142e17346c0504b85da0d6444591750aa94126176848f1bc53f1e4fe91c314353c6e265905694b70a2c7e34a359e3609d413542f585ea28d2162c2c514b5411e3208273058140ee0778d3aa0731294607503781da41fa81ac1b515b12fb62498bec9d9b3f0432e8e749bc30e8c18b4dd988b6049a16fc27705be3b3266acbf902752e1e2b28b8699a3) (ReplayFast.packedGroup 6 0x1dc43aa856d216e4394769835708ba019c83a48c1908a083c427875112d225842af900512c212ac45945e5841e211422b84550942179446087a7179e22ac4a680ed210123063d389428bcb083c250884508ae11542f28bcf01da3c7c17188ab236a42044c248bb81da0b8c8da45e592ea250c2af85e5059a38644bb42ff925a24bc49987511b022e447d182e305fe315449a4845908a173c432cf290bdd211642e8777041e264c42c875110ca0a643b886d51089217611f820f089e1ddc2e785ef0ee23d5c8b9482f8ee23d5c250882e90b32164223885c9163290c7b4423f8b9e08fc2f7482f9e9e2f3a3bbc4a10b9e40dc5e7420f841e20bc45e89390eee214a11fc76f0d9609dc11f482f905e22b62e785ed0ef61b9c3b886d51eae20c616f822e905f173c2f687711eae083c3f9d11f11a1083e10787f322d620ba3f9c20f0ac620c43f988ad0eef17cc3bd86e70eee41ec10e905f031607040888234915b29b445947f38fe620c48b58e450be61dc436a8f570ee608c411787c31b5203b40c488c10246132429f88b1117623142468f09116a22dc1fa8cf8906345ac45647f38fe617cc3b887770ef63d5c83d86e71062062c10e905f046e04440e048319c4622e23f9c8ad126a14042af818f1ee516be72e8dbd0289083e2f587f3041e09962a588d5000508f67f68ceb0b31083e75b88310fe617ac132853f0a96000c6ee823d1cb6384c7f681b3041e479a11ec5eb04ca1fcc29f85cf0bda1dec373876f0d9622ec28190cd0b5e3a8c11e45af87ea17dc2e285230b5e219c1548e389d4718c43238e8f0a563a8c2c68edf1c7125fe07d80f516fd219e10b858d10ce0a92418c5cf0bda1dc47ab8cef0b9e17b43b88f570fe617ac132853f12fe152c0018ddd1062396c70981b319d6083c7774831918e413c418497f8fe6353c2b18e4512fe443275bc1892079396e0db81b519c21fdc72d4b2d89422b8e2a58c2086470c8c2a847f38fe6173c2f687710e8e3d5c571911f11992b8e0c98f04899b13347cc4a6d81de3ada412c48b104928ce519848d14d925fe5ec84cd021911865968f2f22850f263aa86d512fe071c3a68ae3090611841ab83c89e531dc436a8f628a2715a424782e70a253c86711896093ff03ac4ff40af888e02ba0c0c0cd200105d60ba818095ff032c57f4169819605a2772c6410055038e21480e29d9f127431c4bd9804a2f6250ec0eb14393ace2428fa496d301447e74af387422bca16ac5db05a9138e06384e282fb085c0be44af829a12ba08ac11516d138ee0648e3a96a305345a841818032060257fc3a315fd05a60a68168834f06e40d34eaf9c4626024c9c993089e112c42b499390b2115c4c94315862a264488a91049ccb1c74722487785d60ba443b4e418b8216e42148788956b1f0472244158a02315420a864c95072ad42458a829c6729e42458aaa9c4f2584245897488c33d8c0e3827108c226b2531ca63038e43aa531c1c714c525ae87c848b12d537e68c88a6894c7298c5364de39b5225926d2c4990bc9341e245890e9117029444549b98f0223dc24688e892ff341c4dc48438c82210a427c84f088e1154425479d8f3a0af249bc5cf0b9a25fa29dc53b126d32762818c9c9b37098c6cbc2731bb61c9405291b295a72b4c4b0495f938e122c4d848eb899a132c56544c78c46131a427c84f089e257a09ec13d11d629126c4c977088e258a4a5cd97129536062508f3f0bcb179419083ff1ef62f3a695c5c51d65211669588449aab35544a9848f12bd359e4bc848b12c93556246848b129d35364e7848b137110260128409239d34d6139815b057915e61d985789a573ab44304d218ac6159c4c04d079d5a26d267fc5670ac6274a64bc04b005124862b3856314e922ee49088bb0fe6233a610c9a3000527b62b1856913d9306e6228d4097eb048c0418d4c92bb2574244894e8fe7071c3f94b998b9e1e3a5b5c945089625825b3cd4113092cc622b844b10fd2b4e243896c931739044c58e3294b712843d34a51852216048d045e785f2179a1e4c4cb079128be24e86411e41283659888da81c7038c67142b19222122c47d42ab85560ac22f3c507060e179a501c15f09ad27d68af8447145927ce2f5800293d70fa41ed80b6932f15942af8a5092972244223887e927f1244308475187d61d4249ec017011523ae2478a68911709cc24b81291df6022c6a644cd880e13323e7c2731cc91e06245848f11d518662e385f9080217022f3c5c7080a179a2e9c0470275167614880b6897312e42ce8a18897316742b089e887bb0f7427d436999660f1c298436584ae296a0cac4b908f20d946cf8369212104f6246848b145d02b630c863f027a286c4a580eb14520a0c2e98273015a284c0ca8a250abe33fc50485f918362c6c4458780832b286c4fe848b235902b630c863f027a03ac50d8195127a1f3c0568262927b28a44a582831e6227aa3e7c13d13fa28243e786d304d23f1a3e7c13d01d628a450d8619093a09cc4a5828301da04fc09189ea8da7121c1fb90e10461186609e80eb145226744a58a1b0b93064c15c409189320242134c63d07ce126c27d419584e612748238c951842057c0ab8d9f16e6353477d8bf8827b04f4075819504d2172430c86d30f9e11544cb84a12256140456947cf9a562832369c94308aa))) (q (q (ReplayFast.packedGroup 6 0x27cc1e48a510b8a17ac081894310fa13341cf8523035e099c2dd85bd0a1209542fb8ddb0a5e3644252862309cd0e7e2f5887d05c60e7a266c4cd13e5139e38e86310be639943bc877b22be164c3a086e709ce219c7a94943820e0f221cfc5f3073e399249fc27304ae0b0249cc5bb12fe10ba436c54b10d903d65e780f5125922662288898926b0424496489988ae2262496c30705f2083a436c3c913e621b42c6853091d7332455a486d879217ac31f800308370a2c74043c98bd60f24033841984e62cb21e4c3c90a7e106c6aa916103950f2603383c904e617ac59643c98a7e23ac20d871d0b9e17bc0e5907f0ee228b44fa871b10da0b8c20c83c891d7125c03385f91a5523462f58f7c883717ac20d827300cd1e761f0879c89f7190427d48c182b202da423c5e90b82092402c463d8c7a211a45fc51d17151d362e58299210a1dc43a688bd8ad223b2458c8b11c8922ee2c58cf0916343cc6dd48958b1a2252287c01f0042143a456c88d06b221ea454c5f71f3522562c580db0ee91ab60f186ad22991d4e3a98f0490a73c8c05b4821838e1e2c6bf8820808f011c61441cb90a639120c2c5f7030a072a3cfc635051a1e7a429c8532109220e0c6906e90db28b42b485631f4e28fa434c1c71579219676f819f0c4d18ae3bf8f6d02b218aa430c4d1172521760188e5690b3173444d484f8ace213a42ad101090e123c51e48538b9a173c6c4484d909a09f460c42df89fe1d0c2fe86e30dba0b7c837484f8ad2293a3c3c8690f0e21b2170c5bf05c117b67b485ec8ed71dac5f98c7b0e963652426c9cf04ee25f2425cdc71b8a3722424c5671b85211e2fc893e908b3e8c2f746878c0217e402c8d750d0d1fce3f983268eef0cbc6f846a78eee1a9a418c59709f5209678c91cf004a3212209c4c308251e9e41287a7065e0ce475848259d56339c1998ea68fe702cc7cc47c98f92210422888388f93115c22989148a17142c291479d8e761e723d3cce9065633b22ecc63b0bb1167e741859e8eef1ddc65f833b1c3d1dde19e833719751d963b28e95196e06e46ea47659c0e40ac6df45e5996e37dc1998df2856b17941e182b48e133c0c0db83391bdd1b3e026830e80bb07bc02e46a79982388419c8e2a8d3f02f47da46899b7234540ec8dfc8ae30a342b8405d818a06e411090dd00b91a1e1ce8bb28ccb32c465a832b195d0c4e1898f0482d7030c0b5460f8d3e1a1c195868886330c643078e8719bd0b862de82e08b3f167c744460f9d520cac66c45e5816a40ba2cfcce1065e3a3a271c6a7038113363678c2e85271304149445d8bf2125c77b420f96fe3d420eec5e3234d064642c8455089e26ba033c5eb00ce23542f2820e80cf07740c8897900ce3cfc4b284471e02062c45e420f83ba3abc0c8c191041e0a062f5826484f70e94271420f841e120c0c881dd00ce09ec3e4898505321dc436a8f3f15a60adc64f8e1c84f7064413481dd0322083c13d828112a22572140c4830e1109ee69988bb1e3d083e0ee8191041e09a4266849d04f64014842876b0b361d2c3a8896912b62a244c2427b899a40148428e450ed6166c5b5874b0f9225a4544895a841f07740c88269099a311479c419184f6077403385eb03223cfc2a58280832317cc3b88f57045e11740ee859f04f6183c033896b08b617cc3b886d51eae043c0c8848b031622da0c8c92f1bc6064411881c704d60374107460f8be61dc47ab806701f233bc264437f831a08741bf427b88ba17ec0ee80671e7e389c79088251985083e079827b041d1176307845d03ba17ac2b18e45210a0a042e685431b11183e22e81dd0bd6183c2f6855f1e8222fa307c1dd0be61dc469087428b3f077403386650b3e077422e87650c1e15840ee90850b9a14fc6c447658ac639122cfc1dd00ce167c332cf3f1aa9183e4a7844712a517b686d89608b3f077426685eb08ba1da43b985ef1c8a173414085471b1113362af856112a90f261e4876483bb07742e785ef0ee23d5c3bd86e70daa20c43f944619466123c2458a46884b167c21243c989fa148a11fcf751971077611f81dd07923ae42f5854b04d2133400191470c1210542e785ed0ac611822f6c9af135a158c2428f68882b178447543c999fe07742e780671e7e09a42f790850ee21dbc4af8415079113362518ae283bb133431e80670b9e17ac24e8f3f0fea1f2427a8003094a12dc52681dd0bde1dbc7688b551161077679f81dc8837171420d85e58fea000a0eec49d0c7a13d425b81dd1ed113362e788650bda019c79f85cf0bde13343b8844723fe17922f6c8ad00ce3cfc2b185cf0bda13343b885e58e863cbc24789a4899b26bc4d08561091a421222ecf3f00cd10ae6fc9191090e2a1a1f1c60f13910bfe66487c0841f199433f4067841e019c17f885308ae113c22a894912ca25e436884991e3e36944ab87a705c6261c83c898085ff019c10785cf10ba21842f7876f1da21ddc44191d3088e22543a888a916aa12946e64067841e211403382ff1096112c423884f0ea221548dc8487091e213442484b707c60b6a17fc84500ce0bfc75c88490ac23ae442484a1179e03b479c8489099a213217fc84500ce21441ff84a1179e22ec2154067841e11542278457108a0bfc2f2884f142223042b1875112d24014033854312c5019e14c876f1da2) (ReplayFast.packedGroup 6 0xdd603389df04ee2632144c28913b6248c5218ac0846708cc85086c70a320b0638f8424851319d41448a530ad2253c7878c8a85130b0456082891312158c3b4878b1e560a0c56287c521722ae2160caaf090a122c33b8a9a851318fc144825704e60b0410b89230c2a2b02144c63f0d0a08c4363871f06ea29f4452827305122abc245916715363ce473785c50cf50a2614489ad15350a2624e868504621afc394837514fa2294411848708420fdc2268c0f0986288425283dd08d20a2409184c686eb1a143578375155e3ce42428d9315350dd63428ac104623cec1ba46af8ac62b02342c0ed1b663e1453e467b9572157c56046779b2629f233acac106ea1b5c7958c8a86eb071c6d4826b024609d41ba45279a5a1aba263cc9517de1274139813f07f6131c1bacbef192a1274139813f07f603b40a080d101063bec10b86411246022c0c58375046e2ae436285671f290dd641b86750a4e0dd2263c67317de09cc24e8141044634ac0d684c7174e28ba307c0c30d75108e0778721084518062a480ea8bff00bc2bb45b588ea324a29ed1a5010907e603b81f88a7714ec29e8ca50662329a29ec333066a36da29dcdaf19420cf46d844659d3e33941998e928423388c4a541ad832602c60c5891c8143006c013868708ca02c40d680a1043e18040cd41ad8cf6180c2fc85b50b5a17dc2ff801b004a009c1ab8f1901fe1be43078dc10b2a162c33b86b50a7a19cc29582bd0a7502c62fc85f70bfe427c0d88c3b210e06b434085250ce6016434290990162084403b83571b963f6435a85990df20f9c02a84d70af21ac2232c01b0d0e17e42fb8025004e18040568545036219ec3858945115e25244a689470abe15b42e886b50b1a437c3428f6f036a19d4609831308ca2502385c01b0d0e009c0d8867b0e16285c47084bf143d1c2e2fb81a311c6239c2b68283164a1c2c33946878bee3dd403580a901ae3e0c34346018c0618042a48c208f8b09cc2e285f70c6a3b9a32ac7c50ca920c64188bee85ab128416a47f387fe176c5c891bd05f21fcc7bd44718346447c10e847089d3122c07784491a7a13a2427c56d0abe213a3f1c5630fc5290e10e86158316107c30a911e8bcb179451fcda3067a0cc46584a3d9952374419a8dd4946715247be4a31945209f44ce4a2d8c7e0a02508c909108127d60f781b51ec916e606f85b919ed27ce0a2814101c21e0a401c18b100527c631d8e80939f273c6058d42939f044c08b8c98939301ec0408398935f009c00d9068834f14ac0d34839852e016241bc5c51dad113e41b8455089e23da41bc837088e20e24d6c4b70922403a3bec3a106f21df24d0cccb1c960cbc72346ad843a1ab22c9c0eb143a164c4f84639a05a18e24c9c0a7169d261e1028f3292ff3ec46758f3292fb163c6bd469d8176311c34e425384a63a5c799417f93fa123c4f7417582fe05d40d749799e3e0ffc6c88f6b126925de4f5839892d70b8c75949698a3a24e2182c9eb07390bde17b830524192596540848b1565257648a848b11fd256e4ad88f7090e240a4adc4852205255e0c7907092ab231c24588ca92a71b1435f84b1206207a45fa826c92a31344659494f955e12345294943936e122c4e6488384e6220a475cdeb1bda0ccc33247c18a2228c417687c0918b2c8448b436387e2021c1b148bf936a122c4e5402181ae0e7200ac01500420c3c1cd4767891e26ba267c4cf0ecd22f65c18f6c8b07133c2c18dfe911716b4809488381ee467a1b8c37118e1066e013819a90ef1bd47e5813e90db065c04848598ace220a427cc1718b61d12174c2e91eb51f0617489f88f0f21dc3c345938a22164a27bc63309ed1e762fb8a48880718fc5b242f588060bd22bcc1ff0af11d360658e4e8be30b1c57944cd8afe3892263ce2d1d410dc61978c5e815f1784821409184aa024405783690a623e7c31a828b05760dc476f84c7176613342f890271c4917c652687c12309133612a8a4d099a4454722908508aa2162263c2731116125c7128cc9003902be1b88255012202bc04884c704aa0dc42c09119149a15ec2bf89370be22ecc3a644c786e2095404884c7015f02ac2f58d9704c63cfc3ce8e8d015d1e765268da08e9b133488a9084898f09542f5809106e2131c0558a4d1b2e098c79f871d0bdb17b472244cd85e629145438aa7203a3372263c0910c6a08ea20bd0af20850dc604883710faa09cc26387d504e618d46cf83f10f3902be48988ef015e23f2048ce2304aa02444278a4f123e062c20b84a104e6062c4278abf223e071c362900b0962048c86781e6882f105c53c409184aa0a643b88f57117a133412a874d05321dc47ab87730c82095443688ed118a0244482474d85321dc47ab874c917b447c1f144cda23e1332436c18b10cf311411b474da23e179a33ecd371d69179e47688f9091e1d322c9c2ed05d227fa28dc2ed0a35139e711891e899b243c476848d0e9910ce33e831687db46ac3b640db85e608ba032c3ed00ca036a1f1c56711790f2632c8e3e873f0fac772428184e639ba114c5c50bf23324200831d0452179a12ac53f0a960a042f58255165a0e7c29183e3127203b417f8d44873f0f244f98255050217dc266839f086624d21cfc30705f227cc14083c9073e48342fb88be899b3cfc12a439f8ff623aa12ac28110da)) (q (ReplayFast.packedGroup 6 0x385c0f9874c8333383c1648d8f01a2380c0678cb900aa06f47088e15056215ac10681991c1508361d280330efa0de457587110e1e0b940dd86ef18f207b417887531bcd066670782c91b1e05340688e0300aa06f470883a5056202e40cc8dfd1f723fa20ccc0491c1e034406781bd1c2208340cc8cb9195621746dc420d859206f470883a505623a620bbc0d11c0606f470883a5056202e40bb865d0cce3eec38b820d07a6060416183771ff2385a0bbc1bd1c220e9415880b902ee0f62106c2b1037a38441d2831682ef363c02a81bd1c220e9415887110e1a400c0bb8fe716a105de0688e03015207cc0f68e171bfa05dc1b780271ad905de0688e0303da37f40f98e17019e32e40de81771c21026e0de8e111c2a0e9412882db1c1e0b5c04d8d15019e034465c8e0303e607b418f8e171bfa1c447fc8b3502ef0e341068e0b195638ba04dce15037a38441d2809b0ce21c5c18f409b9c2a094416d8e0f05ae028c04d8cb901aa380c6c781f303da385c6fe8ff906ee3c640ef8f87092a36e46988d7302ee325a04dc2db1c1e026c0de8e11074a0ac405c840f0cba199c39a87171cc1103e6c7802d0562109216dc1bd1c220e94158840f0e221c3c59a86ef18f219ac16d8e0301a2035468a8d8f197200b4212ce551c250b6e0de8e1103e607b470b84251a2a071416d4425819e32e470b82b1037a384462e8e0b00660de471782c71bce0bc40dd8752881f0ac40de8e1101720f4c1be8d1501a237ec7014251837a384470a83a504a23454067831f1972363c0de8e11056202e42078421822e384a207c0510e221c3459a8b510002017a18fc2b1037a384405c83d884a309446c742db98ba382a128ce15029a01cc0de8e11074a0ac405c82db0e060944386845b07a60ddc1be831e85b70ac40de805119720d2c16d87ec856306f470880a917922f2c1948e13066e0cc47058e0d059e103c15884390a5d103e0de8e11072f384c198837f887a3832158c1bd1c22384c19b8e0b067a32e402183311c1a0b3c051920d1b1e13940548b570a6e317406a82db0562073c704862d10990c7e77c8e0e8563029405380a3241a4022138cc5d1c1906f606c80d31a2a06f470180a703aa3ef46fe41e388ea3d220dece0303be36e20c6cd8f197204447cc8d30827b18bc2eb90c1164e189a047c70d1a19007609e808f037a00740c68e8d12bd023e13b85590a8606f409e8f630dae3cac047822e837b04f411c801d00ce15240de413d83c604f46b38a430849078e09e801d08d1063600e88be827b04f40c641dd832614520c6c1dd1efa078c0c6801d15062594138829909161dec15889b484e300745418965081e272a0c6c01d031a35341bf8e32831b00740c682710b960a6476e877b12be0ac637381e484e3007413e8942831b09c40e3818c84e300742e582991dba1dec7b3895e831b00742fd89430a32063435641e3803a23144ae895504fa0a6439f8f2d0ee2136c36a8913038e47920eec5450a9e152404781dd0cf60ac4462801d12aa09f4427854283bb00740ee895f223e1b14746874b1fde149a0eec5fb0cb638cc7d98f5b14fe0bac51141918316196a09ec13d0322152400e81bd92862594521895c832306f42fd808f21b206420dec191037a3a3429341bd9d1a15144b24191803a257c33b8a430cf504f609e895b03220ac42658e04832317342f787710daa3d5c09e895b003a2554117865504ea132c0ee413d827a0ddc00e818b037a08bc364877b0be6041c0c841bd831617ec10e8ac3217e447c362907b096206f40e081e303d21b7c016869c827b007421089b91486118200ec01d0b1210ac2fc84831a56388c09e401d8b1210ac139801d0d0218fc7378197011e2e8c12b8211176d023e0c982f30916435a00ec63f0b12388c00e808f085617ac2fc82730256389c71986771d5a40c42a3876f10963d2a095c5c51dcd0076047842b0b12120c3e286350f3e160c00e80ab1c46389c33b85cf038e409431a85830f3e1b5451a827109a2048c429401d8c6a09cc4a8828b0a620d94659801d016e3c8c0438e81025611d43e7831f19c60e5a047c42b0b0e139c3e284070b1210ac24185fb011e388c49b86770bde071c3b886d50eaa09c4091847f06ae156c2818aa5091629ca047c5890a620ac42b5808e89cf10ac2c484830bf234ac2c382b10d0a023c2b684e6811f17ec2e685ef0ee21d5404786858bf6434c33b45878d0210ac2c48273090618fc4458ee90b0e1a1435786b1095638ca358c28b0a991abe241842b0b0e162471189371c6617bc2a687710cee09d436a8a2a8d0b0c0c2c44681885617e42418d2a8b13120c21585f91a56162428c813d085617e4233467b9a0e23e233bcaa7091629d22c4c48304e610ac2fc8c071d1a25922a6cf9d10c238921b5c1c706d5150e489848b11f9149e556848b14f5107e293841e8857256c38e818b0856065c3e28a710a86423c75245438856065c38e8273090618ec603854d2166298c8ac86810d7a010449f86868857062c139848308563a946038a63173a3b640cf9119016a1622215c18b0e3a150c21587c5211e29c233ac107202221f22a1c5fb1b42256a28cca7709162aa2263ca51016d130e2a1800288d324bc2458932884b22cc24588b688432d343b389a4881f3e5c0f2428f851e13521eece67081d) (q (ReplayFast.packedGroup 6 0x58624e83411ffe30847d64141805a02ec5e48bcb06ee0214277866f1c2a1a545b6402b9b1e038465c802d017600dc705804d0106001424e84d90136048c08f81410d261a443048b350cd6349404283770056384c19a8e0d1dea14fc7d641399c2232e4080c33d1c25038600081c8813b385c0f98e02806f00dc05e8d8e806f384c000803701c2356400284d901360cec69286630d2a047c6c74037800a00045e48bcb0262363c04e8e0d065a00dc1c18e11039232e477084ef1c2900de01b809b0002033c070c1c9197102766c78037000a136404d809d06ee0214337869502ce0534070409d9b1e01f401b800509b2026c0008101010a19a433786e90d2a059c04e814d0296385470483c31a5e33d45858e0f1b060d72080c38120ee383a067cd2501760ff2002c005020234542ca80cf1c0504060028bc917961922074c3b11cc5038621e8e14805307ac05b40059c22384c0b08001039232e47088d8f01c238540148e0b000a0ca407c80e91a2903e6065809b005a349432f86630cd61a540428c4b023e0ddc0f640e99972038470a8e131c22026c0978d5902921a5c34a843d0ca23832070ce131c22001400081c91972363c19483ed16d900a67098001005238546c781c91dc232e2014c2e3000a00040e48100800b03b407c8005194605dc7058e1319720cec01485630d862892014c01d1e7100160148e0d1c26038465c813906ee03a47088d8f07460cd457f871120062cd418b80051ca903a604d8391071234540748e0e827300a4706833501f2026c000878905a2383c0748bd51a2a1bec09786951b1e35645b681491c2a1a5c9058e1081c30134000806a805303e402682cf061600a46ac800100d6128c3298c5d1c2e384c070800117922f2c113820101ff081418640e1997236e41bb809b1c0634fc0ef86671a2a1c5c1c885291c2100a607c804d059e0c2c03e80e100522f245e584a3025e04c430884390882319467b868881f3026c07f8e111c2604e40b4817d01f221aa0bec0ff1c22058470941778002408a0b4c001066e0cf47058cb9009a01aa09cc3291c2603fc7088411013600041ff81391c1a26ac5c88fb719721944393845902c313946c7413986862e4207fc00101fe058470581691c1e0b1c09c82fd2416385470684110136384c1968e011b1d04e60b081691c1e0ca470582c70822026c16681391a2a00dc1c082ef0dd61bcc7dd866717aa34947068349197105a607f83b502c20c744d7836c82c30d3407f800119f63834709804d013616444c98fe11c1e2fe468a80e900d632e207fcbc917960bd407f8e0d076e3c5c1c882fb009a10a41808d151e2a2bbc6dc859503be380a07fcf171c26026c1c883891a2a383c07f811902c103fe65c80e9866a0b241d48e991a49026e04d8d8e819f07540ef8dfd216636e205cc0c107aa0212052c3831a21026e2108cb90002384c08981c91a6100060cc8d1501a2380c0008e151b1e06f470884e1074a0ac404d8e770d31026e0cc8d1501a2380c06780011c2a363c0a681bd1c22138404d80b9014a05a40b382a3021e3824127818c80cb0e0c8d481c4800306f470880651c1600040748cb9125619747dd8ae706fd03a61bf80651c16033c68a8037037a38441c18ae70dee19ac16d4001821e0194705809b037a384421e8e0d0746039c3218e13049e3f0c70480011a2901960de8e1100ca0e9c1d182711c2d0196709806501fe32e407481171b1d03fe0678d1501aa380c021809b0b6616fc15881bd1c22028c5e48bcb049e039c21e91cf1c1a046469880350cc2383c16880ff124a060c0be40e980ca026c0de8e11014a32e46c7824f087a383432886950d2e05246ac8e4d01d101966c78e0902ee32e406a8043039e384c0bb8cb901aa380c15181f10296000468a807301360ac40de8e11014a028c2728065021e044c698843d1f3238349068055058610ca032c0730d3e1f7c3e980650f3505de0a580011a2a0ac40de8e11005a384c272808f9caa198c34a8bae80030ac40de8e110172033c0688cb91c06363c151814b1c2605dc000808e82ef139408b91331ca9026e0de8e110136066468a81771c1608345e48bcb074e0e8c1d08e171c1a383c21a843b071a38c2106ce13041a32e46c78117037a3844272857702ee382c1068cb90136028c5e48bcb005e00c46988db9087e10dc2dc408f80a238ec04741779c26083465c81991a2a363c08b809b087a05da0cccd8f041a32e40168e1301360ac40de8e1109ca395408b865f0cc619ac34a811f1ab20b94705825106ee0df40cc42e5841a32e4709802d0562395432f866b037a0714708420d841a383421e809a841b033c68a8e13013606f4708820d1c160b941bb837d1a12383a172c1bd1c220e8c6c78e1305622bfc388870f200619ac58382db819e3454128c0b9010908366c780cf1a2a06f470883831ca22bfa0f6cd590333351c7074177819e32e470682b1017200cc02f865d037a38447dd8ae68137026c0de8e111c2a13846c7409b9c2a026c70681771a2a363c0398055037a3844158874d033232e406a8e0303da37f405381df1f7a36e20ccc14d037a38441d282b1017202a40cc87110e720f4c1bb837d0706383c7058e5f1cb1066601682b1166a10920bbc09b1c1a015470a82b1037a38440688e031b1e05dc70780790332) (ReplayFast.packedGroup 6 0xf47048e130296009470780790e061a3c04d837b0d2e00de701858f1c21001e01e8e090296384c0128e0f00f2001469881ff000e382c03d8d15006a02f40078085006e014404940859c26385405280851971029603d8d15001e1ae406040939f22395203dc0071c1600f470481ff1c26385421e8e0d00aa01ec3c68e1080f7052c0128e0f00f2026c57d4007807a38240ff814b1c2600947078079000a34c404d82e3083a00ac65c807b000e015470680a51a2a024c05c83791c222f841a487ea8173009470782c7000a34c401c809b05de1bc405f80f2814b0e04327407b804a383c03c8e13007a38240a581ff005632e40028d3100f6024c68a80bd07023224852409386523dd203dc0251c1e01e4709803d1c12052c0ff802b197201ec06580bd0172384203dc0251c1e01e40a581ff005632e416380051a62107401c90070dde0bbc024c3770702157468a402b80a20cec0618f91005500f67098e15004a383c0028d310002057c01e83b9187e37f40248e0b0072107416380931972014419d80c30056197432f8b350dd21bb417783811a2a01ec5858e1703f20eb40a4845b1e923562049c0051c2a057c000803d077230fc0498c811621024e6fe8e030d72074c6dc4049807a00dc70a8e130092021619a837e80930014698802f1c2a057c000803d077230fc6fe8e131caa012468a81d500bf16547014049966a030c028815f00020ee461f8dfd04ea01ec5858b111c2e380c0fc81d3029240ca01ece13000a34c404d8e1109ca00f42ff8cb8807b003c68a8e131c2213940658e15004a383c0028d31072e0124706803d1c160de4042805e807b0d4401e405f86f22d8a01ec00f00790126000807b1616385c0af80251c1e0f0c02480b7187e07ac1028dfd1c06060438a85f10e7a382c2ba82cf068a2b7a024c02500021a6c0af8c3f1b0500f67ba8d14804b00140678d1500be00f402480251c160e341a280a4804b012416b83bd004a35640498e1502a2001469880dd019e3454709809b153219fc04f812708b60db41c58e111e0e363a024c0931c2a384c70680051a6200946ac80dd019e345404d80e10092382a02fc0931c2a0d5c65c805f0186363a049c0931c16363c0028d311c2600946ac80dd01362a6434181491e0e38440ae80e88127033c0248d14804b00940f18e14810b1bbc3888afe804b00947088e13013613746c7814d0196059c34c87170126382c042876c8127032c26e809b029a059c34c8717066e1db2012c0cf1a2a009470a838b076a384c6c7836f09be0014698809b05860b4416b8e0b1c1a10741968092804b0e2c23a81590b6a00947b640cf9b1e033c70a80f903c6356207ccd8f019e38540028d31001e384c06e814902ba03a43418c6b01f2382c3488eed1f7e3762074c69301d1033e1ab8115000a34c401a8e13013600045e480bd029a137c56d800f02ce0ddc08086931c16400c5f28e0d0692033a08accb90176017a067c3bd1df20fcc75f863c81732c0c68a405f9c26383c0028d31197200bc04d805f17a2384202fce13000a34c465c802f013600041da80b9019e0fcc194805f0cba3eec1a680011c26382c5f28f111c19033e0028d31005e026c1bb838b07123454705833b019d02e665c80b909b2384c0028d31005e026c705833b083a1e4207fc0051a6200bc04d83b5076e383c2798e0c817302e46dc80010b2a0f9c70181df18de345205cc34d000a0004027852107c20f9c05c830914722c24202842c818336e40ef8e030b2a003a05cc38f07e6126418440a585a23e3477c4085866203fc706400f9c2203040028d31006a026c70980851c160cdc20e81c5014a19b40078c36810b384c70880c1000a34c401a8001022a0b3c08f8e0f06fa0e8404280b90ce20ca419e871719720f5c0218fd309ba2e1470a411f822a0b3c7098e11000a34c401a809b01fe047c70a84dd074a02e42bb837719723be402183451f19047e21e81159c2638440028d31006a383419883a301720df470782d11b1e0e8c0028d31006a0cc405c837d1c1e0ddc060809b09ca2e04389869502ce047c0a68d590b6a3852024c0051f0a001408a8049071a0b442a58310822b3e145fb40ff8652000408a87ff01fd045619482d1077a2ff40028001022a3be423781311c220fcc29f8d33061104c61e58329000a04e45e7804306150456194800107121ffc09c40ff997203fc1948115071204e208acbfd1df22adc29f830881ff0ca40008e13067a3844776838908ea0adc90540f9800a34c406e809b1c2603e454c8cb90202382a074c0011fc20ed40748e0317a603fa074c0051a6203740a4868b024e116c0008fe1022a385c04d80c902ce384c7768e0b000a34c406e809b1532137c33f8e151f7610f40748e0c822b026c10382131c060dec704410185a2010c1a78f8e81f3001469881491e3a38440618b6d022a3854705843d1dda383422d833517e103865f28fa91531011649590c30ef900ae0198e54800b00ac68a8001008a022c0158d15000a04dc5e48bcb180500de7798cb88057001426c80371c16038465c8d8f0056384408080bb0136349407c866312ce3852015c02b1ab204c46c780e1197200dc705804d000a384c03e80bb09b2026c000814102c2383419a8d250cc61a540b38b6d0296385470483b919ea2c446fe81d51c05))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c11f424f9fd63122126c775016e189c1028598840f081c4c3423f87fe3dea113c58d1e66081409e421b85d6108a109c0ef1e71083625a8cce83f305341d98de483ef03b47af41f39b5a0dba0f6cddb204e131a0e7c5cf174107160c782371d8a0b0436341bd90e206f40a484bf01f106f62a48873037a0714075814910ea157c80241c590e614fc43785cd0ac642120dec483037a30841398857148603e20dec873029212ac07c41999a9e09520cac453089a00f207cc83f01f220ec0158d00831b21040c685fb01f220ec0158cc2831b03e441d883f0abe00ac68740f981d215240c680f90f92296c01c40f9908206342f987711eae03e44208a111a76062407684c904a903e62e6883d0a0e33bc07c418d9082113c00e853f107a439c2b1883e830712440ca40f5891203d20c0c487049905f624a84ce82ef0bfc00e417183421c2208ac44b0a2503d62b08384807300e407a8832807305c446181150072054412d83cf02ed03d60b888c30072054407a91c902ed03d60b888c30072237407a817784fa239a07ac171118604540a885db0f4a17dc31780eb09d2236425080f5059905c608a8f4d02a104e6139863b0b861274418411582a20454461863b115e00e413a87a50272239c799816189aa133209cc28300710456457827700730454457817102a200e44198ffd11863cfc00e85490a8a0524470856705bd04560a880390bba20ca01cc17111ba054401c811511b212841ff842d1e9a03b48c588c28073043c0b888dd02a222bc01c817720ae239c0b088d901de060446d849702722de20b0c17111ba22bc25087c717fe2de40b04177821e045446c84a107fe0eec216411582e205f446e4039915e05c408a88d9007203bc0bb84cb141905de25288e714ca3d1a08ac18302ee043c0b888dd02a2176c25082cd07fe10b40768f7b23160b3c5c288c30a7e176407581151405060e0bb815f016a134c14f41818e32459a0bec0ef2316230c0a8863b04e6170c6218e6f11b505ee3fb8e8082ef043c0b881510bb610dc21e8f7b237a236401c8f0c82e3054424e8171118609cc7fe85af02fa05447ff817111863ff424e827310ed05c60a891c911ce05c4419893b131e22bc2528bfe82e30a840a88fff021e097c1248171054205447ff810f04be127431c91c911ce05dc3018fff0bb6170c076813704623c4c35f8f57086e091481886e30b8209ac7d7817b042e33ca0b8c151021e127431c817102fb19cc8e341779a66273c46c80ef0d9905c615081511ffe043c124825e82cb17e4050829a82c312a446d415182ca06240a888d711c6158447281611a1d05960a888d711c61584472825501d6052447385010b960a6462a87710ede0b8c513847282c305c40a4848d01d223720a8c15111ba058447380e901d5054626c88e502ca127c0b4853f060223842e685ef0ee21dbc7ab912302a1059647288dd11b2007422381651c8905a6711814882cb158c47141618c260584001814882c3388c472415580623b344fa4151845e19340c484fd01f105263ad8a1d0292266413e8762829328740a48151128a286450e8ead23061b5a0a8c63f04b2237c0cb818b174a054438389f682a3123c23389e88293286c8c0908e828343f44bd413982462eea037c5551afe28aa010ce5d00de16dc01041318316049e7eb911e823f063c10e86c109c504562e384930bf20aaa080c1ad1a1d03fe0c7884081f32f0c12a40f38afe1dd4268878481c33a3c6ce8cdb1d16045c07040e98a920992070c8ad114d03763fb8465019f289447280cb8a061f8a064c8070ff2122468740c38ba239c2060c5090a4502fe2b48768817317a456740a5836e334204ec5450479026e0c581931171024e0c9818b123d023e0d68ba28057064c01540858aba27ca03dca51204e27aa02fcfd11e66100c1ed873a80ab278c6724049945609d471240458a96184c001403d807a23dc88f86c50e9615142a490ff14d500f65378e2314d214fc53585cd0bde1dc47ab911f11ed00e646e844911b100de19d833d1b9e3bd46e9402b831620ea014c915139a290c55940258c6a3ba443084a3099e0e6c139888b1e4e15348768570801f249c0d6875e800300046c74007878e335a000c029001e34540158e0b0002001c1bb8c6e800f00a40038e1109c2032c0128e0f0756053404d83d72356059a015c02b0052003c68a80071c2213840128e0f0136011411f402b800e00a470884e10196009470783ab000a34c4194802b1c1600e4163837907a61c443778b0f1c2500ae0158e0d065200a40038e1109c205340028d31068a384c01b8cb880570ca401480071c2205340128e0f01360b247098de10df61a5434b4029804a383c0148e0b000e00146988e1300aa3564015845b1e9100ae70980251c1e001c0148e0b00f20eac0a6803d005632e416384af0e6e31e4024835a80ab03742318c6b1f022ea201ec5950b160272014cef3197200f46ac807d02aa384c0618051004a383c00383ab029a01e404d800109be03fc014860e807b32e406180051a6201440128e0f000e0eac0a680790136118c2188ba90d1a027c2b9868f02ca086c02f4037805e023a003ce15004a383c00383a906fd001e70a80071c2e000401e8e09006e015403d81f702ba292a02ace1500aa0dfa01bc0cb019200da03dc0071c2e) (ReplayFast.packedGroup 6 0x1b64258854905e6079a068c07500ee347c73d80d11ac9034e2e885450f6503462708d4a80e3170c2fb85d70c5e03446d680d300e2415c43280d90792318206cc07500ee09246ae407180e23ccc06980d101b2175c2fb85c31e36037481086591e15037678d8f330bae17dc2e1807700ea3574122902080e3034c06880d91a3e36b42eb85f70b8601c40af84cb1d76407c78580870b3a196206cc62f0bae2192069c62f0bae219406880d31b5a036423a815911790366039807720ae1fbc0ab8295019f033c7e58d1881a318bc2eb807500f201dc06888651ac5034606880d38c5e17dc2e18133026a1842068c62f0bae01e4039807710ca3472067c07300ee096c68c40c9a01a41447b640a59f262d4a051c07500ee402c0c9818b01d21eba02ac06d104e0154051881c80ab03a402a40a380e601dc59d86ab19f9020603a80772015015603c807500aa01b4405808110021ccc236408180da028c02a808100da202c03a80790e66203a051c79d10590206036881480ab0154139863b0b8639ba02ac5f9092e209c5ba86d90eb22cec695881c809f09cc31a845c8083171c43e8c38805323ac33283390eed007e11886c51e721d2c18a40058192376c0209131185e376c064804122620b8c00f81ed0a7e409c52886310a96178c2fb85c5000a035c06c80d3005209542a4858b0a3a189c8f58177125a040c2d091df035e0acc07682431956028a014c5f7009e3de43ae892d061500163188005083601043188005019214842cc8255019201042a4801f0bee171428e91eb125a44a4889853f051215ac171812b0c62152c2f189fb005202042d082b30b7e36442528055010602940678445096614d41e88a40814b23c4666838680ab409c44a81070b6d0016064854b003e010429082551bb60b8c09581ed0a7e409c52886310bc617dc2e28e3d01a215242c6851d0512189c8f5892d02ea477c0768e410146090c00280a500a901062a4801f01ba04240958ddb01922efc2a581070082294429f817b02ca409c070801f0a960c640c480c90a7e17dc617819503a227b407d801d116103ee1ff842f01f6083a0e8c5092331065618c91131a1e3a444f740e18492389413340dd94a2007c29f817b02ca04ac06490271bb618c42a582550a46152414485bb0a120dbc0ca8c2f1272364431185991c7a041c084903f10fa0374000831901c23a2490082c51bb906562f18ddb0a4616f42a48a510a7e05ec8138e25159d05ee0d78f7f0a1505960b2858b234105de617877e82cb007c064812b0a9605940f680d901ae178c0838109207e162c31885f70b8a189421b85c10b3e147c655803882cb07b406980d90c62178c2fb85c50b7e16f411585230b1608ec3158dcb05c233dc09d412b8a7e376c318854b0c8e3af419340c9803e07b404380c8819f032c54040c9803e294481389eb03da376c31885f70b8a04ac7b0851d05ee31a439640a392161b4c47f4081819e0a2200fc01f0f8a007c3e6854b0102028c361916b0f6d028e24080a30fba290c3d540a3803e020429f87cd01461f5c83987e48147007c040853f0f9a028c52187a881470fdc7848a430f6902062a487e71052290c3dd401f8902028c6ed854b07e61fec2a4853f003e03243f388170ffa1fc427581070f41007e528801f0a7e06bc2a480810a62163465e8255102e203441487fd0fe21eec1ac83d11be903260bb8255031242142e680c8827313fc42c4127967a2cfc308410d83a227ca050c67d217101b631d8c7704ba01b407c8f4d0142097c086812701de15242a78251007211cc3c08195084d049e7a6863b18ee097408682510079043611f82d50a821fca050c54f00da043412f854918ee097407c803908a6136431d8f4d05aa0c2423988e907a23b0c2c589930a8a028476381b311f60ab4710852b1d810436036825f091631dc12e80f901de104401c84530a9211cc213405380a634e2059c48f031e1594176823280db15140368c7704ba18ec7a685490a9e097c16a8309016605ec0b28139021a049c678859513e1049e00e81bd029227e4093818f0f8245ea086c0b30a9e3d3463b81650272097431d817b0a920b542a280a1055a0c9c2998b85032e02d40d9810d0eca044c093c195141e11244fc410d98ee097431d817b042e065c184812703160432059c5450a9e02842ed8f4d01660ad419340b398ee0abc2a7854504ca02ca089c89b1d1a228a086c10d032a090408981171fb509061848d851b1a361c6c586170b2504361848cb706e637bc02d859281cf1754365824080db153c12f806d0a4a02ce2e185490bb631dc12e863b1e9a02cc69a810d0816039c5ec8f2504b21702059c273055e05945fd406d8c76152416a8309090601b405982650b2a33c40a484b91e8109967a68c77093a125c2ed827304ba18ec69a8f99021a102c22189f11fea3f941c98598816714940508c7704ba3d3419380a901660992093c197037a00ac353812702e20cec19e8dec84cb1f1c7cc810d127a04ea050c5db18ee09747a685c301420afc204425f8c76170c23384a305023ba412ccc771e9a16b4139825d104a21dc02c406d8a9e18ec1398c7704ba07440bd8dbd0b5e01b473e8497002e477a128cc770faa303c20982510dea27c211fc5db047d09461398c7704ba3d3424e87c7027d08fe5c883ff237a)) (q (ReplayFast.packedGroup 6 0x64c00d8057120d006e01b861300da1d844ac8607014a006c4be862f0bae093406a85e4803700dc03686070c26029406c83290c5e191c19380270036094c1238dbf02e232da06cc03700da184c052862f0bae14442c68595032e1d8430389592182093406a843d147d00de0c9803700af159c86c40378a8a01b430980a50a2226fc0c98197120e047c10e80571baa00dc51e40d38ace0772068ced51c09033e0ab815920ad03260ad8b88817f01b462740bd889a086a052c081014a02f4075854f0a8e2a7c54a82891216157c7d940bd8a96180450440a78ac62082052c0a5017a029c29f8a050b9a17ac2f78ac302a102f6052854b014d02d60558724814f02d405387ab100a3d7440440b586ca388c482896d15863d0a053c635014e0a2c0b08530814f17ac6cd40a5814a029c07589e704aa03a40c48a01091a343c2b08a06814f1d4471180a70312095451d8a87222a2a4c2b090850b9a151c54840a7845e1b243bd80a712de17ba053ce2300ce3c0422a854b020e2222052c0a501d61b443fa801d014e02d42238e451c46158c54940b59c46297a053ce23150d02962a589950bd6281c5218150812b1dec85f40818102025455140819c462a5c040854b14150206040890d012a2a8c2f987711eae029476d8a96814b0254051c3290005027e0d189e1031e06fa04ac549152e24340c78549152e08bc362874b1e0a2a82040c09501022a8c225809e810302542a48a970102027e79f8a66812b2434447805b08ae114c5518a8f00da02540748a96812b271408f890c81032434040818f154602543fa91db151d0256505844b1e0102062a78a0b05d6243476d86c50e96151428b8a9c80a7014c0ec81df17d5014e5cd81d5173d0036088800c806b092c256400d817a05347fd865f0cc619ac34a8f8702ce1234006805303b2027a006c00d012a053405e8ffb0cc61a540b384e116da00d432282a11dfe07ac10c8080813f3fec32f866b1af2053405e86630d2a059c7c3848d094e10c45af40819ce642d4765400d829a02f47fd86630d2a059c32f866b1f0e123400681df00a734b405f400d829a02f47fd86630d2a059c270800d0b160202006c035029a19147fd865f0cd63e1c6bc80bd0cc61a540b3848d1dd6163404f814d017a3fec33186950cbe19ac7c3837716da00d43228b35001a020c02980a3075e0eac5ae8c1d146e39a473680e51c523be423b80a5183a110408385c102f208b2052c7c7048a31a2051c27500a238d44c5409f8012053405e8ffb0cc61a540b3865d013e00d43228ba904f2129c5b4405380123fec32f866b1f0e0ddc331869516da053405e865d00a2028c0fd80530dfa0ebc7348e6d05ae3fe2051cffb0cc61a545b6909f1c0d0256004814d017a3fec331869502ce197c3358f87091a35e401a8645166a01441d981f91dfe07fc7754081829a02f47fd86630d2a059c26f8e9a80f32a9448781a312e901de1dc88c080eb025444b8077113e01d403c407780ee020420c886280eb028c03a80770102218c31f8095112e127c45385011b263ba444684850e91028e040886300ee18d42fb8273163501de03b88a70ac6025404cc01d1a1d025e88c909d014e44ea04ac08110c6025424d83e709f50256074889f10f615940c6818f045e1b143a590950512151c17481bc811b14fc1444081914e290c420407990f612342b280ff1a1d01de0c5884080eb28cc44f407183ca267202ac5631e79002602a8e2300e20024519881a80e3002402a80710eae1dcc14c85ef103e1734069407180aa002403887b300ea028c40f407580aa01ce2f584c280e301e403b85030ac6156a005c0e900090026038805501020a8403385ef0be617343d988d5001217ac80881070cea08a4832400980aa0204150806700ea01dc00580091e92092c6ae400980aa17bc2e68f4900aa020415080670472002404b807500f201cc03b8d0b1ac6355c74e8f191b8206ac6af8d611aca25cc352400b9e92427c052911900aa020415080670bde17343d9808d0132025404b807500f202d414882010b0a18b40648d531ad6356c0da800b087a35f2052d0b30149032678c90452081029631880550bde17343d9807500f201dc3918f491ac63de485540818102033c02a80d1032601540388299019e032440f8f9f0149033e03880cf00a9034e29f87b281a3388c03887cb0b9e17bc02a40cf8a7e029685f87b281470a64038cbc70ee1015602a807500ee402c0c587b880ab015405180c9019e0294038807500ee034412d80d917d209f436a86e3054a08743d68f450f31034603a807900e630cc69380d11add033e03880a5019e0a5c41c807500f201cc06987d104ee09b46bb8d290db204cc09a87590c6e3bdc40f8b3b1055034e03880a5019e0a5c41c807500f201cc13e8d771a520346099813517f5033e03a80790fd21f843df828320a61b6c36e87310f2e203c7a38cad0fb5029605280c980ea01dc06440a581ba0294252807500ee034c3c940c9a016062c3d140a581a2032409a80a502662fea064c0d101920374038807300ee038468d80cf052d0386070827d0f45038603a807705a5037603880d980ea01dc16987bc819303442e19055019211dc2ed82a881a3034488c909d016a009c63040d180ea01dc6b4807700ea01c403980d10fc220644098be90ac6) (q (ReplayFast.packedGroup 6 0x64013830f00521e9c04d8283012501fe0048547000617140cb85c30b8e2e8c0d68e2321ae112c61c4023804625642e182610b8a171c0cb8ba3035a200c04d808b053a024c13f8c26804725642d185ab0b86008c1028203159d008e30387611c7a041c01140798b8a171c108400980120354305860d0b8e165416c81c915160474165839d010900e630685c3020a042c13183cc801300e400480238b8617140cb8b61110a099c0158b7b022e30e2004c5c50b8608940cb8009004a1c940d6807f191a2e6a004c5c3007217140cb800900ea06b456a8b6f022e2eda004c0230b8617140cb821710da0ddc03c8ad5172e04945d180510b1a154406382af177a0ca45b78ba703fa002203cc5c501260c6c01c85c50056172c3c740098296002201cc5c50b8615442e28039032e041c05582250e4a008c10b860b0b862f7403c81ad172e04945db852d028101e62c685950c162f742e28197021e085c2e38e23014a03f403c80f705e501e62e28b9716de139403c40fd8b8a065c2e38bdb024a01e407bc44721ad02962e28197190e30e45db8bdf15fa324406383a7055e026c0db8093006207f40528287189900e60838023042e165401c404d809a1a82075cad915e214ac58240398b8a170c2e3819704c2260c0008c35174606b404d8031036e200c56b808b04f639e40494023840606cc0d780190046092c2e38a8b020e03f2001c00300da03ac01c899b020609f407b41038072000c0758601144503ae2a28002815b063c15c4039815a03ac0a48139007103ae2a48002815b000c2a48149007217ec7d94049891e084a001c0ad0292040c0248149008e000a056ce23009101c61fb84a912d63e9a024c049141201c431f80eb015a03a45098485000614fc1448a250bc20302075c0eb0207002c00140eb809228240a485670326343c2438485091227f450989ef07ce348a038c99d00e203ac081407180e226740058103946203de2ac803880e3012450480ad170e03a450984850f162892024c0f70292064c2b380eb145208bc7ab86e31a1e012400e8d9300e1012607b81490326159c687822f1eae1b8c35f903101d628a4024807180e20542024c7f10206100425e818300922892081cee302fd03de07480030a7e18c40258289144a178400e80c081cb02d404591c914ed02d60458a7701ca001405a896111f215142388a7281cb022c0368a76816b022c53b862f1cd6022c53b80b51e9a001205ac87f007a058c47c80e5223d02a6711801d0bd9022e045804680e7112c039408b820e007c3b8808b001600743a189212136388c2b1889c8117011c00f877109760a4c68184f90ff61d0a023c067004b02d43e280b501d202d40058103016a09543ae80250c6a27ec02380f70ba5011e0128635016a09543ae89fb0bee0a9c088813b0aba022c5fc80470152152c05a853f016a09542908f79064e3f4445d8112822302d431a85f7054e03b429f854b04aa0624089811108a208d2088c01d007a112c0884113803a27b40e541038bd6098c05a8255197a365a05ac635051e21b401280b504e63c8c04383c4815f2cc46999064809f18d431384030e75009626584bb009e32cc7118025149a101c8ee80ab025604a40918e05126e02bc2b58e2907821334089836f0c423cbc32c861912c200747b440259966013c203817d092e09cc0558635004a34844458fc90f0a03b40438144804b32cc711804f080e47741b3817d092e09cc05584bb0c6a17dc153888b003a1e1404387cf004a421408186ce8257125c31a847b082e11f42d8840d078218a41b78f230e75044e5528c9d154d04466d389088207404449b40ff803a36d207dc01f10890396372905e800b03944d88549000a019c4db400581f6040c0728005136103ee07f89b7146603ea07fc54901fd040e07480ff9362039607289b308d6231a07dc9b10ace03944d98b5b118d039629f89b11c4615144db40c18a06029a025ceb91bb62efc617864b01d200140338eb90a9244a4889804b1a2e1eea025c04b01ca0be406040e58bc20ffc07480050a7e152c6ed83271f0a3cfc7bd404b87fe17842fb85c502f21d74025819d085d012e02585f722410386841801e81471b44436407388a200f200fc0a31c4601cc00f80e90be60a640a48457020e2282051c54700e617bc2e68299003e03a40724073803e03a42f985ef0b9a166c25d91cb0ea21304455810701d62dcc598845710aa1e1c4cb8c9a803f17cc2f785cd003e01cc14583691f3e001481380a308aa0d942f785cd0225028e4088e2480e717cc14c8073020e22640de8455142901ce07085ef0b9a0a64194854701f5007e2f5801f01c2028c00f80e10bde173414c80fb003e01cc07040fb8a96288a070c5f30bde173414c80e108a205a42a380e59c462aea070ce231555007e2f985ef0b9a001400f801d01c200f422580eb0a8e2a9455689571221038600e80050be617bc2e682990bd6111c22889ff0a8e004447d895714f5007e00285f307fe0384228845501d61b4479f8b91237a212417180ed16fa007a070c0050bde03842e68e23154a1c1413a8559121d038600285f301c2039471189c681cb115479f8e2310bd038600285f31c4635c2004c00916290376004857881b3002441a40a580122da202bc009028d00de5b98b0b20b5006e28881970a8a) (ReplayFast.packedGroup 6 0x8c01483e5012e0064042803500220ca4004802700660d7c6088bad03be2c7a016c011001e0d3430585c50b8e00c400c808505c6003c0e180110a8e003400486050b8e0d342cc856b078e00b4045856e8067002460a8bb103be2c8a014c00f0032070c0088547001a002430585c50c0a171c01482e3069a16642b583c70ade022c01680850063066c853839916e100b62e285c3124e143448e40298022170c01a80190a8e2bd4194800d0c16171c5768e2d010a00e458283c70b1615bc1ca8af901160de4478400f805215ac0078e2d001a129401d8ad4801f00cc0078e2d0f1a014a007c00d005215ac25280091c5a003c01d8b9e801f00b4007804c805b00bc0168031161a04bc59b400f83de002400c8085002205b409185470652003425285c50b86171c030865d1f8200ec047800e809b00645e081d3172d00ce008803506aa162c014c00d02b201f40088019001218142e185c70b320fbc03b82150066022c764828d04c200a2019c011001218142cc83eb001a0ee400c832909ae116c026805100662fac6008bc100bb0ec40d34033802200243028599069a00640198c59182a320c63e8bd7037205ca028c03518e2296437a8c2c80670024302859900220d3400c832905922f5437b90ad18f2199c1d68c2318ce2f9c0198e74809b006401a8af115ea2b7458280eb0aa60d8200cc051002201341f283ef001a0ee40ae82090a8e06c4716801917f2014a02bc5c50b860a147118c9e80a3004402683eb020e092c61c807900510136008800d094a002430285990a8e04b42b5823d0076092c5d1403b8b8a170c2e381ad011600ea020c261184d00ee3ca8092806b10f40064011801a10f40208011000600d419a833d00760f9c63640418022000c01a8335001a03c42e385c310fa10f45a2811b185900d6008805701e22b3408d8ae480232bf4006843d000617142e38035002100ee00185c50b8e00461848010806b000c0088c710b8a171c305801500060ccc1bb800d0012321c60e83e707120e440628c7d165200b401a8c7308b614f472940358b1600341dc85a3009e01ec56b400d8b4616a4006844280230dc419d833518ad0036305860509ea01cc0088035009a00342c5804100ca0edc01d85c50b860c8a01dc0030b86171c19385250a7200ec19d887d01e2046c5a1403b818a01442e18c5f17be324401980dd189a09241318261021e0a8402e400d80ca013401a80110b8a171c18483911dea0b3c36790e900fe2ddc01d8b29169200345c64073809a000c01a8011079600242e285c7183a0cd40398c110612194c09283e7007501fe29c808480cb323c0048c1f009a000c01a80110b8a171c19d833518c631d418483910ca62cac0ef8bb8809b168c2d48443068e0042020c01100820d1c04d4041800600d430585c50c0a170c2e38c3909ea0cec19a8041185630b40268120806b00d457e805780122b842e380f1159a037c8be8c491592077c56a403595ca046c4ee4011806a004457e40358022002430285990b4616a40b68065190e01fc00485c30006026c1a18c1d191e30e462f83a504c600d4019824917be015c626409b8b4616a422140958372036202bc15303e206e402b409180122f340dc8c0880cb00446438009020e05b4008809115ae019480c4091801218142cc80110b4616a403fc33918be31742214065991e0e94087811b1c6e2d241ec90c3035100460048065002205b40668ae080cb01940788b4680cb037c2e3807f19c6019203fc11b1869019630585c50b86171c624917d186a2ed41ce8267012206b2008c6050c1613c42e185c700222c041d284dd01361c4c34a80a501e22b3406f807f19c621f48be8aed06520194564407f8012046c80c401180220cf404a84dd01361c443898b350d2a01fc0878d510352221c055811b166502ae0a6816a80ff0cf400180090b46171c2d48443015630145458de901be3124019807f174502ae00486050c1a170c13381f504c50256004833d0c0a16642d185c30b8e16a460f8095187a110c13180f1006a08e40848b4b17c631240aa8bb8812b0cf40018547012a30f40878009183e181408d8257169608f4017805d17c502562e1861f1879004600485c30542004460f8c3d04c209245c782a318a1004615086050c1613c42e184dd01361c443898b350d2a029419e80030a8e004408781170b49004619e85c7007a00742e285c300c6354449581a9046e07143648aa9012a0042052cae5110a046c5688acd029a3c7204dc4dd074a17142e383d907ae0ca419e833706ee36aa047c08b207a069407d8f5902850216042808f15aa06e45cb408f837640d2042c00915c22e7c0db8bc480a700240298b17161a074c589407f83762ac2039c00915c20cec606403b8006171c0398dd680732bb45788ad5058a2b62013c009018a02ec58b402380462bb401d8ad4804700cc0188baa801300e400485a700fe008c013810b020e002430585c50c0a170c2e38325064210f427a81971e4e21f46828bb680ff16348204039804e092c01c810f0046170c03f899f008101fe2a380088073009c0d082170b8a170c083802b00ea03e4354801e805317142e18197011d009e01180090b4e088c11280ab0e4a151c2c6859500fe009c8208325007202da013c023055e000c2e281970012171c84384ed0a72)))) (q (q (ReplayFast.packedGroup 6 0x3a4011c06b003e1dc47ab8e23121e01cc465822f031206640458023122d01ce0128e231466243a035c067004a01ac45b89170506073c36b8a2b122501ae074800d108621b2032c479000d018e250803f08022fb443081370609015e2b2851a80a70b9c00140318062015c02989d48063015c4ea8031222201867ea810080bb001c13a86310415015e55e8a431239006e139863f0035014e01e8abd10d202c40cb891d0c2a2e7410b819f17dd01464c68283158d0136026805100a6074c6f583351bdd014e721833513410146026833b065e26840e98df2809b014402681d319960cb46634051995e074c662404d99620cb465b400180020f22022c001057d010e0008280808300040c2403f800222a201ec001145d00e60008c02806b000468940338002165a016c00115ed006e0008610801f00042f482450b8100360338003001a006c7118025001e26144508b9914f1003e7118273001e21fc08a8879094600a444e400f8b96388c5988031000e195c4b08d4101da003c016803c801f388c4b08273004a003c3b886d5093a295409f4031800228b200dc00d1c46000c00d8457015e1acc428401b8036388c0128031188a2d9a018c01b1836126471182730052260200dce23004a364c0069065003626148878d211f99006e711800d1b26001c8328025001e1dc43b9801b163200b42b18abe805b12a4612401b9eae08bc36a8aab0dc2414c61281db08be1d0a007cf4b18a5003679f800110da128c44182731c46000c0cb863f0c221a1c33c90d708961a8a004c985012640f2003c00d0a92003c00389bd006a0024002803311910026006800f000e26f400d8081001224c40188003005a0f2c76789bb0c6e0a0c14b84450a8a02744648a8d1c3500d60078007137a001c00788c9000e003c42d80310006016c0048931001a027c2a289be805b003c00389bd119200d442d802d0062000c02d800f000e0014175844d067e1c043a38991138100d60188003000e003c464800d001224c4019800505d615144df81a30a2e039c3a240338012001c0078931001a26ac2a283f507be26fa016c4a100332e445e782e303ed003e036800c8013003403680070062000c00688c9005a216c00789bb08a600640048004803300c40018007005a216c00789bb08a61f742508b91179e0b8c2db80ed0d463d7c49a89bc801f000400c8033000e00e401887dd17220ffc69982e301da3d7c4de89791d7225a400782f91926211a00cc00d000e23240188003005a216c002844d0013002400c4033800e00340198fff137500ce003802d10b623240188003001a114c01989bd00123bc4002402d8bba0032007c2f9060e4832003c007001a00b400d85c90101001e00680070bba0034016801b0102064445a4007805a001c0078163006a064c2be400f805a00fc0068545000e064c00680411d0a010c05e800e808729847f788f48083064c8cd874f0d92219a01fc03504fa1564481403b882203bc07f40398a8a003201ac00d0102006c0164007801a001c13e855901f1001e040801b000d00ce2a4800c8063153c006402d801a15244828a4315250036006803300620204045804b006a25b400f87710eaa1b5401686311526071c2b1850304d63fc42ab40359c460032016c00d1c4600cc0188081001a022c025802d137a25b4548801f0e0a1dc43bd82751eae1b5437387d9054900ce006802d0472019a018c00d005a019c0068b950c263df4006801f0ee23d5c01689bd004608ba017d029000500b60068e23001a00947be8905001a0094181808080530a643b886d521023e2c6d4400d801a00bc54a400d811a3df401689c30c7e00a407491130bc20032016c0450102002c01640298052184c0178f7d152900be7468a9e805300a40408631009600bc54a85fb032608bc36286bf0e961d648188c170512177c0378a9e805300a400e802f8002020425188a904e6270c016800b235a2a52016c97104ee1564485402991aa0202013c2eb0005008e3bd86e70ee21b547d781d323c900662a489bc8023016c08f400f8a9e000a006c0c1153d00260c7821a800f152444440018002001c06b835300023dd4035803f1f11001e00380090c0a1662003c0070b8e0004305860d021a04740004007801a001c00085c7001e2a2c06f8782801f00041a88c2b18720d4c61a860b0c1a18142e38b7b09ca00f420e8119024d001e2c58c35001e30b40038c38801f30d4001800f065630aa007c0010c1617142e3804306120c3c1688f75073100362c58186800f000462e834b18560cdc00140018046003c305860d0b86001c0008249230e098a000c00915ca3014008802300320ca40288c4100ba0002003c00d004600442a380068047008c00c85ab0b86009c05c8040804f00240118c0900322f340f78ae9018a024400883290b8a171c15082210d6e2cd473a81cd00c600bc5d3810f049e2d02011c60d0012181415e8027001a132c777858b004600440078019006a0ca400485ab0b8602e44c1826102da30d46028b59000230b461883a103e2053c04a40278b4600642d585c3004e2b3c004860d0c0a0af2013c60d0012181415e805680470d5c00680090c0a16641e3856b003217142e185c7011642ac0cd8085123a249c0d68312801f00340f1800f002200b401a8354801f0044007802d1c5a) (ReplayFast.packedGroup 6 0x3b4000802b0062003448f40318462071c36281d70eb209f402a8545006900ae55f89d30322246a010cbcf01da2e44171801f00120144883401b80a6060439780f4802f03b424e8273027e0fe4320801b00422fbc00b802d1dc9005e0ac80e91ede0efc00b8feb043e09bc34d859880431f54209401b893a03b4139813f07f240541378e7b002e006c0198b2f00b1006e24e901501da0fe413780171cf609cc09f8bef02ae008400d80648007016c0014023888a000a010c45b1ed9001e25b80068037101c003401180023df2007c0e514f1002e519800180460004005854f002215243188a4d094639ac010400b8002004401185d70a92006c31885f7149a128c005807b0a1e0e6c73585f51902038c007400b804615240088a4d0a9e006c318800b0c8e2ff430e400b8046152400081970a9e000c2eb800b11aa18c42f282f30bea096c01581630a75004600080230a9e000c2a4800b0036235431880311cd60bcc06d86c50e960044448890f043a016c0984011982e244400888928063002c01b8a510046153c00185d70a92006c46a8631006202d42508e6b00861ec407c84eb02c6114c4f2804111d9010e01186310a9239ac005854f0006010c2db80450056058c229805b194d011601186310a9239ac2a780430b6e006c32381970016000c2f2858b1c9209d42ac4043804600dc46a854900622e4405a403191aa00c40c78f411eb63ddc00e4041890a01ec003802100c6191c29d403194a2008c2eb88d50c6200c48d68193003a12342428f5b000e0b8c664806311dd00de00588d50822007401185d70a9218c400a803709d239ac015403791aa104404c400b800200dc00d80570016002401dc4ff01a500de2a480011e9a00dc02082751006010c401803a80870dac4e9404180023d3401b85490c6239242b58041119a032c4e94041800215247a68803006e00ee67f90d8806f152400d8035919e274425f89d8802b0bcc68740018046175c05f80230a9e000c02080150002175c2a4801b0c6217dc63f803701922b2c01d811d1e92010c01a85a1061d010e2a4819711760834799819f0099010600a80230bae0ffc4d58c4e807701145c24037802a089c011401580da008a000c023002a30bc2eb85f7000207ca00ac0230a92125401d8015006e0fa4011863112fa10542eb80f300bd00de3188043004615240cb801b12fe12544e480370082033c43083dd0b4202241ce40418046152431880410bee175c01d85990b0212544e48f9d016e2b2c7b08087006a25dc16e80bf13561b3c77e4041892a272401185d71f3a081c2c6804f027900ee2a78022806f008c2eb8631080e0102018c193045e1b1435f8759206201ba011c01b00ae007c28180230096002402880470a29008e00d80570a062354318801d0bc2029a00dc53f0a8a00240288d01003500566648014803f008c01d801b006e09f4011803b0ab2007a004c0090061015e004828880a300240d6404780123f5201fc009135100ee00489de80730024542403780122b1a017c00911a5009600488fe80470024011803103263f5431f80251566010c00384851a1d0096004802504e6008c01881931faa20a424e822f20661b144a981230e96085c09f80ed006e295c0178926806f2fbc31f8f23006d00960048273004600c40c98fd504ea08bc362874b0962249c0cb802517de085c0f4808307f203b40178c9507f6295c33c8038805f00240598d49005e2a02012c009004600c40c9801b00a208bc795863f04ea0aec03a8fd5156600ec58c80731501008e00d8a32803f0024493401b8012006c00f800b00c1007e004801f0046277a00dc009003e277c00d802386ea1564493401f801209cc0128a81004644a452b801f156600fc2bd8289124e447c7d986c700621c7c4d1854b092e000c7f98a5d000d00fe00480250bc218d431382750a622634540802314ae249c88f818b0d8a1afc3a586cb1e6e0a2429f80570061009600480232252007c5598a57091a00a4080402384e6128c01f401f81d2002400f8a5707ce127431984bb10522dcc27b84c506c61784126401f801200c40c9822f0d8a1d2c24e8023003e13dc06883eb051236640014023893a0fc4282401f801220a46ef401b8012007c559801b090a017200fc00910520a4a00dc0091566006c00f800900163f5200fc0091a1e002c0d6401b8012120c00e84851e7e001c03a8fdf02c62c72004c0251466006c0238008801b2afc52189d680130024006839f00cd002600d8009008e019a004c023003a0094436863f0086001c004801f01c21dc43bc89211eae1c6c3958741045e036c049844700e10026711802501523484004903d0506405c1794023804600340518066808f2b0c00f4025808e008e00f87711eae447c00dc0231c460094035808b11f2247c2238f4b0ee21de438d872b0e8201dc2518071000e1f0c2fc801b119901de0128e2300d6022c2f3891e80d7388c0128023094201ac476848d07c6269a035c0251c4601ac48f80230da2003400f87710ee61b5448d85631b522c640918cd3000d01ce6c9800680d7009441780231c463d5479f883a804b00942f5802980963df2012c08b11a1008e0358e23004601cc01288cd1c461ec400f87710daa246c0e391e50526247a012ce2300e6008c24e802504e6247c014891a80e7)) (q (ReplayFast.packedGroup 4 0x74247826911d9008e00480f901de008c532861a8047002c13e80208027004c13e8015043a030a009c00b007600540658022800b0014006803b0016435a002c00d000a00542e88012804f009c050401f804209fc45c40158076002c309856d003d00260048014800f0004003401f803e00aa012c01f0069002612d80088047007c4e94021803e2332002c01f0009006600f89d6800f00940048007122e122c2a4854f123e008c013802901261daa003c0090a9e002c48f8269000e240479f802101f1001e004826911e624a4767898f0796129400c80068053157c494402191e60084012c00d120100862b28048803f01b4004401b8a8a002200bc54f0011005665180088023000c0e04009801a005400480e9032e014400b8011167200f2008c009093a09cc0748011032e01447728bdd00d219e401640118022006c0288099001201448238217083e007a004c009002b007400d80208013005401286c50e9603a475a8008804b03a485c8008802b005400282e30036009436286c90eb21bfc2fe803f003a05bc07483570012335400f4025a23e00ba00ac001002a00e413e85590049005600d80290016002401387f50036007400a402989160086687800b00a1006e008804680330d6400d400d801a1524014800d894200840368019179e) (q (ReplayFast.packedGroup 2 0x1a006c00d110100560068962802700345394011801a23ea007c00d14fd001e00d8025000b003401d8005000e004c0048001001622840078019012603bc10e82370d8a41ec00b801080270014003803b0016000400c847113090016006803b0ba2005400280130016008401188b9003e449473f81e11ee2) (ReplayFast.packedGroup 1 0x170016006c00380050032004c000800f000600340048011015a0052001c007000a006400980110006047a00cc001004e001448c8abb0322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33341 : (runProg 6 (evenMask 217) (s33341,get4 s33341 0) p33341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h22 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u86 := (R u22 Z1076 22)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s33341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4583,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1158 71),Z5680,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6490,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),(R Z7574 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1562,(R Z5784 u117 117),Z1562,Z1562⟩,⟨Z2347,Z6664,Z2347,Z2347⟩,⟨Z3413,(R Z7740 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5156 u84 84),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1755,Z6018,Z1755,Z1755⟩,⟨(R u57 Z2512 57),(R Z6870 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3653⟩,⟨⟨(R u65 Z853 65),(R Z5495 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z6318 u80 80),Z1931,Z1931⟩,⟨(R u120 Z2860 120),(R Z7384 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4695 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1207 u56 56),Z5700,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2159 u58 58),Z6524,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3255,(R Z7608 u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z317 7),Z4893,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1606,(R Z5834 u117 117),Z1606,Z1606⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6786 u80 80),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3503,(R (R Z7763 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5183 u84 84) u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u107 Z1799 107),Z6076,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2602 116),Z6983,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3715⟩,⟨⟨Z917,Z5598,Z917,Z917⟩,⟨(R u7 Z1981 7),Z6360,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z7448 u28 28) u80 80),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4766 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1365 u11 11) u25 25) u28 28),Z5730,(R (R (R Z1365 u11 11) u25 25) u28 28),(R (R (R Z1365 u11 11) u25 25) u28 28)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R Z6566 u28 28),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u126 Z3306 126),(R Z7656 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5101 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1658 u80 80),(R Z5864 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2433 107),(R Z6814 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3564,(R Z7799 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5446,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1845,Z6134,Z1845,Z1845⟩,⟨(R u116 Z2694 116),Z7139,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3762⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5628 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z6402,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),(R Z7502 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4324⟩⟩,⟨⟨⟨Z164,(R Z4834 u117 117),Z164,Z164⟩,⟨(R (R Z1442 u84 84) u90 90),Z5763,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2304,(R Z6616 u108 108),Z2304,Z2304⟩,⟨Z3353,Z7705,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R Z5133 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1706,Z5986,Z1706,Z1706⟩,⟨Z2463,(R (R Z6844 u28 28) u108 108),Z2463,Z2463⟩,Z3614⟩,⟨⟨Z775,Z5467,Z775,Z775⟩,⟨Z1897,Z6268,Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z7336,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3830⟩,⟨⟨(R u22 Z1089 22),(R Z5649 u117 117),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u120 Z2064 120),(R Z6436 u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7530 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4636 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1167 71),Z5685,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6498,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7588 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z291 78),Z4877,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1584,Z5818,Z1584,Z1584⟩,⟨(R u62 Z2356 62),Z6678,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R (R Z7744 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R Z5168 u84 84) u117 117),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1759,Z6040,Z1759,Z1759⟩,⟨(R u121 Z2541 121),(R Z6880 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨Z864,Z5501,Z864,Z864⟩,⟨Z1951,(R Z6330 u80 80),Z1951,Z1951⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7405 u80 80),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4716 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u121 Z1276 121),Z5707,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z6536 u28 28),Z2171,Z2171⟩,⟨Z3260,Z7622,Z3260,Z3260⟩⟩,⟨⟨(R u71 Z322 71),(R Z4900 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5841,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6795,Z2404,Z2404⟩,⟨Z3512,Z7770,Z3512,Z3512⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5189 u84 84) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1818,(R Z6086 u108 108),Z1818,Z1818⟩,⟨Z2631,Z7003,Z2631,Z2631⟩,Z3733⟩,⟨⟨Z942,Z5606,Z942,Z942⟩,⟨(R u7 Z1990 7),Z6368,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z7456 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4802,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u75 Z1373 75),Z5736,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2255,Z6580,Z2255,Z2255⟩,⟨Z3320,Z7667,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z342 7),(R Z5119 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),Z5954,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),Z6823,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3570,(R Z7823 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),(R Z5450 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1851,(R Z6154 u108 108),Z1851,Z1851⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7159 u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3778⟩,⟨⟨(R u29 Z1038 29),Z5633,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2024,(R Z6410 u28 28),Z2024,Z2024⟩,⟨Z3018,(R Z7508 u108 108),Z3018,Z3018⟩,Z4344⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4839,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u29 Z1461 29),Z5768,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2318 u61 61),Z6628,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3372,(R Z7714 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z5138 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1724,Z5994,Z1724,Z1724⟩,⟨(R Z2477 u64 64),Z6849,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3620⟩,⟨⟨(R Z782 u14 14),Z5472,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1908,(R Z6280 u108 108),Z1908,Z1908⟩,⟨(R u62 (R u22 Z2792 22) 62),Z7340,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩,Z3839⟩,⟨⟨(R (R u22 Z1102 22) u30 30),Z5657,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u120 Z2072 120),Z6448,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7538,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4656,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1174 71),(R Z5689 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6506,Z2136,Z2136⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7592 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4883,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1597,Z5823,Z1597,Z1597⟩,⟨(R u126 Z2377 126),(R Z6698 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,(R Z7751 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z557,(R Z5173 u84 84),Z557,Z557⟩,⟨Z1763,Z6052,Z1763,Z1763⟩,⟨Z2560,Z6950,Z2560,Z2560⟩,Z3691⟩,⟨⟨(R u26 (R u22 Z881 22) 26),Z5508,(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1963,(R Z6340 u80 80),Z1963,Z1963⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7417 u80 80),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4755 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5712,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,(R Z6546 u28 28),Z2187,Z2187⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7637,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5091 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1639,Z5846,Z1639,Z1639⟩,⟨Z2425,Z6799,Z2425,Z2425⟩,⟨Z3531,Z7777,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z684 78),Z5435,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1823,Z6108,Z1823,Z1823⟩,⟨(R u116 Z2643 116),(R Z7097 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3739⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5611,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1996 7),Z6378,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R (R Z7470 u80 80) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4807,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u75 Z1384 75),(R Z5743 u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2259,Z6590,Z2259,Z2259⟩,⟨Z3326,(R Z7678 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5123 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1692 65),(R Z5970 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z6832,Z2443,Z2443⟩,Z3579⟩,⟨⟨(R u7 Z720 7),Z5456,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1860 116),Z6240,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7311,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3792⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5638,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2041,Z6418,Z2041,Z2041⟩,⟨(R u57 Z3029 57),Z7515,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4367⟩⟩,⟨⟨⟨Z194,(R Z4845 u117 117),Z194,Z194⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5773,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2332,(R Z6638 u108 108),Z2332,Z2332⟩,⟨Z3380,Z7722,Z3380,Z3380⟩⟩,⟨⟨(R u26 Z460 26),(R Z5146 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1735,Z6002,Z1735,Z1735⟩,⟨(R Z2501 u108 108),Z6856,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3637⟩,⟨⟨(R u1 Z814 1),Z5486,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u117 117),(R Z6298 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2839,(R (R Z7358 u28 28) u108 108),Z2839,Z2839⟩,Z3859⟩,⟨⟨(R u7 Z1137 7),Z5662,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2076 120),Z6460,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7547,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1184 22),(R Z5694 u117 117),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2145,Z6514,Z2145,Z2145⟩,⟨(R (R Z3232 u61 61) u64 64),Z7599,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4888,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1602 u93 93),(R Z5828 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2386 126),Z6739,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,(R Z7758 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u75 Z574 75),(R Z5178 u84 84),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1788,Z6060,Z1788,Z1788⟩,⟨(R Z2585 u58 58),(R Z6972 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3707⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5592,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1974 u118 118),Z6352,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7438 u80 80),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4761 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,Z5725,Z1341,Z1341⟩,⟨(R u107 (R u75 Z2230 75) 107),(R (R Z6554 u28 28) u108 108),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3302 126),(R (R Z7648 u28 28) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z334,(R Z5096 u84 84),Z334,Z334⟩,⟨Z1654,Z5855,Z1654,Z1654⟩,⟨Z2429,(R Z6808 u28 28),Z2429,Z2429⟩,⟨Z3548,(R Z7787 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z696 78),(R Z5439 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1831,Z6116,Z1831,Z1831⟩,⟨(R u116 Z2649 116),(R Z7114 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3753⟩,⟨⟨Z976,Z5616,Z976,Z976⟩,⟨(R u71 Z2012 71),Z6390,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),(R Z7491 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨Z157,Z4828,Z157,Z157⟩,⟨Z1427,(R Z5749 u117 117),Z1427,Z1427⟩,⟨(R Z2264 u43 43),Z6606,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3339,(R Z7691 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z370 71),(R Z5128 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1700 65),Z5978,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,(R Z6840 u28 28),Z2454,Z2454⟩,Z3594⟩,⟨⟨(R u71 Z746 71),Z5462,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R Z6254 u28 28),Z1879,Z1879⟩,⟨(R Z2743 u61 61),(R Z7322 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3806⟩,⟨⟨(R u22 Z1082 22),(R Z5643 u117 117),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2055 u56 56),Z6428,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3046 121),(R Z7524 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4437⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4853,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u29 Z1555 29),Z5778,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2342,Z6652,Z2342,Z2342⟩,⟨Z3386,(R Z7735 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z479 78),(R Z5151 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1746,Z6010,Z1746,Z1746⟩,⟨(R (R Z2505 u80 80) u108 108),Z6863,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3645⟩,⟨⟨(R u65 Z845 65),(R Z5490 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z6308 u80 80),Z1925,Z1925⟩,⟨(R Z2850 u56 56),(R Z7366 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3863⟩,⟨⟨(R u7 Z1145 7),Z5667,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z6472,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7561 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4624,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1161 71),Z5681,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6492,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),(R Z7578 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z247,(R Z4864 u117 117),Z247,Z247⟩,⟨(R u29 Z1566 29),(R Z5785 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2348,Z6670,Z2348,Z2348⟩,⟨Z3415,(R Z7741 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u75 Z525 75),(R Z5165 u84 84),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1756,Z6020,Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z6871,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R u65 Z854 65),Z5497,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R Z6320 u80 80),Z1937,Z1937⟩,⟨Z2868,Z7385,Z2868,Z2868⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1217 120),Z5701,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2160 u58 58),Z6530,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3257,Z7612,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z318 71),(R Z4894 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1614,Z5837,Z1614,Z1614⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6787 u80 80),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3505,(R (R Z7765 u28 28) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z599,(R Z5185 u84 84),Z599,Z599⟩,⟨(R u107 Z1805 107),Z6078,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2611 u118 118),(R Z6988 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3725⟩,⟨⟨Z926,Z5600,Z926,Z926⟩,⟨(R u7 Z1984 7),(R Z6362 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4767 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1368,Z5731,Z1368,Z1368⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6568 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3317,Z7660,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),(R Z5115 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,(R Z5865 u117 117),Z1659,Z1659⟩,⟨(R u107 Z2434 107),(R Z6819 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3566,(R Z7808 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z703 78),Z5447,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u116 Z1847 116),Z6138,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2695 116),(R Z7141 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3763⟩,⟨⟨Z1023,Z5630,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z6404,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7503,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4328⟩⟩,⟨⟨⟨Z166,Z4836,Z166,Z166⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5764 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2310,Z6618,Z2310,Z2310⟩,⟨Z3355,Z7706,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5134 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,Z5988,Z1712,Z1712⟩,⟨Z2469,(R Z6845 u28 28),Z2469,Z2469⟩,Z3615⟩,⟨⟨Z777,Z5468,Z777,Z777⟩,⟨Z1898,Z6270,Z1898,Z1898⟩,⟨(R u62 (R u22 Z2781 22) 62),Z7337,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,Z3833⟩,⟨⟨(R (R u22 Z1098 22) u30 30),Z5652,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2067,Z6438,Z2067,Z2067⟩,⟨(R u121 Z3057 121),Z7533,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4643,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1169 71),Z5686,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6500,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),(R Z7589 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4879 u117 117),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1586,(R Z5819 u117 117),Z1586,Z1586⟩,⟨(R u62 Z2360 62),Z6680,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3445,(R Z7748 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z5170 u84 84),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1760,(R Z6044 u80 80),Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z5502,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1954,(R Z6332 u80 80),Z1954,Z1954⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7408 u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨Z35,(R Z4719 u117 117),Z35,Z35⟩,⟨(R u121 Z1277 121),Z5709,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u108 108),(R Z6538 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3261,(R Z7623 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u71 Z324 71),Z4903,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1633,Z5842,Z1633,Z1633⟩,⟨Z2411,(R Z6796 u28 28),Z2411,Z2411⟩,⟨Z3527,Z7771,Z3527,Z3527⟩⟩,⟨⟨(R u78 Z632 78),(R Z5192 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1819,Z6090,Z1819,Z1819⟩,⟨Z2632,Z7062,Z2632,Z2632⟩,Z3735⟩,⟨⟨Z943,Z5607,Z943,Z943⟩,⟨(R u7 Z1992 7),Z6370,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R (R Z7457 u80 80) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u75 Z1375 75),Z5738,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2256,Z6584,Z2256,Z2256⟩,⟨Z3322,(R Z7669 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z343 7),(R Z5120 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1677 1),Z5956,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2439 107),(R Z6825 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3572,(R Z7845 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),Z5452,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 Z1854 116),Z6158,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7295 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3780⟩,⟨⟨(R (R Z1072 u86 86) u117 117),(R Z5634 u117 117),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2030,(R Z6412 u28 28),Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R Z7512 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4347⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4842,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5769,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2319 u61 61),Z6632,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3373,Z7718,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R Z5141 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1726,Z5996,Z1726,Z1726⟩,⟨(R Z2480 u64 64),Z6850,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3632⟩,⟨⟨Z783,Z5481,Z783,Z783⟩,⟨(R Z1918 u117 117),Z6284,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2825,Z7347,Z2825,Z2825⟩,Z3840⟩,⟨⟨Z1129,Z5658,Z1129,Z1129⟩,⟨(R u120 Z2073 120),Z6450,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3071,Z7539,Z3071,Z3071⟩,Z4473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4659 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1175 71),Z5691,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,Z6508,Z2140,Z2140⟩,⟨Z3211,(R (R Z7593 u28 28) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z306 7),Z4884,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1598,(R Z5824 u117 117),Z1598,Z1598⟩,⟨(R u126 Z2380 126),(R Z6700 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R Z7753 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z559,(R (R Z5174 u84 84) u117 117),Z559,Z559⟩,⟨Z1764,Z6054,Z1764,Z1764⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6955 u108 108),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3692⟩,⟨⟨(R u26 (R u22 Z882 22) 26),Z5588,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1965,(R Z6346 u80 80),Z1965,Z1965⟩,⟨(R u120 (R u116 Z2922 116) 120),(R (R Z7424 u28 28) u80 80),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4756 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5713 u117 117),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z2188 u108 108),(R Z6548 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3293 126),(R Z7639 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5092 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1641,(R Z5848 u117 117),Z1641,Z1641⟩,⟨(R Z2426 u43 43),Z6800,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3534,Z7782,Z3534,Z3534⟩⟩,⟨⟨(R u78 Z686 78),Z5436,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1825,(R Z6110 u80 80),Z1825,Z1825⟩,⟨(R u116 Z2645 116),Z7101,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3741⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5612,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),Z6380,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z7474 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4809 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u75 Z1386 75),Z5745,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2260,Z6592,Z2260,Z2260⟩,⟨Z3328,(R Z7682 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z364 71),(R Z5125 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1694 65),(R Z5972 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2444 107),Z6833,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3589⟩,⟨⟨(R u7 Z725 7),Z5457,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1863 116),Z6244,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2735,Z7314,Z2735,Z2735⟩,Z3801⟩,⟨⟨(R u22 Z1077 22),(R Z5639 u117 117),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2052,Z6420,Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z7517,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4421⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4847,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5774,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2334,(R Z6640 u108 108),Z2334,Z2334⟩,⟨Z3382,(R Z7729 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z462 u14 14),(R Z5147 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1739,Z6004,Z1739,Z1739⟩,⟨(R (R Z2502 u80 80) u108 108),Z6857,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3641⟩,⟨⟨(R u1 Z823 1),Z5487,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u117 117),(R Z6300 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2842,(R Z7359 u28 28),Z2842,Z2842⟩,Z3860⟩,⟨⟨(R u7 Z1139 7),Z5664,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,Z6464,Z2078,Z2078⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7548 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4679 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,Z5696,Z1187,Z1187⟩,⟨Z2149,Z6516,Z2149,Z2149⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7601 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4889,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1603 u93 93),Z5830,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2388 126),Z6742,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R (R Z7759 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u75 Z575 75),(R (R Z5179 u84 84) u117 117),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R Z1789 u43 43),Z6068,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6973,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3708⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5593,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1975 u118 118),Z6354,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),(R (R Z7444 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3997⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4762 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1359,Z5726,Z1359,Z1359⟩,⟨(R u107 Z2232 107),(R (R Z6556 u28 28) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3303 126),(R Z7649 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5097 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1655 u80 80),Z5856,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2430,Z6810,Z2430,Z2430⟩,⟨Z3550,Z7788,Z3550,Z3550⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5441,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1833,Z6124,Z1833,Z1833⟩,⟨Z2658,Z7122,Z2658,Z2658⟩,Z3754⟩,⟨⟨Z982,Z5625,Z982,Z982⟩,⟨(R u71 Z2013 71),Z6392,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z7492,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z161,Z4830,Z161,Z161⟩,⟨Z1430,Z5752,Z1430,Z1430⟩,⟨Z2295,Z6608,Z2295,Z2295⟩,⟨Z3341,(R (R Z7693 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z386 u80 80),(R Z5130 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u65 Z1701 65),Z5980,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2458,(R Z6841 u28 28),Z2458,Z2458⟩,Z3595⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5463,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1893,(R Z6256 u28 28),Z1893,Z1893⟩,⟨(R Z2744 u61 61),Z7326,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3823⟩,⟨⟨(R u22 Z1083 22),Z5645,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u120 Z2059 120),Z6430,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7525 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4857,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u29 Z1556 29),(R Z5779 u117 117),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2344,Z6656,Z2344,Z2344⟩,⟨Z3388,(R Z7736 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z484 78),(R Z5152 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1749,Z6012,Z1749,Z1749⟩,⟨(R (R Z2506 u80 80) u108 108),Z6864,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3647⟩,⟨⟨(R u65 Z847 65),Z5492,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1926,(R (R Z6310 u28 28) u80 80),Z1926,Z1926⟩,⟨(R u120 Z2856 120),Z7371,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3864⟩,⟨⟨(R u7 Z1146 7),(R Z5668 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z6476,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3191 62),(R Z7563 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4628,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1163 71),Z5682,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z6494 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),Z7582,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4866,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u29 Z1568 29),Z5788,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 Z2351 62),Z6672,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3417,(R Z7742 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z5166 u84 84),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1757,Z6026,Z1757,Z1757⟩,⟨(R u57 Z2521 57),Z6873,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩,⟨⟨(R u65 Z856 65),Z5498,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1945,(R Z6324 u80 80),Z1945,Z1945⟩,⟨Z2869,(R Z7402 u80 80),Z2869,Z2869⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1228 120),(R Z5703 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2161 u58 58),Z6532,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3258,Z7618,Z3258,Z3258⟩⟩,⟨⟨(R u71 Z320 71),Z4896,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5838,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z6788 u80 80),Z2401,Z2401⟩,⟨Z3506,(R Z7767 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u29 Z615 29),(R Z5186 u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u107 Z1808 107),Z6080,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2613,(R Z6992 u28 28),Z2613,Z2613⟩,Z3727⟩,⟨⟨Z938,Z5601,Z938,Z938⟩,⟨(R u7 Z1986 7),(R Z6364 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R (R Z7452 u28 28) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u75 Z1370 75),Z5732,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2253,Z6572,Z2253,Z2253⟩,⟨Z3318,Z7661,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R Z5116 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),Z5868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z6821,Z2435,Z2435⟩,⟨Z3568,(R Z7812 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5448,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1848,Z6142,Z1848,Z1848⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7146,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3775⟩,⟨⟨(R u29 (R u22 Z1028 22) 29),Z5631,(R u29 (R u22 Z1028 22) 29),(R u29 (R u22 Z1028 22) 29)⟩,⟨(R u71 Z2022 71),Z6406,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7504,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4332⟩⟩,⟨⟨⟨Z185,Z4837,Z185,Z185⟩,⟨(R Z1445 u84 84),Z5766,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2313,Z6620,Z2313,Z2313⟩,⟨Z3357,(R Z7708 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5136 u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1714,(R Z5990 u28 28),Z1714,Z1714⟩,⟨Z2472,(R Z6847 u28 28),Z2472,Z2472⟩,Z3616⟩,⟨⟨(R Z779 u14 14),(R Z5469 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1899,Z6272,Z1899,Z1899⟩,⟨(R u62 Z2789 62),Z7338,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3835⟩,⟨⟨(R (R u22 Z1100 22) u30 30),Z5653,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u120 Z2068 120),Z6440,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7534,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),Z5687,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7590 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1588,Z5821,Z1588,Z1588⟩,⟨(R u62 Z2362 62),Z6688,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3446,(R Z7749 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5171 u84 84),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1761,Z6046,Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨(R u22 Z877 22),(R Z5504 u117 117),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1957,(R (R Z6334 u80 80) u108 108),Z1957,Z1957⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7410 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4731,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5710,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2185 u108 108),(R Z6542 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3263,(R Z7629 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u71 Z325 71),(R Z5089 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1634,(R Z5843 u117 117),Z1634,Z1634⟩,⟨Z2417,Z6797,Z2417,Z2417⟩,⟨Z3528,(R Z7772 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R Z651 u93 93),Z5431,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1820,Z6092,Z1820,Z1820⟩,⟨(R Z2637 u52 52),(R Z7076 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3737⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5609,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z6374,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R Z7458 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u75 Z1377 75),(R Z5739 u117 117),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2257,(R Z6586 u108 108),Z2257,Z2257⟩,⟨Z3323,Z7673,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z344 7),(R Z5121 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1678 1),Z5958,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2440 107),(R Z6829 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3574⟩,⟨⟨(R u7 Z714 7),Z5453,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 Z1856 116),Z6168,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2706 116),(R Z7301 u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3782⟩,⟨⟨(R (R (R Z1073 u86 86) u93 93) u117 117),Z5636,(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨Z2032,Z6414,Z2032,Z2032⟩,⟨(R u57 Z3020 57),Z7513,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4843,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5770 u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2320 u61 61),Z6634,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3375,(R Z7719 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z5142 u84 84),Z440,Z440⟩,⟨Z1729,Z5998,Z1729,Z1729⟩,⟨Z2482,Z6851,Z2482,Z2482⟩,Z3633⟩,⟨⟨(R Z784 u14 14),Z5482,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1919,Z6292,Z1919,Z1919⟩,⟨Z2836,(R Z7349 u108 108),Z2836,Z2836⟩,Z3854⟩,⟨⟨(R u7 Z1132 7),(R Z5659 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,Z6452,Z2074,Z2074⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7541,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4667,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1177,Z5692,Z1177,Z1177⟩,⟨Z2141,Z6510,Z2141,Z2141⟩,⟨Z3228,(R Z7594 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z308 7),(R Z4885 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1600 u93 93),Z5826,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2382 126),Z6708,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,(R Z7754 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z561,(R Z5176 u84 84),Z561,Z561⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6961 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3694⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z5590,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1971 u118 118),(R Z6348 u80 80),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7428 u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4757 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z5715,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),(R Z6550 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3294 126),(R Z7643 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5094 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1643,(R Z5849 u117 117),Z1643,Z1643⟩,⟨(R Z2427 u43 43),Z6801,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3545,(R Z7783 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z687 78),Z5437,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1827,(R Z6112 u80 80),Z1827,Z1827⟩,⟨(R u116 Z2646 116),(R Z7108 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3750⟩,⟨⟨Z971,(R Z5613 u117 117),Z971,Z971⟩,⟨(R u71 Z2007 71),Z6382,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),(R (R Z7475 u80 80) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4812,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1389,Z5746,Z1389,Z1389⟩,⟨Z2261,Z6600,Z2261,Z2261⟩,⟨Z3333,(R Z7684 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),(R Z5126 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1695 65),Z5974,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2446 107),(R Z6835 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3591⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5458,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R Z1866 u108 108),Z6248,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2740 u61 61),(R Z7316 u108 108),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3803⟩,⟨⟨(R u22 Z1079 22),Z5641,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2053 u56 56),Z6424,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),(R Z7518 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4424⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4848,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1553,(R Z5775 u117 117),Z1553,Z1553⟩,⟨Z2336,Z6642,Z2336,Z2336⟩,⟨Z3384,(R Z7733 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z473 78),(R Z5149 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1743,Z6006,Z1743,Z1743⟩,⟨(R (R Z2503 u80 80) u108 108),Z6858,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3642⟩,⟨⟨(R u65 Z840 65),Z5488,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u117 117),(R Z6304 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2848 u56 56),(R Z7361 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3861⟩,⟨⟨(R u7 Z1141 7),Z5665,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,⟨(R Z3120 u108 108),Z7552,(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4687,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1193 22),Z5697,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2151,(R Z6518 u108 108),Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),Z7606,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4890 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1604,Z5831,Z1604,Z1604⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6773,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3500,(R Z7760 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u75 Z580 75),(R Z5181 u84 84),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R Z1790 u43 43),Z6072,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2589 116),Z6976,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3712⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5596,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1976 u118 118),Z6356,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2940 57),(R (R Z7446 u28 28) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4763 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5727,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z6558 u28 28),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7651 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5098 u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1656 u80 80),(R Z5858 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2431,Z6812,Z2431,Z2431⟩,⟨Z3551,(R Z7791 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5443,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1836,(R Z6130 u28 28),Z1836,Z1836⟩,⟨Z2665,(R Z7131 u28 28),Z2665,Z2665⟩,Z3756⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5626,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z6398,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z7495,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨Z162,Z4831,Z162,Z162⟩,⟨Z1439,Z5761,Z1439,Z1439⟩,⟨Z2297,Z6612,Z2297,Z2297⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),(R Z5131 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),Z5982,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z6842 u28 28),Z2459,Z2459⟩,Z3596⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5465,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z7333 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3824⟩,⟨⟨(R u22 Z1086 22),Z5646,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2061,Z6432,Z2061,Z2061⟩,⟨(R u121 Z3048 121),(R (R Z7527 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u29 Z1557 29),Z5781,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2345,(R Z6658 u108 108),Z2345,Z2345⟩,⟨Z3390,(R (R Z7737 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5153 u84 84) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1750,(R Z6014 u108 108),Z1750,Z1750⟩,⟨Z2507,(R Z6865 u108 108),Z2507,Z2507⟩,Z3649⟩,⟨⟨(R u65 Z849 65),Z5493,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R (R Z6312 u28 28) u80 80),Z1928,Z1928⟩,⟨(R u120 Z2857 120),Z7377,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3866⟩,⟨⟨(R u7 Z1148 7),Z5670,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),(R Z6480 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7568 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1165 71),(R Z5683 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6496 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7584 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z288 78),Z4867,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1572,Z5817,Z1572,Z1572⟩,⟨(R u62 Z2354 62),(R Z6674 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,(R Z7743 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z5167 u84 84),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1758,Z6028,Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R Z6874 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩,⟨⟨Z859,(R Z5499 u117 117),Z859,Z859⟩,⟨Z1950,(R Z6328 u80 80),Z1950,Z1950⟩,⟨(R Z2877 u117 117),(R Z7403 u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4715 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5704 u117 117),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z2162 u58 58),(R Z6534 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3259,Z7620,Z3259,Z3259⟩⟩,⟨⟨(R u71 Z321 71),(R Z4899 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5839 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,(R (R Z6789 u80 80) u108 108),Z2403,Z2403⟩,⟨Z3509,Z7769,Z3509,Z3509⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5188 u84 84) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1814 u67 67),Z6084,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2626,(R Z6995 u28 28),Z2626,Z2626⟩,Z3729⟩,⟨⟨Z940,(R Z5604 u117 117),Z940,Z940⟩,⟨(R u7 Z1987 7),Z6366,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z7455 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4801,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1372,(R Z5734 u117 117),Z1372,Z1372⟩,⟨Z2254,Z6576,Z2254,Z2254⟩,⟨Z3319,(R Z7663 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R Z5117 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),(R Z5871 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,Z6822,Z2437,Z2437⟩,⟨Z3569,(R Z7814 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z705,Z5449,Z705,Z705⟩,⟨(R u116 Z1850 116),Z6150,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7158,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3776⟩,⟨⟨(R u29 (R u22 Z1032 22) 29),Z5632,(R u29 (R u22 Z1032 22) 29),(R u29 (R u22 Z1032 22) 29)⟩,⟨(R u71 Z2023 71),Z6408,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7506,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4340⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4838,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5767,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2316 u61 61),Z6626,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3359,Z7712,Z3359,Z3359⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5137 u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1723,(R Z5992 u28 28),Z1723,Z1723⟩,⟨(R Z2475 u64 64),Z6848,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3619⟩,⟨⟨(R Z780 u14 14),Z5471,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1902,Z6276,Z1902,Z1902⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z7339 u108 108),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,Z3837⟩,⟨⟨(R (R u22 Z1101 22) u30 30),Z5655,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u120 Z2070 120),Z6446,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3059 121),(R Z7535 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4648,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),Z5688,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6504,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),(R Z7591 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1589,Z5822,Z1589,Z1589⟩,⟨(R u62 Z2365 62),(R Z6690 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,(R (R Z7750 u28 28) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z546,(R Z5172 u84 84),Z546,Z546⟩,⟨Z1762,Z6048,Z1762,Z1762⟩,⟨(R Z2556 u117 117),(R Z6940 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3690⟩,⟨⟨(R u26 Z879 26),(R Z5505 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1961,(R Z6338 u80 80),Z1961,Z1961⟩,⟨(R u120 Z2914 120),(R (R Z7413 u28 28) u80 80),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4753 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5711,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2186 u108 108),(R Z6544 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3291 126),(R Z7633 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5090 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1637,Z5845,Z1637,Z1637⟩,⟨(R Z2423 u43 43),Z6798,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3530,Z7776,Z3530,Z3530⟩⟩,⟨⟨(R u78 Z683 78),Z5433,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1822,Z6100,Z1822,Z1822⟩,⟨(R u116 Z2642 116),Z7089,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3738⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5610,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1995 7),Z6376,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z7469 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u75 Z1379 75),Z5742,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2258,(R Z6588 u108 108),Z2258,Z2258⟩,⟨Z3324,(R Z7674 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z361 71),(R Z5122 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1689 65),Z5968,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z6831,Z2441,Z2441⟩,Z3575⟩,⟨⟨(R u7 Z719 7),Z5454,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1857,(R Z6236 u80 80),Z1857,Z1857⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7303 u80 80) u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3783⟩,⟨⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z5637,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨Z2035,Z6416,Z2035,Z2035⟩,⟨(R u57 Z3022 57),Z7514,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4364⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4844,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5772,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2330,Z6636,Z2330,Z2330⟩,⟨Z3376,Z7720,Z3376,Z3376⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z5144 u84 84) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1734,Z6000,Z1734,Z1734⟩,⟨Z2488,(R Z6852 u108 108),Z2488,Z2488⟩,Z3635⟩,⟨⟨Z811,Z5483,Z811,Z811⟩,⟨(R Z1920 u117 117),(R Z6294 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2837,(R Z7356 u28 28),Z2837,Z2837⟩,Z3858⟩,⟨⟨(R u7 Z1135 7),Z5661,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2075 120),(R Z6456 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7542 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z5693,Z1182,Z1182⟩,⟨Z2143,Z6512,Z2143,Z2143⟩,⟨Z3231,(R Z7596 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z309 7),Z4887,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1601 u93 93),Z5827,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6725,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3473,(R (R Z7755 u28 28) u108 108),Z3473,Z3473⟩⟩,⟨⟨Z564,(R Z5177 u84 84),Z564,Z564⟩,⟨(R Z1787 u43 43),Z6058,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6965,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3696⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z5591,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z1973 u118 118),Z6350,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2924 120),(R (R Z7430 u80 80) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4758 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5716,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z6552 u28 28),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7646 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5095 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1653 u80 80),Z5852,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2428 107),(R Z6802 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3547,Z7784,Z3547,Z3547⟩⟩,⟨⟨(R u78 Z695 78),Z5438,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1829,Z6114,Z1829,Z1829⟩,⟨(R u116 Z2647 116),Z7112,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3752⟩,⟨⟨Z973,Z5615,Z973,Z973⟩,⟨(R u71 Z2010 71),(R Z6386 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2959 121),(R (R Z7479 u80 80) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨Z141,Z4826,Z141,Z141⟩,⟨Z1426,(R Z5748 u117 117),Z1426,Z1426⟩,⟨Z2262,Z6602,Z2262,Z2262⟩,⟨Z3337,(R Z7688 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z367 71),(R Z5127 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1698 65),Z5976,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2451,(R Z6839 u28 28),Z2451,Z2451⟩,Z3593⟩,⟨⟨(R u71 Z745 71),(R Z5460 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6252,Z1871,Z1871⟩,⟨(R Z2741 u61 61),Z7320,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3805⟩,⟨⟨(R u22 Z1080 22),Z5642,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2054 u56 56),Z6426,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3045 121),(R Z7522 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4432⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4849,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u29 Z1554 29),Z5777,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2339,Z6644,Z2339,Z2339⟩,⟨Z3385,(R Z7734 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z477 78),(R Z5150 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1744,Z6008,Z1744,Z1744⟩,⟨(R Z2504 u80 80),(R Z6859 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3644⟩,⟨⟨(R u65 Z843 65),Z5489,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z6306 u80 80),Z1924,Z1924⟩,⟨(R Z2849 u56 56),Z7364,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3862⟩,⟨⟨(R u7 Z1143 7),Z5666,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6470,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7557 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1194 22),(R Z5698 u117 117),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R Z2157 u58 58),Z6522,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7607,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4892,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1605 u93 93),(R Z5833 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2391 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z7762 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z586,(R Z5182 u84 84),Z586,Z586⟩,⟨(R Z1791 u43 43),Z6074,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2590 116),(R Z6978 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3713⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z5597,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R (R Z7447 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4764 u84 84) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1364 u11 11) u25 25) u28 28),(R Z5728 u117 117),(R (R (R Z1364 u11 11) u25 25) u28 28),(R (R (R Z1364 u11 11) u25 25) u28 28)⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z6560 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7654,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5100 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1657 u80 80),(R Z5859 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2432 107),Z6813,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3563,Z7798,Z3563,Z3563⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5444,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1844 u52 52),(R Z6132 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7133 u28 28) u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3759⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5627,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z6400,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7497 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4319⟩⟩,⟨⟨⟨Z163,Z4832,Z163,Z163⟩,⟨(R (R Z1441 u84 84) u90 90),Z5762,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2299,(R Z6614 u108 108),Z2299,Z2299⟩,⟨Z3352,(R Z7701 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5132 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u65 Z1704 65),Z5984,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R Z6843 u28 28),Z2461,Z2461⟩,Z3613⟩,⟨⟨(R u71 Z751 71),Z5466,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1895,Z6264,Z1895,Z1895⟩,⟨(R u62 Z2777 62),Z7335,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3825⟩,⟨⟨(R u22 Z1088 22),(R Z5648 u117 117),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u120 Z2062 120),(R Z6434 u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3055 121),(R Z7528 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4441⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4862,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1560,Z5782,Z1560,Z1560⟩,⟨Z2346,(R Z6660 u108 108),Z2346,Z2346⟩,⟨Z3412,(R Z7738 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u75 Z522 75),(R Z5155 u84 84),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1752,(R Z6016 u108 108),Z1752,Z1752⟩,⟨(R u57 Z2509 57),Z6869,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨(R u65 Z851 65),Z5494,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1930,(R Z6316 u80 80),Z1930,Z1930⟩,⟨(R u120 Z2859 120),Z7383,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3868⟩,⟨⟨(R u7 Z1149 7),Z5671,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6484,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3195 126),Z7572,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33341 ok33341)
